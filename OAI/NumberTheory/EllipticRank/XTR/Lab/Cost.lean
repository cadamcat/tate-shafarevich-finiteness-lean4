-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Cable
public import OAI.NumberTheory.EllipticRank.XTR.Cross

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Lab
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
variable {H : Scale} {κ' : HX.Sig H} {C' : HX H κ'} {D : Lab C'}
variable {p : G.R} {q : H.R}

namespace Curve

/-- Positive-part square. -/
def sun (f : Curve G) : Curve G where
  run x := max (f x) 0 ^ 2
  mono := fun _ _ h => pow_le_pow_left₀ (le_max_right ..) (max_le_max (f.mono h) le_rfl) _
  mod := fun _ m => by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qqi1
                        let qq2 := max (f.run qqi1) 0
                        have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let qq5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                        let qq6 := Tropic.Step.one qq5
                        have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true qq3)
                        let qq9 := Tropic.Step.zero qq5
                        let qq10 := Tropic.Op.sub qq5 qq2 qq9
                        let qq11 : (Tropic.Basis qq5) := { base := 19, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq6) (Tropic.fork qq5 1 (fun h => qq2 ^ 2) fun h => qq2)) (Tropic.fork qq5 4 (Tropic.fork qq5 3 (fun h =>
                          f.run qqi1) fun h => qq10) (Tropic.fork qq5 5 (fun h => Tropic.Op.sub qq5 qq2 (f.run qqi1)) fun h => qq9)) }
                        have qq12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq11 0 qq6 19 rfl rfl)
                        have qq13 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq12)
                        have qq19 := Tropic.spot_intro qq5 qq11 3 (f.run qqi1) 19 rfl rfl
                        have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq5 qq11 _ _ (@Tropic.spot_intro qq5 qq11 5 _ 19 rfl rfl) _ _ qq19 qq2 _ (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) (@Tropic.Op.subRow qq5 qq2 _)) _
                          (@Tropic.Lin.rzNeg qq5 qq11 _ (@Tropic.Lin.radd qq5 qq11 qq10 _ (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) qq9 _ (@Tropic.spot_intro qq5 qq11 6 qq9 19 rfl rfl) qq2 _
                          (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq9)))
                        have qq22 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq9)
                        have qq23 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq5 qq11 6 qq9 19 rfl rfl) qq22
                        have qq24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq10 _ qq21) (Tropic.Pack.spot (Nat.pow 19 6)) qq23
                        let qq27 := Tropic.Step.two qq5
                        have qq28 := Tropic.Lin.ofZero _ _ false qq2 _ (@Tropic.Lin.rzNeg qq5 qq11 _ (@Tropic.Lin.radd qq5 qq11 qq10 _ (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq11 6 qq9 19 rfl rfl) qq2 _
                          (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) (@Tropic.Op.subRow qq5 qq2 qq9)))
                        have qq29 := Tropic.Lin.ofGood _ _ false qq2 false _ _ (Tropic.spot_intro qq5 qq11 6 qq9 19 rfl rfl) rfl
                        have qq53 := Tropic.spot_intro qq5 qq11 1 (qq2 ^ 2) 19 rfl rfl
                        have qq54 := Tropic.checked qq5 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2))))) 19 rfl rfl
                        have qq56 := fun (qq1 : ¬Scale.Mod G (qq2 ^ 2)) => have qq16 := (fun (qq14 : Tropic.Good qq5 false false qq2) => Tropic.Step.cmp_z qq5 (Scale.v G) (qq2 ^ 2) qq6 qq1 (@Iff.mpr _ _
                          (@Tropic.Step.pow_zero_link qq5 qq2 _ 1 rfl) qq14) :); have qq17 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) _ _ (@Tropic.spot_intro qq5 qq11 1 _ 19 rfl rfl) _ rfl qq16 :);
                          have qq18 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq17 :); have qq33 := (fun (qq26 : ¬Tropic.Cmp qq5 qq27 qq2 qq10) => have qq30 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                          (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) qq26 :); have qq31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) qq29 (Tropic.Pack.spot (Nat.pow 19 4)) qq30 :);
                          (Tropic.Lin.finish qq5 qq11 false qq2 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4))))
                          (Tropic.Lin.plus _ _ _ _ _ qq28 _ qq31) 0 (@Tropic.checked qq5 qq11 _ 19 rfl rfl) qq16 :) :); have qq35 := (fun (qq25 : ¬Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq2 (f.run qqi1))) =>
                          Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq16 (Tropic.Op.maxComp qq5 (f.run qqi1) qq9 qq25) :); have qq36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq35) :);
                          have qq37 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (@Tropic.spot_intro qq5 qq11 5 _ 19 rfl rfl) qq36 :); have qq42 := (fun (qq39 : Tropic.Good qq5 true true qq10) => have qq40 := (Tropic.Step.sign_zero _ qq10
                          (Tropic.Op.maxY qq5 (f.run qqi1) qq9) qq39 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq16 qq40 :) :); have qq44 := (fun (qq20 : ¬Tropic.Promo qq5 true qq10 (f.run qqi1)) =>
                          have qq38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq19 qq20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) qq37 :);
                          (Tropic.Lin.finish qq5 qq11 true qq10 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                          (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq38) 0 (@Tropic.checked qq5 qq11 _ 19 rfl rfl) qq42 :) :); have qq45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq44) :);
                          have qq46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq16 :); have qq47 := (Tropic.Mag.weak _ _ _ _ _ _ qq19 _ _ (Tropic.spot_intro qq5 qq11 0 qq6 19 rfl rfl) (@mod _ f _ m)
                          (Tropic.Step.cmp_link _ qq27 _ _ qq45 qq46) (Tropic.Mag.rootMark qq5 (Scale.v G)) :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq11 2 qq2 19 rfl rfl) _ _
                          (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) (Classical.byContradiction qq33) qq16 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq49 := (Tropic.Mag.weak _ _ _ qq27 _ _
                          (Tropic.spot_intro qq5 qq11 4 qq10 19 rfl rfl) _ _ qq19 qq45 qq46 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq48 2) _
                          (Tropic.Mag.times _ _ _ _ qq49 2) :); have qq51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq47 2) _ qq50 :); have qq52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq13 _ qq18) _ qq51 :);
                          have qq55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq11 0 qq6 19 rfl rfl) _ _ qq53 qq1 qq8 _ qq52 qq54 :); (Tropic.Mag.finish _ _ qq55 :)
                        exact Classical.byContradiction qq56)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app
    (legal_run J) (legal_auto f J)) a)) (legal_auto 0 J))))

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_sun : Legal (@sun G) := by unfold sun; (set_option backward.isDefEq.respectTransparency false in
                                                               let q6 := internalSpace Dyn
                                                               let q10 := fixed ℝ
                                                               have q30 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               have q31 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q30)
                                                               have q32 := @IsOrderedRing.toMulPosMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q30)
                                                               have q46 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q47 : Tropic.Kit := { K := NSA.Obj.El q10, field := instFieldHy, order := instLinearOrderHy, strict := q46 }
                                                               let q48 := Tropic.Step.one q47
                                                               have q50 := fun (q45 : Tropic.Good q47 false false q48) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q45)
                                                               let q51 := fun (h : ℕ) => q48
                                                               let q52 := Tropic.Step.zero q47
                                                               let q55 := fun (h : ℕ) => q52
                                                               have q67 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El q10) q52)
                                                               let q73 := Tropic.Step.two q47
                                                               have q134 := fun (q128 : Curve G) (q129 : NSA.Obj.El q10) (q130 : NSA.Obj.El q10) (q131 : q129 ≤ q130) => have q132 := (@le_max_right (NSA.Obj.El q10) instLinearOrderHy
                                                                 (q128.run q129) 0 :); have q133 := (max_le_max (@mono G q128 _ _ q131) (@le_rfl (NSA.Obj.El q10) instPreorderHy 0) :); (@pow_le_pow_left₀ _ _ _ _ _ q31 q32 q132 q133 2 :)
                                                               have q183 : (∀ (q135 : Curve G) (q136 : NSA.Obj.El q10), Scale.Mod G q136 → Scale.Mod G (max (q135.run q136) 0 ^ 2)) := fun (q135 : Curve G) (q136 : NSA.Obj.El q10)
                                                                 (q137 : Scale.Mod G q136) => let q139 := (max (q135.run q136) 0 :); let q140 := (q139 ^ 2 :); let q141 := (Tropic.Op.sub q47 q139 q52 :); let q142 := (Tropic.Op.sub q47 q139
                                                                 (q135.run q136) :); let q143 : (Tropic.Basis q47) := { base := 19, env := Tropic.fork q47 2 (Tropic.fork q47 0 q51 (Tropic.fork q47 1 (fun h => q140) fun h => q139))
                                                                                                                          (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h => q135.run q136) fun h => q141) (Tropic.fork q47 5 (fun h =>
                                                                 q142) q55)) }; have q144 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q47 q143 0 q48 19 rfl rfl) :); have q145 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _
                                                                 (Tropic.Mag.negUnit _ _ _ q144) :); have q151 := (Tropic.spot_intro q47 q143 3 (q135.run q136) 19 rfl rfl :); have q153 := (Tropic.Lin.radd _ _ _ _
                                                                 (Tropic.spot_intro q47 q143 5 q142 19 rfl rfl) _ _ q151 _ _ (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) (Tropic.Op.subRow q47 q139 (q135.run q136)) :);
                                                                 have q154 := (Tropic.Lin.rzPlus _ _ _ q153 _ (@Tropic.Lin.rzNeg q47 q143 _ (@Tropic.Lin.radd q47 q143 q141 _ (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl) q52 _
                                                                 (@Tropic.spot_intro q47 q143 6 q52 19 (@Eq.refl (NSA.Obj.El q10) q52) rfl) q139 _ (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) (@Tropic.Op.subRow q47 q139 q52))) :);
                                                                 have q155 := (Tropic.Lin.ofGood _ _ _ q141 _ _ _ (Tropic.spot_intro q47 q143 6 q52 19 rfl rfl) q67 :); have q156 := (Tropic.Lin.plus _ _ _ _ _
                                                                 (Tropic.Lin.ofZero _ _ true q141 _ q154) (Tropic.Pack.spot (Nat.pow 19 6)) q155 :); have q159 := (Tropic.Lin.ofZero _ _ false q139 _ (@Tropic.Lin.rzNeg q47 q143 _
                                                                 (@Tropic.Lin.radd q47 q143 q141 _ (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl) q52 _ (Tropic.spot_intro q47 q143 6 q52 19 rfl rfl) q139 _
                                                                 (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) (@Tropic.Op.subRow q47 q139 q52))) :); have q160 := (Tropic.Lin.ofGood _ _ false q139 false _ _
                                                                 (Tropic.spot_intro q47 q143 6 q52 19 rfl rfl) rfl :); have q182 := (fun (q138 : ¬Scale.Mod G q140) => have q148 := (fun (q146 : Tropic.Good q47 false false q139) =>
                                                                 Tropic.Step.cmp_z q47 (Scale.v G) q140 q48 q138 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q47 q139 q140 1 rfl) q146) :); have q149 := (Tropic.Mag.ofPow _ _ _ _
                                                                 (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) _ _ (Tropic.spot_intro q47 q143 1 q140 19 rfl rfl) _ rfl q148 :); have q150 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q149 :);
                                                                 have q164 := (fun (q158 : ¬Tropic.Cmp q47 q73 q139 q141) => have q161 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl) q158 :);
                                                                 have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q160 (Tropic.Pack.spot (Nat.pow 19 4)) q161 :); (Tropic.Lin.finish q47 q143 false q139 false
                                                                 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
                                                                 (Nat.pow 19 4)))) (Tropic.Lin.plus _ _ _ _ _ q159 _ q162) 0 (@Tropic.checked q47 q143 _ 19 rfl rfl) q148 :) :); have q166 := (fun (q157 : ¬Tropic.Good q47 false false q142) =>
                                                                 Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q148 (Tropic.Op.maxComp q47 (q135.run q136) q52 q157) :); have q167 := (Tropic.Step.of_zero _ _ true
                                                                 (Classical.byContradiction q166) :); have q168 := (Tropic.Lin.ofGood _ _ _ q141 _ _ _ (Tropic.spot_intro q47 q143 5 q142 19 rfl rfl) q167 :); have q173 := (fun
                                                                 (q170 : Tropic.Good q47 true true q141) => have q171 := (Tropic.Step.sign_zero _ q141 (Tropic.Op.maxY q47 (q135.run q136) q52) q170 :); (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q164) q148 q171 :) :); have q175 := (fun (q152 : ¬Tropic.Promo q47 true q141 (q135.run q136)) => have q169 := (Tropic.Lin.plus _ _ _ _
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q151 q152) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q168 :);
                                                                 (Tropic.Lin.finish q47 q143 true q141 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q169) 0 (@Tropic.checked q47 q143 _ 19 rfl rfl) q173 :) :); have q176 := (Tropic.Step.promo_cmp _ _ _ _
                                                                 (Classical.byContradiction q175) :); have q177 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q164) q148 :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ q151 _ _
                                                                 (Tropic.spot_intro q47 q143 0 q48 19 rfl rfl) (@mod _ q135 _ q137) (Tropic.Step.cmp_link _ q73 _ _ q176 q177) (Tropic.Mag.rootMark q47 (Scale.v G)) :);
                                                                 have q179 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q178 2) _ (@Tropic.Mag.plus q47 q143 _ _ (@Tropic.Mag.times q47 q143 _ _
                                                                 (@Tropic.Mag.weak q47 q143 _ q73 q139 _ (Tropic.spot_intro q47 q143 2 q139 19 rfl rfl) q141 _ (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl)
                                                                 (Classical.byContradiction q164) q148 (Tropic.Mag.twoMark q47 (Scale.v G))) 2) _ (@Tropic.Mag.times q47 q143 _ _ (@Tropic.Mag.weak q47 q143 _ q73 q141 _
                                                                 (Tropic.spot_intro q47 q143 4 q141 19 rfl rfl) _ _ q151 q176 q177 (Tropic.Mag.twoMark q47 (Scale.v G))) 2)) :); have q180 := (Tropic.Mag.plus _ _ _ _
                                                                 (Tropic.Mag.plus _ _ _ _ q145 _ q150) _ q179 :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q47 _ 0 q48 19 rfl rfl) _ _
                                                                 (@Tropic.spot_intro q47 _ 1 q140 19 rfl rfl) q138 q50 _ q180 (@Tropic.checked q47 q143 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q181 :) :); (Classical.byContradiction q182 :)
                                                               have q204 := fun (q184 : Curve G) (q185 : Probe) => have q202 := (fun (q186 : Probe) (q187 : NSA.Obj.El (Arr q186.obj q185.obj)) (q188 : NSA.Obj.El q186.obj → NSA.Obj.El q10)
                                                                 (q189 : Plot q188) => have q192 := (fun (q190 : NSA.Obj.El q186.obj) => @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (max (q184.run (q188 q190)) 0) :);
                                                                 have q193 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q186 :); have q196 := (fun (q194 : NSA.Obj.El q186.obj) =>
                                                                 @instMaxHy._proof_1 ℝ Real.instMax (q184.run (q188 q194)) 0 :); have q197 := (Plot.app (@legal_run G q186) (@legal_auto _ _ _ (@instAllLegal G) q184 q186) :);
                                                                 have q198 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q193 (Plot.app q197 q189) :); have q199 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) 0 q186 :);
                                                                 have q200 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q196 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q198 q199) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q192
                                                                 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q193 q200) :) :); (@plot_fun q185 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                                                                                              (fun i x => instLawElInternalSpaceDyn q10) ((fun i x => max
                                                                                                                              (q184.run x) 0 ^ 2 : (NSA.Obj.El q185.obj → NSA.Obj.El q10 → NSA.Obj.El q10)) :) q202 :)
                                                               exact fun (q1 : Probe) => have q127 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Curve G) (q5 : Plot q4) => have q24 := (fun (q7 : Probe)
                                                                 (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q14 := (fun (q12 : NSA.Obj.El q7.obj) =>
                                                                 @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (max ((q4 (ieval q8 q12)).run (q9 q12)) 0) :); have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                 (Option Unit))) Transfer.Prog.empty q7 :); have q18 := (fun (q16 : NSA.Obj.El q7.obj) => @instMaxHy._proof_1 ℝ Real.instMax ((q4 (ieval q8 q16)).run (q9 q16)) 0 :);
                                                                 have q19 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q20 := (Plot.app (@legal_run G q7) (Plot.app (Plot.asLegal q5 q7) q19) :);
                                                                 have q21 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 (Plot.app q20 q11) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q21 (@legal_auto _ _ _
                                                                 (NSA.instAllLegalEl q10) 0 q7) :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q22) :);
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q23 :) :); have q25 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i =>
                                                                 instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => max ((q4 i).run x) 0 ^ 2 :) q24 :); have q36 := (fun (q26 : NSA.Obj.El q2.obj) => fun
                                                                 (q27 : NSA.Obj.El q10) (q28 : NSA.Obj.El q10) (q29 : q27 ≤ q28) => have q33 := (@le_max_right (NSA.Obj.El q10) instLinearOrderHy ((q4 q26).run q27) 0 :);
                                                                 have q34 := (max_le_max (@mono G (q4 q26) _ _ q29) (@le_rfl (NSA.Obj.El q10) instPreorderHy 0) :); (@pow_le_pow_left₀ _ _ _ _ _ q31 q32 q33 q34 2 :) :);
                                                                 have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_mk G q2) q25) q36 (@plot_proof q2 _ q36) :);
                                                                 have q102 : (∀ (q38 : NSA.Obj.El q2.obj) (q39 : NSA.Obj.El q10), Scale.Mod G q39 → Scale.Mod G (max ((q4 q38).run q39) 0 ^ 2)) := (fun (q38 : NSA.Obj.El q2.obj)
                                                                 (q39 : NSA.Obj.El q10) (q40 : Scale.Mod G q39) => let q42 := ((q4 q38).run q39 :); let q43 := (max q42 0 :); let q44 := (q43 ^ 2 :); let q53 := (Tropic.Op.sub q47 q43 q52 :);
                                                                 let q54 := (Tropic.Op.sub q47 q43 q42 :); let q56 : (Tropic.Basis q47) := { base := 19, env := Tropic.fork q47 2 (Tropic.fork q47 0 q51 (Tropic.fork q47 1 (fun h => q44)
                                                                                                                                               fun h => q43)) (Tropic.fork q47 4 (Tropic.fork q47 3 (fun h => q42) fun h => q53)
                                                                 (Tropic.fork q47 5 (fun h => q54) q55)) }; have q57 := (Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q47 q56 0 q48 19 rfl rfl) :); have q58 := (Tropic.Mag.ofUnit _ _
                                                                 (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q57) :); have q65 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q47 q56 5 q54 19 rfl rfl) _ _
                                                                 (Tropic.spot_intro q47 q56 3 q42 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) (Tropic.Op.subRow q47 q43 q42) :); have q66 := (Tropic.Lin.rzPlus _ _ _ q65 _
                                                                 (@Tropic.Lin.rzNeg q47 q56 _ (@Tropic.Lin.radd q47 q56 q53 _ (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) q52 _ (@Tropic.spot_intro q47 q56 6 q52 19 rfl rfl) q43 _
                                                                 (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) (@Tropic.Op.subRow q47 q43 q52))) :); have q68 := (Tropic.Lin.ofGood _ _ _ q53 _ _ _
                                                                 (Tropic.spot_intro q47 q56 6 q52 19 rfl rfl) q67 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q53 _ q66) (Tropic.Pack.spot (Nat.pow 19 6)) q68 :);
                                                                 have q74 := (Tropic.Lin.ofZero _ _ false q43 _ (@Tropic.Lin.rzNeg q47 q56 _ (@Tropic.Lin.radd q47 q56 q53 _ (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) q52 _
                                                                 (Tropic.spot_intro q47 q56 6 q52 19 rfl rfl) q43 _ (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) (@Tropic.Op.subRow q47 q43 q52))) :);
                                                                 have q75 := (Tropic.Lin.ofGood _ _ false q43 false _ _ (Tropic.spot_intro q47 q56 6 q52 19 rfl rfl) rfl :); have q99 := (Tropic.checked q47 q56 (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2) (Tropic.Pack.plus
                                                                 (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2))))) 19 rfl rfl :); have q101 := (fun (q41 : ¬Scale.Mod G q44) => have q61 := (fun
                                                                 (q59 : Tropic.Good q47 false false q43) => Tropic.Step.cmp_z q47 (Scale.v G) q44 q48 q41 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q47 q43 q44 1 rfl) q59) :);
                                                                 have q62 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 1 q44 19 rfl rfl) _ rfl q61 :);
                                                                 have q63 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q62 :); have q79 := (fun (q72 : ¬Tropic.Cmp q47 q73 q43 q53) => have q76 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                 (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) q72 :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q75 (Tropic.Pack.spot (Nat.pow 19 4)) q76 :);
                                                                 (Tropic.Lin.finish q47 q56 false q43 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q77) 0 (@Tropic.checked q47 q56 _ 19 rfl rfl) q61 :) :);
                                                                 have q81 := (fun (q71 : ¬Tropic.Good q47 false false q54) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q61 (Tropic.Op.maxComp q47 q42 q52 q71) :);
                                                                 have q82 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q81) :); have q83 := (Tropic.Lin.ofGood _ _ _ q53 _ _ _
                                                                 (Tropic.spot_intro q47 q56 5 q54 19 rfl rfl) q82 :); have q88 := (fun (q85 : Tropic.Good q47 true true q53) => have q86 := (Tropic.Step.sign_zero _ q53
                                                                 (Tropic.Op.maxY q47 q42 q52) q85 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q61 q86 :) :); have q90 := (fun (q64 : ¬Tropic.Promo q47 true q53 q42) =>
                                                                 have q70 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q47 q56 3 q42 19 rfl rfl) q64 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 19 3))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q83 :); (Tropic.Lin.finish q47 q56 true q53 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                                 (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                 (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q84) 0
                                                                 (@Tropic.checked q47 q56 _ 19 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :); have q92 := (Tropic.Step.cmp_link _ _ _ _
                                                                 (Classical.byContradiction q79) q61 :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q47 q56 3 q42 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 0 q48 19 rfl rfl)
                                                                 (@mod _ (q4 q38) _ q40) (Tropic.Step.cmp_link _ q73 _ _ q91 q92) (Tropic.Mag.rootMark q47 (Scale.v G)) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                 (Tropic.spot_intro q47 q56 2 q43 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) (Classical.byContradiction q79) q61 (Tropic.Mag.twoMark q47 (Scale.v G)) :);
                                                                 have q95 := (Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q47 q56 4 q53 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 3 q42 19 rfl rfl) q91 q92 (Tropic.Mag.twoMark q47
                                                                 (Scale.v G)) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q94 2) _ (Tropic.Mag.times _ _ _ _ q95 2) :); have q97 := (Tropic.Mag.plus _ _ _ _
                                                                 (Tropic.Mag.times _ _ _ _ q93 2) _ q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q58 _ q63) _ q97 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                 (Tropic.spot_intro q47 q56 0 q48 19 rfl rfl) _ _ (Tropic.spot_intro q47 q56 1 q44 19 rfl rfl) q41 q50 _ q98 q99 :); (Tropic.Mag.finish _ _ q100 :) :);
                                                                 (Classical.byContradiction q101 :) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q37 q102 (@plot_proof q2 _ q102) :); have q125 := (fun (q104 : NSA.Obj.El q2.obj) => fun
                                                                 (q105 : Probe) => have q122 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q105.obj)) (q108 : NSA.Obj.El q106.obj → NSA.Obj.El q10) (q109 : Plot q108) =>
                                                                 have q112 := (fun (q110 : NSA.Obj.El q106.obj) => @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (max ((q4 q104).run (q108 q110)) 0) :); have q113 := (@legal_auto _ _ _
                                                                 (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q106 :); have q116 := (fun (q114 : NSA.Obj.El q106.obj) => @instMaxHy._proof_1 ℝ Real.instMax ((q4 q104).run
                                                                 (q108 q114)) 0 :); have q117 := (@legal_auto _ _ _ (@instAllLegal G) (q4 q104) q106 :); have q118 := (Plot.app (Plot.app (@legal_run G q106) q117) q109 :);
                                                                 have q119 := (@legal_auto _ _ _ (NSA.instAllLegalEl q10) 0 q106 :); have q120 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ =>
                                                                 ℝ) q113 q118) q119 :); have q121 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q113 (@Transfer.Prog.plot_read _ _ _ _ _ _ q116 q120) :);
                                                                 (@Transfer.Prog.plot_read _ _ _ _ _ _ q112 q121 :) :); (@plot_fun q105 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10)
                                                                 (fun i x => instLawElInternalSpaceDyn q10) ((fun i x => max ((q4 q104).run x) 0 ^ 2 : (NSA.Obj.El q105.obj → NSA.Obj.El q10 → NSA.Obj.El q10)) :) q122 :) :);
                                                                 (@Plot.app _ _ _ _ _ _ _ _ q103 q125 (@plot_proof q2 _ q125) :) :);
                                                                 (@plot_fun q1 (fun i => Curve G) (fun i x => Curve G) (Space.hom q6 q6) (Space.hom q6 q6) (fun i => instLawHomInternalSpaceDyn) (fun i x => instLawHomInternalSpaceDyn)
                                                                    ((fun i f => { run := fun x => max (f.run x) 0 ^ 2, mono := q134 f, mod := fun x m => q183 f x m, legal := q204 f } : (NSA.Obj.El q1.obj → Curve G → Curve G)) :) q127 :))

theorem Tame.sun {f : Curve G} (t : f.Tame p) : f.sun.Tame p := by
  intro x m
  dsimp [Curve.sun]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := f.run x
   let q3 := max q2 0
   let q4 := q3 ^ 2
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q11 := Tropic.Step.zero q7
   let q12 := Tropic.Op.sub q7 q3 q11
   let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q4) fun h => q3)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q2) fun h => q12) (Tropic.fork q7 5
     (fun h => Tropic.Op.sub q7 q3 q2) fun h => q11)) }
   have q14 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q13 0 q8 19 rfl rfl)
   have q15 := Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ (Tropic.Mag.negUnit _ _ _ q14)
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 5 _ 19 rfl rfl) q2 _ (Tropic.spot_intro q7 q13 3 q2 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 q2)) _
     (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) q11 _ (@Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) q3 _ (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 q11)))
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
   have q24 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) q23
   have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q22) (Tropic.Pack.spot (Nat.pow 19 6)) q24
   let q29 := Tropic.Step.two q7
   have q30 := Tropic.Lin.ofZero _ _ false q3 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) q11 _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) q3 _
     (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) (@Tropic.Op.subRow q7 q3 q11)))
   have q31 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q7 q13 6 q11 19 rfl rfl) rfl
   have q55 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) 2))))) 19 rfl rfl
   have q57 := fun (q1 : ¬Grow (Scale.R.val p) q4 1) => have q18 := (fun (q16 : Tropic.Good q7 false false q3) => Tropic.Step.cmp_z q7 (Scale.R.val p) q4 q8 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 q3 q4 1 rfl) q16) :);
     have q19 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q4 19 rfl rfl) _ rfl q18 :); have q20 := (Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ q19 :); have q35 := (fun
     (q28 : ¬Tropic.Cmp q7 q29 q3 q12) => have q32 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) q28 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q31 (Tropic.Pack.spot
     (Nat.pow 19 4)) q32 :); (Tropic.Lin.finish q7 q13 false q3 false (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0
     (@Tropic.checked q7 q13 _ 19 rfl rfl) q18 :) :); have q37 := (fun (q27 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q3 q2)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q18 (Tropic.Op.maxComp q7 q2 q11 q27) :);
     have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q7 q13 5 _ 19 rfl rfl) q38 :); have q44 := (fun (q41 : Tropic.Good q7 true true q12) =>
     have q42 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q7 q2 q11) q41 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q18 q42 :) :); have q46 := (fun (q21 : ¬Tropic.Promo q7 true q12 q2) =>
     have q26 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q13 3 q2 19 rfl rfl) q21 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q26 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q39 :); (Tropic.Lin.finish q7 q13 true q12 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
     (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))
     (Tropic.Lin.plus _ _ _ _ _ q25 _ q40) 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) q44 :) :); have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :); have q48 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q35) q18 :); have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 3 q2 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 19 rfl rfl) (@t _ m) (Tropic.Step.cmp_link _ q29 _ _ q47 q48)
     (Tropic.Mag.rootMark q7 (Scale.R.val p)) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q3 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) (Classical.byContradiction q35) q18 (Tropic.Mag.twoMark q7
     (Scale.R.val p)) :); have q51 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q13 4 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 3 q2 19 rfl rfl) q47 q48 (Tropic.Mag.twoMark q7 (Scale.R.val p)) :);
     have q52 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ (Tropic.Mag.times _ _ _ _ q51 2) :); have q53 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q49 2) _ q52 :); have q54 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q15 _ q20) _ q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q4 19 rfl rfl) q1 q10 _ q54 q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

end Curve

namespace Reel
variable (R : Reel p) (f : Curve G) {X : E.Ray} (x : X.ZBox R.r)

def rise (i : R.Edge) : ℝˢ :=
  f (R.mark i) - f (R.mark i - 1)

theorem rise_nn (i) : 0 ≤ R.rise f i :=
  sub_nonneg.mpr (f.mono (by (set_option backward.isDefEq.respectTransparency false in
                              let q2 : (Hy ℝ) := hintCast (mark R i)
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.one q4
                              have q6 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - 1) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (q2 - 1) q2) }) 0
                                (q2 - 1) 9 rfl rfl
                              have q7 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - 1) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (q2 - 1) q2) }) 1 q5 9 rfl rfl
                              have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - 1) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (q2 - 1) q2) }) 2 q2 9 rfl rfl
                              have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q4 q2 q5)
                              have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q2 _ q8 _ _ q6 (@Tropic.Op.subRow q4 _ q2))
                              have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                              have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - 1) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (q2 - 1) q2) }) 3
                                (Tropic.Op.sub q4 (q2 - 1) q2) 9 rfl rfl
                              have q19 := fun (q1 : ¬q2 - 1 ≤ q2) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (q2 - 1) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 _ q12)) :);
                                have q16 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q11) (Tropic.Pack.spot (Nat.pow 9 3)) q16 :);
                                (Tropic.Lin.finish q4 ({ base := 9, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q2 - 1) fun h => q5) (Tropic.fork q4 2 (fun h => q2) fun h => Tropic.Op.sub q4 (q2 - 1) q2) }) true q5 true
                                   (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                   (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot
                                   (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q17 0 (@Tropic.checked q4 _ _ 9 rfl rfl) (Tropic.Step.pos_one q4) :)
                              exact Classical.byContradiction q19)))

theorem rise_tame (t : f.Tame p) (i) : R.rise f i ≼ₐ[p.val] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hintCast (mark R i)
   let q3 := f.run q2
   let q4 := q2 - 1
   let q5 := f.run q4
   let q6 := q3 - q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q12 := fun (q7 : Tropic.Good q9 false false q10) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
   let q16 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q17 := Tropic.Step.two q16
   let q18 : (Hy ℝ) := hintCast R.r
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q21 := Tropic.Step.one q16
   have q23 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
   have q25 := Tropic.X.NF.scale q16 q21 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))) 0 2 1 0 rfl (Tropic.Op.castRow q16 2) (Tropic.X.NF.one q16) q24
   have q28 := fun (q19 : ¬Tropic.Cmp q16 q17 2 q21) => have q22 := (Tropic.X.D.small _ false _ false q21 _ (Tropic.X.NF.one q16) q19 :); have q26 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q22 q24) q25 :);
     (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q16 2) (Tropic.Step.of_zero _ _ true q26) :)
   have q31 := fun (q29 : Tropic.Good q16 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q16 2) (Tropic.Step.of_zero _ _ true q29)
   have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31
   let q34 : (Hy ℝ) := hintCast (-R.r)
   let q35 := Tropic.Op.sub q16 q2 q34
   have q36 := Tropic.X.Map.strict q16 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (mark R i) (-R.r)
   let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q39 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q16) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q39
   have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) q40
   have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q38 q41
   have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q2 q18) (Tropic.X.NF.atom q16 q2) (Tropic.X.NF.atom q16 q18) q42
   have q44 := Tropic.X.Map.weak q16 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (mark R i) R.r
   let q45 := Tropic.Op.sub q16 q2 q18
   have q46 := @Iff.mp _ (Tropic.Good q16 true true q45) q44 (And.right (@bounds G p R i))
   have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q16))
   have q49 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q47 q38 q48
   have q50 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q43 q46) q49
   have q51 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q16) q37
   have q52 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q51 rfl
   have q54 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q37 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q39
   let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) q37
   have q57 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) q55 q56
   have q58 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q54 q57
   have q59 := Tropic.Op.aliasEq q16 q34 (-q18) (Cash.NSARules.int_neg R.r)
   have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   have q61 := Tropic.X.NF.scale q16 (-q18) q34 q56 q56 0 1 0 0 rfl q59 (@Tropic.X.NF.sub q16 _ q18 _ _ _ q56 (@Tropic.Op.negRow q16 q18) rfl (Tropic.X.NF.atom q16 q18) q38) q60
   have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q62 q41
   have q64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q2 q34) (Tropic.X.NF.atom q16 q2) q61 q63
   have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q16) _ _ _ _ _ _ _ q65 q38 q48
   have q69 := fun (q33 : ¬Tropic.Promo q16 true q35 q18) => have q53 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack q16 q35 _ q18 _ (Tropic.X.NF.atom q16 q18) q33) q52 :); have q67 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q53 q50 q58) q64 q66 :); (@Iff.mp _ (¬Tropic.Good q16 true true q35) q36 (And.left (@bounds G p R i)) q67 :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q73 := fun (q71 : Tropic.Good q16 false false q35) => @Iff.mp _ (¬Tropic.Good q16 true true q35) q36 (And.left (@bounds G p R i)) (Tropic.Step.of_zero _ _ true q71)
   let q74 : (Tropic.Basis q16) := { base := 7, env := Tropic.fork q16 1 (Tropic.fork q16 0 (fun h => q18) fun h => q2) (Tropic.fork q16 2 (fun h => q45) fun h => q21) }
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q74 0 q18 7 rfl rfl) _ _ (Tropic.spot_intro q16 q74 3 q21 7 rfl rfl) (@tame G p R) (Tropic.Step.cmp_link _ q17 _ _ q70 q73) (Tropic.Mag.rootMark q16 (Scale.R.val p))
   have q77 := Tropic.checked q16 q74 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   let q81 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) q37
   have q84 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q16) q55
   have q85 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q16) q55 q81 q56 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q16)) q55 q38 q84
   have q94 := fun (q92 : ¬Tropic.Good q16 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q16 2) (Tropic.Step.sign_cover _ _ q92)
   have q95 := Tropic.X.D.good _ _ q21 _ _ _ q25 (Classical.byContradiction q94)
   have q96 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q16) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
   have q97 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q95 q96) (Tropic.X.NF.one q16)
   have q98 := Tropic.X.D.good _ _ q45 _ q21 _ (Tropic.X.NF.one q16) q97
   have q99 := Tropic.X.Map.gap q16 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal (mark R i) (-R.r) rfl
   have q100 := Tropic.X.Gap.pos _ _ q99 (@Iff.mp _ _ q36 (And.left (@bounds G p R i)))
   have q101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q102 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) q40 q81)
   have q103 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q101 q102
   have q104 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q16 q35 q21) q64 (Tropic.X.NF.one q16) q103
   have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) q40 q56
   let q108 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) q40 q56
   have q109 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q16) q40 q81 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q37) q56 q108 q54 q107
   have q110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q108
   have q111 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q16) _ _ _ _ _ q109 q110
   have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q16) q108
   have q115 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) q108 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16)
     (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q16)) q108 q113 q114
   have q122 := Tropic.checked q16 q74 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q124 := fun (q14 : ¬Grow (Scale.R.val p) q2 1) => have q79 := (fun (q15 : Tropic.Cmp q16 q17 q2 q18) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q16 q74 1 q2 7 rfl rfl) _ _
     (Tropic.spot_intro q16 q74 0 q18 7 rfl rfl) q15 (Tropic.Step.cmp_z q16 (Scale.R.val p) q2 q21 q14) (Tropic.Mag.twoMark q16 (Scale.R.val p)) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q16 q74 3 q21 7 rfl rfl) _ _ (Tropic.spot_intro q16 q74 1 q2 7 rfl rfl) q14 q32 _ (Tropic.Mag.plus _ _ _ _ q75 _ q76) q77 :); (Tropic.Mag.finish _ _ q78 :) :); have q82 := (Tropic.X.D.small q16 false q2 true q18 q81
     (Tropic.X.NF.atom q16 q18) q79 :); have q89 := (fun (q80 : ¬Tropic.Cmp q16 q17 q2 q45) => have q83 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q43 q80) q49 :); have q86 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q82 q62) q83 q85 :); have q87 := (Tropic.X.D.doneNeg _ _ _ _ _ q86 (Tropic.X.NF.atom q16 q2) q65 :); (Tropic.Step.cmp_z q16 (Scale.R.val p) q2 q21 q14 q87 :) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q16 q74 1 q2 7 rfl rfl) _ _ (Tropic.spot_intro q16 q74 2 q45 7 rfl rfl) (Classical.byContradiction q89) (Tropic.Step.cmp_z q16 (Scale.R.val p) q2 q21 q14) (Tropic.Mag.rootMark q16 q17) :); have q119 := (fun
     (q91 : ¬Tropic.Cmp q16 q17 q45 q18) => have q105 := (Tropic.X.D.small q16 true q45 true q18 q81 (Tropic.X.NF.atom q16 q18) q91 :); have q106 := (Tropic.X.D.scale q16 true q45 true 2 0 q81 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨0, 2, 0⟩) q37) q105 q52 :); have q112 := (Tropic.X.D.plus _ _ _ _ _ _ q106 (Tropic.X.D.good _ true q45 false _ _ q104 q100) q111 :); have q116 := (Tropic.X.D.plus q16 true q45 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q16) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q16))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q16) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q16) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q16))) q108) q108 q98 q112 q115 :); have q117 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q116 q43) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) (Tropic.Step.cmp_z q16
     (Scale.R.val p) q2 q21 q14) q117 :) :); have q120 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) (Tropic.Step.cmp_z q16 (Scale.R.val p) q2 q21 q14) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q16 q74 2 q45 7 rfl rfl) _ _ (Tropic.spot_intro q16 q74 0 q18 7 rfl rfl) (Classical.byContradiction q119) q120 (Tropic.Mag.rootMark q16 q17) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q16 q74 0 q18 7 rfl rfl) _ _ (Tropic.spot_intro q16 q74 1 q2 7 rfl rfl) q79 (Tropic.Step.cmp_link _ q17 _ _ q70 q73) _ (Tropic.Mag.plus _ _ _ _ q90 _ q121) q122 :); (Tropic.Mag.finish _ _ q123 :)
   let q126 := Tropic.Step.two q9
   let q127 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q4) fun h => q2) }
   have q128 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q127 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q127 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q9 q127 2 q2 7 rfl rfl) (Tropic.Op.subRow q9 q2 q10)
   have q129 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q128)
   have q142 := fun (q13 : ¬Grow (Scale.R.val p) q4 1) => have q132 := (fun (q130 : Tropic.Cmp q9 q126 q4 q10) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q127 _ _ q10 _ (Tropic.spot_intro q9 q127 0 q10 7 rfl rfl) q4 _
     (Tropic.spot_intro q9 q127 1 q4 7 rfl rfl) q13 q12 _ (@Tropic.Mag.weak q9 q127 _ q126 q4 _ (Tropic.spot_intro q9 q127 1 q4 7 rfl rfl) q10 _ (Tropic.spot_intro q9 q127 0 q10 7 rfl rfl) q130 (@Tropic.Step.cmp_z q9 _ q4 q10 q13)
     (@Tropic.Mag.twoMark q9 _)) (@Tropic.checked q9 q127 _ 7 rfl rfl)) :); have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q127 0 q10 7 rfl rfl) q132 :); have q137 := (fun (q125 : ¬Tropic.Cmp q9 q126 q4 q2) =>
     have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q127 2 q2 7 rfl rfl) q125 :); have q135 := (Tropic.Lin.plus q9 q127 false q4 (Tropic.Pack.spot (Nat.pow 7 0)) q133 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) q134 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q9 _ 1 q4 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q135) 0 (@Tropic.checked q9 q127 _ 7 rfl rfl) (Tropic.Step.cmp_z q9
     (Scale.R.val p) q4 q10 q13) :) :); have q138 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q137) (Tropic.Step.cmp_z q9 (Scale.R.val p) q4 q10 q13) :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q127 2 q2 7 rfl rfl) _ _ (Tropic.spot_intro q9 q127 0 q10 7 rfl rfl) (Classical.byContradiction q124) q138 (Tropic.Mag.rootMark q9 (Scale.R.val p)) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q127 1 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q127 2 q2 7 rfl rfl) (Classical.byContradiction q137) (Tropic.Step.cmp_z q9 (Scale.R.val p) q4 q10 q13) (Tropic.Mag.twoMark q9 (Scale.R.val p)) :);
     have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 0 q10 7 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 1 q4 7 rfl rfl) q13 q12 _ (Tropic.Mag.plus _ _ _ _ q139 _ q140) (@Tropic.checked q9 q127 _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ q141 :)
   let q144 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q10) fun h => q6) (Tropic.fork q9 2 (fun h => q5) fun h => q3) }
   have q145 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q144 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 3 q3 7 rfl rfl) (Tropic.Op.subRow q9 q3 q5)
   have q146 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q145)
   have q161 := Tropic.checked q9 q144 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
   have q163 := fun (q1 : ¬Grow (Scale.R.val p) q6 1) => have q152 := (fun (q147 : Tropic.Cmp q9 q126 q6 q3) => have q148 := (Tropic.Step.cmp_link _ _ _ _ q147 (Tropic.Step.cmp_z q9 (Scale.R.val p) q6 q10 q1) :);
     have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q144 3 q3 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 0 q10 7 rfl rfl) (@t _ (Classical.byContradiction q124)) q148 (Tropic.Mag.rootMark q9 (Scale.R.val p)) :);
     have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q144 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 3 q3 7 rfl rfl) q147 (Tropic.Step.cmp_z q9 (Scale.R.val p) q6 q10 q1) (Tropic.Mag.twoMark q9 (Scale.R.val p)) :);
     have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q144 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 1 q6 7 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q149 _ q150) (@Tropic.checked q9 q144 _ 7 rfl rfl) :);
     (Tropic.Mag.finish _ _ q151 :) :); have q153 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q144 3 q3 7 rfl rfl) q152 :); have q157 := (fun (q143 : ¬Tropic.Cmp q9 q126 q6 q5) =>
     have q154 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q144 2 q5 7 rfl rfl) q143 :); have q155 := (Tropic.Lin.plus q9 q144 false q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q153 (Tropic.Pack.spot
     (Nat.pow 7 2)) q154 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q9 _ 1 q6 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q146 _ q155) 0 (@Tropic.checked q9 q144 _ 7 rfl rfl) (Tropic.Step.cmp_z q9
     (Scale.R.val p) q6 q10 q1) :) :); have q158 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q157) (Tropic.Step.cmp_z q9 (Scale.R.val p) q6 q10 q1) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q144 2 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 0 q10 7 rfl rfl) (@t _ (Classical.byContradiction q142)) q158 (Tropic.Mag.rootMark q9 (Scale.R.val p)) :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q144 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 2 q5 7 rfl rfl) (Classical.byContradiction q157) (Tropic.Step.cmp_z q9 (Scale.R.val p) q6 q10 q1) (Tropic.Mag.twoMark q9 (Scale.R.val p)) :);
     have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q144 0 q10 7 rfl rfl) _ _ (Tropic.spot_intro q9 q144 1 q6 7 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q159 _ q160) q161 :); (Tropic.Mag.finish _ _ q162 :)
   exact @id (Grow (Scale.R.val p) (rise R f i) 1) (Classical.byContradiction q163))

variable (t : f.Tame p)

theorem legal_rise : Legal (R.rise f) := by unfold rise; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Curve.legal_run J) (legal_auto f J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_mark R J) a))))) (Plot.app (Plot.app (Curve.legal_run J) (legal_auto f J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
  (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ)
  (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_mark R J) a)))) (legal_auto 1 J)))))

include t
theorem rise_mod (i) : G.Mod (R.rise f i) := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 let q4 := Tropic.Step.one q3
                                                 let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                                                 have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h =>
                                                   rise R f i) }) 1 q4 7 rfl rfl
                                                 have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                                 let q11 := Tropic.Step.two q3
                                                 have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                                                 have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => rise R f i) })
                                                   (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                                 have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h =>
                                                   rise R f i) }) 0 q7 7 rfl rfl
                                                 have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => rise R f i) }) 2
                                                   (Scale.R.val p) 7 rfl rfl
                                                 have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => rise R f i) }) 3
                                                   (rise R f i) 7 rfl rfl
                                                 have q28 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => rise R f i) })
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                                 have q30 := fun (q1 : ¬Scale.Mod G (rise R f i)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (rise R f i) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (rise R f i) q4
                                                   (rise_tame R _ t i) q5 :); have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) => have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14
                                                   (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15)
                                                   (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 (rise_tame R _ t i) q5 q17 :);
                                                   have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :);
                                                   have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22 (Tropic.Step.cost_ub _ _ q20) q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                                   (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8 (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :);
                                                   have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q24) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                                   have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 (rise_tame R _ t i) q5 q25 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                                 exact Classical.byContradiction q30)

def start : ℝˢ := f (-R.r)

theorem start_tame : R.start f ≼ₐ[p.val] 1 := t (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := -hintCast R.r
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Tropic.Step.one q5
                                                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                     have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h =>
                                                       Tropic.Step.zero q5) }) 1 q2 7 rfl rfl
                                                     have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h =>
                                                       Tropic.Step.zero q5) }) 2 (hintCast R.r) 7 rfl rfl
                                                     have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h =>
                                                       Tropic.Step.zero q5) }) 3 (Tropic.Step.zero q5) 7 rfl rfl
                                                     have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.negRow q5 (hintCast R.r))
                                                     have q14 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q13)
                                                     have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h =>
                                                       Tropic.Step.zero q5) }) 0 q6 7 rfl rfl
                                                     have q22 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) })
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                       (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                     have q24 := fun (q1 : ¬Grow (Scale.R.val p) q2 1) => have q17 := (fun (q9 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q2 (hintCast R.r)) => have q15 := (Tropic.Lin.plus q5
                                                       ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2) (Tropic.fork q5 2 (fun h => hintCast R.r) fun h => Tropic.Step.zero q5) }) false q2 (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ false q2 true _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :);
                                                       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5
                                                       (Scale.R.val p) q2 q6 q1) :) :); have q18 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) :);
                                                       have q20 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q19 (@tame G p R) q18 (Tropic.Mag.rootMark q5 (Scale.R.val p)) :); have q21 := (Tropic.Mag.plus _ _ _ _ q20 _
                                                       (@Tropic.Mag.weak q5 _ _ _ q2 _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q5 (Scale.R.val p) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                                                       have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q10 q1 q8 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                     exact Classical.byContradiction q24))
theorem start_mod : G.Mod (R.start f) := by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                             let q4 := Tropic.Step.one q3
                                             let q7 := Tropic.Step.cost q3 (Scale.R.val p)
                                             have q8 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => start R f) }) 1 q4 7 rfl rfl
                                             have q9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q8)
                                             let q11 := Tropic.Step.two q3
                                             have q14 := fun (q12 : Tropic.Good q3 false false q7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q12)
                                             have q16 := Tropic.Mag.ofUnit q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => start R f) }) (Scale.v G)
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q9
                                             have q21 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h =>
                                               start R f) }) 0 q7 7 rfl rfl
                                             have q22 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => start R f) }) 2
                                               (Scale.R.val p) 7 rfl rfl
                                             have q26 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => start R f) }) 3
                                               (start R f) 7 rfl rfl
                                             have q28 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q7) fun h => q4) (Tropic.fork q3 2 (fun h => Scale.R.val p) fun h => start R f) })
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 7 3))))) 7 rfl rfl
                                             have q30 := fun (q1 : ¬Scale.Mod G (start R f)) => have q5 := (Tropic.Step.cmp_z q3 (Scale.v G) (start R f) q4 q1 :); have q6 := (Tropic.Step.cmp_link q3 (Scale.R.val p) (start R f) q4
                                               (start_tame R _ t) q5 :); have q20 := (fun (q10 : Tropic.Cmp q3 q11 q7 q4) => have q15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ _ q8 q10 q14
                                               (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 q7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q15)
                                               (@Tropic.checked q3 _ _ 7 rfl rfl) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) _ _ q8 (start_tame R _ t) q5 q17 :);
                                               have q19 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 7 rfl rfl) q1 q6 _ q18 (@Tropic.checked q3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q19 :) :);
                                               have q23 := (Tropic.Mag.weak _ _ _ q11 _ _ q21 _ _ q22 (Tropic.Step.cost_ub _ _ q20) q14 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _
                                               (@Tropic.Mag.weak q3 _ _ _ _ _ q22 q4 _ q8 (@Scale.R.mod G p) (@Tropic.Step.cmp_link q3 q11 q7 _ (Tropic.Step.cost_ub _ _ q20) q14) (@Tropic.Mag.rootMark q3 _)) :);
                                               have q25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q16 _ q24) (@Tropic.checked q3 _ _ 7 rfl rfl) :);
                                               have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q8 (start_tame R _ t) q5 q25 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q6 _ q27 q28 :); (Tropic.Mag.finish _ _ q29 :)
                                             exact Classical.byContradiction q30)

include x in
theorem trace :
    (X.bend f).tr - G.res' (R.start f) (R.start_mod f t) =
      Scale.sum (fun i =>
        G.res' (R.rise f i) (R.rise_mod f t i) * (X.cut (R.mark i)).dim) := by
  refine Eq.trans ?_ ((R.telescope (fun j => ((X.bend (R.head j)).bend f).tr) (by exact fun I => plot_fun fun J r x a => Plot.app (Ray.legal_tr J) (Plot.app (Plot.app (Ray.legal_bend J) (Plot.app (Plot.app (Ray.legal_bend J)
    (legal_auto X J)) (Plot.app (legal_head R J) a))) (legal_auto f J)))).trans ?_)
  · (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.tr (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) - Scale.res' G (start R f) (start_mod R f t) * dim (E.V w) = Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R R.r).run
       (head R R.r).mono (head R R.r).mod (head R R.r).legal) f.run f.mono f.mod f.legal) - Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (-R.r)).run (head R (-R.r)).mono (head R (-R.r)).mod (head R
       (-R.r)).legal) f.run f.mono f.mod f.legal) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := start_mod R _ t
        have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.tr ((Ray.bend X f).val w) - Scale.res' G (start R f) q1 * dim (E.V w) = Flag.tr ((Ray.bend (Ray.bend X (head R R.r)) f).val w) - Flag.tr ((Ray.bend (Ray.bend X (head R
          (-R.r))) f).val w)) q0
        exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@stat_const G κ C E _)) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) q2)); intro w; 
                      (suffices q0 : ∀ (x12 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x12) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x12)) x12) (@And (@LE.le (NSA.Obj.El (fixed ℝ)) _
                         (hintCast (-R.r)) x12) (x12 ≤ hintCast R.r))) → f.run x12 - start R f * 1 = f.run ((head R R.r).run x12) - f.run ((head R (-R.r)).run x12) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.dim G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                          have q2 := Stage.Val.mul_l q1 (Stage.scalar_rep _ (start_mod R _ t))
                          have q3 := Stage.Val.sub (@Stage.Eval.tr G κ C _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) q2
                          have q4 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                          have q5 := Stage.Eval.rescore q4 _ (@Curve.mono G (head R R.r)) (@Curve.mod G (head R R.r)) (@Curve.legal G (head R R.r))
                          have q6 := Stage.Eval.rescore q5 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                          have q7 := Stage.Eval.rescore q4 _ (@Curve.mono G (head R (-R.r))) (@Curve.mod G (head R (-R.r))) (@Curve.legal G (head R (-R.r)))
                          have q8 := Stage.Eval.rescore q7 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                          have q9 := Stage.Val.sub (Stage.Eval.tr q6) (Stage.Eval.tr q8)
                          have q10 := Stage.usingHyp _ (Stage.eq q3 q9) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q4 _ _)) (x w)
                          exact Stage.finish _ q10 q0))
    rintro z _ _ _ ⟨_,a,b⟩
    dsimp [head,clip,start]; push_cast at *
    rw [max_eq_right (a.trans b),min_self,min_eq_left b,max_self,
      min_eq_right (a.trans b),min_eq_right a,mul_one]
  · (suffices q0 : ∀ (i : NSA.Obj.El (Edge R)), Ray.tr (Ray.bend (Ray.bend X (head R (mark R i))) f) - Ray.tr (Ray.bend (Ray.bend X (head R (mark R i - 1))) f) = Scale.res' G (rise R f i) (rise_mod R f t i) * Cut.dim (Ray.cut X (hintCast
       (mark R i))) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q19 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (Edge R)) (q3 : Plot q2) => have q4 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q1 :); have q5 := (Plot.app (@legal_head G p R q1) (Plot.app
          (@legal_mark G p R q1) q3) :); have q6 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) q5 :); have q7 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q6) (@legal_auto _ _ _ (@Curve.instAllLegal G) f q1) :);
          have q8 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (@Ray.legal_tr G κ C E q1) q7) :); have q11 := (fun (q9 : NSA.Obj.El q1.obj) => @instSubHy._proof_1 ℤ Int.instSub (mark R (q2 q9)) 1 :); have q12 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q13 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q12 (Plot.app (@legal_mark G p R q1) q3) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (fixed ℤ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q11 (Transfer.Prog.plot_push _ (fun ρ => ℤ) q13 q14) :); have q16 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q4) (Plot.app
          (@legal_head G p R q1) q15) :); have q17 := (Plot.app (Plot.app (@Ray.legal_bend G κ C E q1) q16) (@legal_auto _ _ _ (@Curve.instAllLegal G) f q1) :); (Plot.app q8 (Plot.app (@Ray.legal_tr G κ C E q1) q17) :)
        have q20 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.tr
          (Ray.bend (Ray.bend X (head R (mark R i))) f) - Ray.tr (Ray.bend (Ray.bend X (head R (mark R i - 1))) f)) q19
        have q21 := @instSmallEdge G p R
        have q22 := @Scale.small_hFinite _ _ q21
        have q23 := @testable_sub _ (HFinset.pred (HFinset.univ (Edge R))) (@Scale.Small.testable _ _ q21)
        have q24 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q23
        have q25 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q21)
        have q26 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Ray.tr (Ray.bend (Ray.bend X (head R (mark R i))) f) - Ray.tr (Ray.bend
          (Ray.bend X (head R (mark R i - 1))) f)) q20
        have q42 := fun (q27 : Probe) (q28 : NSA.Obj.El q27.obj → NSA.Obj.El (Edge R)) (q29 : Plot q28) => have q30 := (Plot.app (@Scale.legal_res' G q27) (Plot.app (@legal_rise G p R f q27) q29) :); have q32 := (fun
          (q31 : NSA.Obj.El q27.obj) => rise_mod R _ t (q28 q31) :); have q33 := (@Plot.app _ _ _ _ _ _ _ _ q30 q32 (plot_proof q32) :); have q34 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C E) X q27 :); have q37 := (fun
          (q35 : NSA.Obj.El q27.obj) => @hintCast._proof_1 ℝ Real.instIntCast (mark R (q28 q35)) :); have q38 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q27 :);
          have q39 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q38 (Plot.app (@legal_mark G p R q27) q29) :); have q40 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Ray.legal_cut G κ C E q27) q34) (fun i => hintCast (mark R (q28 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q39) :); (Plot.app (Plot.app (@Scale.legal_mul G q27) q33) (Plot.app (@Cut.legal_dim G κ C E q27) q40) :)
        have q43 := rise_mod R _ t
        have q44 := @legal_fun (NSA.Obj.El (Edge R)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (Edge R)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.res' G
          (rise R f i) (q43 i) * Cut.dim (Ray.cut X (hintCast (mark R i)))) q42
        have q45 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (Edge R)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (Edge R)))) (fun i => Scale.res' G (rise R f i) (q43 i) * Cut.dim (Ray.cut X (hintCast
          (mark R i)))) q44
        have q46 := @instSupportCount (Edge R) (HFinset.univ (Edge R))
        have q47 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q24 q25 _ q46
        have q48 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q26 q45 True.intro q0)); intro i; 
                        (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (mark R i)).run (head R (mark R i)).mono (head R (mark R i)).mod (head R
                           (mark R i)).legal) f.run f.mono f.mod f.legal) - Flag.tr (Flag.rescore (Flag.rescore (X.val w) (head R (mark R i - 1)).run (head R (mark R i - 1)).mono (head R (mark R i - 1)).mod (head R
                           (mark R i - 1)).legal) f.run f.mono f.mod f.legal) = Scale.res' G (rise R f i) (rise_mod R f t i) * Sub.dim ((X.val w).cut (hintCast (mark R i))) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            have q1 := rise_mod R _ t i
                            have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.tr ((Ray.bend (Ray.bend X (head R (mark R i))) f).val w) - Flag.tr ((Ray.bend (Ray.bend X (head R (mark R i - 1))) f).val w) = Scale.res' G (rise R f i) q1 * Sub.dim
                              ((Ray.cut X (hintCast (mark R i))).val w)) q0
                            exact Stat.same (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) (@Stat.mul G κ C E _ _ (@Cut.stat_dim G κ C E _) _) q2)); intro w; 
                                          (suffices q0 : ∀ (x13 : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x13) → (Scale.Mod G y) → (@And (@Eq (NSA.Obj.El (fixed ℝ)) (hintCast (hfloor x13)) x13) (@And (@LE.le
                                             (NSA.Obj.El (fixed ℝ)) _ (hintCast (-R.r)) x13) (x13 ≤ hintCast R.r))) → @Eq (NSA.Obj.El (fixed ℝ)) (f.run ((head R (mark R i)).run x13) - f.run ((head R (mark R i - 1)).run x13)) (@HMul.hMul
                                             (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (rise R f i) (@ite (NSA.Obj.El (fixed ℝ)) (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x13)
                                             (@Classical.propDecidable (@LE.le (NSA.Obj.El (fixed ℝ)) _ (hintCast (mark R i)) x13)) 1 0)) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                                              have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i))) (@Curve.mod G (head R (mark R i))) (@Curve.legal G (head R (mark R i)))
                                              have q3 := Stage.Eval.rescore q2 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                                              have q4 := Stage.Eval.rescore q1 _ (@Curve.mono G (head R (mark R i - 1))) (@Curve.mod G (head R (mark R i - 1))) (@Curve.legal G (head R (mark R i - 1)))
                                              have q5 := Stage.Eval.rescore q4 _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f)
                                              have q6 := Stage.Val.sub (Stage.Eval.tr q3) (Stage.Eval.tr q5)
                                              have q7 := Stage.Mark.dim (Stage.Eval.cut q1 (hintCast (mark R i)))
                                              have q8 := Stage.Val.mul_l q7 (Stage.scalar_rep _ (rise_mod R _ t i))
                                              have q9 := Stage.usingHyp _ (Stage.eq q6 q8) (@Stage.Two.hyp G κ C _ _ _ _ _ _ (@stage_ZOn G κ C _ _ _ _ _ _ q1 _ _)) (x w)
                                              exact Stage.finish _ q9 q0))
    rintro z _ _ _ ⟨h,_,_⟩
    dsimp [head,rise]
    obtain ⟨a,b⟩ := R.clip_step i
    rw [a,b,← h]
    split
    · rw [min_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            have q3 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hintCast (mark R i)) (hintCast (hfloor z))
                            have q4 := @Iff.mpr _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true
                              (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hintCast (mark R i)) (hintCast (hfloor z)))) q3 (@Iff.mp _ _ q3 qi1)
                            have q5 := fun (q1 : ¬LE.le (α := NSA.Obj.El (fixed ℝ)) (hintCast (mark R i)) (hintCast (hfloor z))) => q1 q4
                            exact Classical.byContradiction q5)),min_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qi1
                                                                                   let q2 : (Hy ℝ) := hintCast (mark R i)
                                                                                   let q3 := q2 - 1
                                                                                   let q4 : (Hy ℝ) := hintCast (hfloor z)
                                                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                   let q7 := Tropic.Step.one q6
                                                                                   let q8 := Tropic.Op.sub q6 q3 q4
                                                                                   let q9 := Tropic.Op.sub q6 q2 q4
                                                                                   let q10 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q3) (Tropic.fork q6 1 (fun h => q7) fun h => q2))
                                                                                                                      (Tropic.fork q6 3 (fun h => q8) (Tropic.fork q6 4 (fun h => q4) fun h => q9)) }
                                                                                   have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q4 13 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q6 q10 0 q3 13 rfl rfl) (Tropic.Op.subRow q6 q3 q4)
                                                                                   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 4 q4 13 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q6 q10 2 q2 13 rfl rfl) (Tropic.Op.subRow q6 q2 q4)
                                                                                   have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                                                                   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 0 q3 13 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q7 13 rfl rfl) _ _
                                                                                     (Tropic.spot_intro q6 q10 2 q2 13 rfl rfl) (Tropic.Op.subRow q6 q2 q7)
                                                                                   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                                                                   have q20 := @Iff.mp _ (Tropic.Good q6 true true q9) (Tropic.Op.leSub q6 q2 q4) qi1
                                                                                   have q21 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q10 5 q9 13 rfl rfl) q20
                                                                                   have q25 := fun (q1 : ¬q3 ≤ q4) => have q18 := (fun (q16 : ¬Tropic.Good q6 true false q8) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q4)
                                                                                     (@Tropic.Step.sign_cover q6 q8 q16)) :); have q19 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q10 3 q8 13 rfl rfl)
                                                                                     (Classical.byContradiction q18) :); have q22 := (Tropic.Lin.plus q6 q10 true q7 (Tropic.Pack.spot (Nat.pow 13 3)) q19 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                     (Nat.pow 13 5))) q21 :); have q23 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) _ q22 :);
                                                                                     (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                                                                        (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q23 0 (@Tropic.checked q6 q10 _ 13 rfl rfl) (Tropic.Step.pos_one q6) :)
                                                                                   exact Classical.byContradiction q25)),mul_one]
    · rw [min_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                           have q4 := Tropic.Op.subRow q3 (hintCast (hfloor z)) (hintCast (mark R i))
                           let q5 := Tropic.Op.sub q3 (hintCast (hfloor z)) (hintCast (mark R i))
                           have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => hintCast (mark R i)) (Tropic.fork q3 2 (fun h => hintCast (hfloor z)) fun h => Tropic.Op.sub q3
                             (hintCast (mark R i)) (hintCast (hfloor z))) }) 0 q5 9 rfl rfl
                           have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => hintCast (mark R i)) (Tropic.fork q3 2 (fun h => hintCast (hfloor z)) fun h => Tropic.Op.sub q3
                             (hintCast (mark R i)) (hintCast (hfloor z))) }) 1 (hintCast (mark R i)) 9 rfl rfl
                           have q8 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => hintCast (mark R i)) (Tropic.fork q3 2 (fun h => hintCast (hfloor z)) fun h => Tropic.Op.sub q3
                             (hintCast (mark R i)) (hintCast (hfloor z))) }) 2 (hintCast (hfloor z)) 9 rfl rfl
                           have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4)
                           have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q8 _ _ q7 (@Tropic.Op.subRow q3 _ _))
                           have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                           have q14 := fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (hintCast (mark R i)) (hintCast (hfloor z)))) => Iff.mp (@Iff.refl _) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _)
                             (@Tropic.Step.sign_cover q3 _ q12))
                           have q15 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => hintCast (mark R i)) (Tropic.fork q3 2 (fun h => hintCast (hfloor z)) fun h => Tropic.Op.sub q3
                             (hintCast (mark R i)) (hintCast (hfloor z))) }) 3 (Tropic.Op.sub q3 (hintCast (mark R i)) (hintCast (hfloor z))) 9 rfl rfl
                           have q16 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q15 (Classical.byContradiction q14)
                           have q17 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 9 3)) q16
                           have q21 := fun (q1 : ¬LE.le (α := NSA.Obj.El (fixed ℝ)) (hintCast (hfloor z)) (hintCast (mark R i))) => have q19 := (fun (q18 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q18) :);
                             (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => hintCast (mark R i)) (Tropic.fork q3 2 (fun h => hintCast (hfloor z)) fun h => Tropic.Op.sub q3 (hintCast
                                (mark R i)) (hintCast (hfloor z))) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q17 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q19 :)
                           exact Classical.byContradiction q21)),min_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                                                                                  rename_i qi1
                                                                                  let q2 : (Hy ℝ) := hintCast (hfloor z)
                                                                                  let q3 : (Hy ℝ) := hintCast (mark R i)
                                                                                  let q4 := q3 - 1
                                                                                  have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                  let q7 := Tropic.Op.sub q6 q3 q2
                                                                                  let q8 := Tropic.Step.one q6
                                                                                  let q9 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                  have q10 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  let q11 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                  let q12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q11
                                                                                  have q13 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q12
                                                                                  have q14 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q10 q13
                                                                                  have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q2) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q2) q14
                                                                                  have q16 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q17 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q12
                                                                                  have q18 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ)
                                                                                    (Tropic.X.NF.setup q6))) q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (@Cash.Proof.z
                                                                                    (Hy ℝ) (Tropic.X.NF.setup q6)) q12 q16 q17
                                                                                  have q19 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q9)
                                                                                  have q20 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q18 q19
                                                                                  have q21 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q7 q8) q15 (Tropic.X.NF.one q6) q20
                                                                                  have q22 := Tropic.X.G.sub _ _ _ _ _ (XRTrop.hInt (mark R i)) (XRTrop.hInt (hfloor z)) (Tropic.Op.subRow q6 q3 q2)
                                                                                  have q25 := fun (q23 : Tropic.Good q6 true true q7) => Iff.mp (@Iff.refl _) qi1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q2) q23)
                                                                                  have q26 := Tropic.X.Gap.pos _ _ (Tropic.X.G.gap _ _ _ q22 rfl) q25
                                                                                  let q27 := Tropic.Op.sub q6 q2 q4
                                                                                  have q28 := Tropic.X.NF.sub _ _ _ q4 _ _ _ (Tropic.Op.subRow q6 q3 q8) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.one q6) q18
                                                                                  have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                  have q31 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
                                                                                  have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q29 q30 q31
                                                                                  have q33 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q9)
                                                                                  have q34 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q32 q33
                                                                                  have q35 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q2 q4) (Tropic.X.NF.atom q6 q2) q28 q34
                                                                                  have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                  have q37 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q16 q36 q31
                                                                                  have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q37 q10 q31
                                                                                  have q39 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ true q27 false _ _ q21 q26) q35 q38
                                                                                  have q40 := @Iff.mpr _ (Tropic.Good q6 true true q27) (Tropic.Op.leSub q6 q2 q4) q39
                                                                                  exact Classical.byContradiction (fun (q1 : ¬q2 ≤ q4) => q1 q40))),sub_self,mul_zero]

end Reel

set_option maxHeartbeats 4000000 in
theorem Bay.Wave.energy {X X' : E.Ray} {F : Bay E p} (x : F.Wave X X')
    (f : Curve G) (t : f.Tame p) :
    (X.bend f).energy =ₐ[p] (X.bend f.sun).tr + (X'.bend f.flip.sun).tr := by
  have e := (x.beam.symm.bendZ t.flip.sun x.snd x.fst).opp.cancel.tr
  rw [Ray.tr_add,Ray.tr_zero] at e
  have k : (X.bend f).energy = (X.bend f.sun).tr - (X.bend f.flip.sun.flip).tr := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Flag.pair (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) (Flag.rescore (X.val w) f.run f.mono f.mod f.legal) = Flag.tr (Flag.rescore (X.val w) (Curve.sun f).run (Curve.sun f).mono
       (Curve.sun f).mod (Curve.sun f).legal) - Flag.tr (Flag.rescore (X.val w) (Curve.flip (Curve.sun (Curve.flip f))).run (Curve.flip (Curve.sun (Curve.flip f))).mono (Curve.flip (Curve.sun (Curve.flip f))).mod (Curve.flip (Curve.sun
       (Curve.flip f))).legal) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q1 := @id (∀ (w : NSA.Obj.El E.Ω), Flag.pair ((Ray.bend X f).val w) ((Ray.bend X f).val w) = Flag.tr ((Ray.bend X (Curve.sun f)).val w) - Flag.tr ((Ray.bend X (Curve.flip (Curve.sun (Curve.flip f)))).val w)) q0
        exact Stat.same (@Ray.stat_energy G κ C E (Ray.bend X f)) (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_tr G κ C E _) (@Ray.stat_tr G κ C E _)) q1)); intro w; 
                      (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → f.run x * f.run x = (Curve.sun f).run x - (Curve.flip (Curve.sun (Curve.flip f))).run x from (by
                          set_option backward.isDefEq.respectTransparency false in
                          have q1 := @Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (stageOf (X.val w) (X.val w))
                          have q2 := Stage.Eval.rescore q1 _ (@Curve.mono G (Curve.sun f)) (@Curve.mod G (Curve.sun f)) (@Curve.legal G (Curve.sun f))
                          have q3 := @Curve.mono G (Curve.flip (Curve.sun (Curve.flip f)))
                          have q4 := @Curve.mod G (Curve.flip (Curve.sun (Curve.flip f)))
                          have q5 := @Curve.legal G (Curve.flip (Curve.sun (Curve.flip f)))
                          have q6 := Stage.Val.sub (Stage.Eval.tr q2) (Stage.Eval.tr (Stage.Eval.rescore q1 _ q3 q4 q5))
                          have q7 := Stage.eq (@Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))
                            (@Stage.Eval.rescore G κ C _ _ _ _ _ _ (@Stage.Eval.x G κ C _ _ _ _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))) q6
                          exact Stage.finish _ q7 q0))
    intros; dsimp [Curve.sun,Curve.flip]; rw [neg_neg]; (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 _ _ _
                                                         let q2 := fixed ℝ
                                                         let q3 := f.run qi1
                                                         let q4 := q3 * q3
                                                         let q5 := max q3 0
                                                         let q6 := q5 ^ 2
                                                         let q7 := -q3
                                                         let q8 := max q7 0
                                                         let q9 := q8 ^ 2
                                                         let q10 := -q9
                                                         let q11 := q6 - q10
                                                         have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q14 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
                                                         let q15 := Tropic.Step.two q14
                                                         let q16 := Tropic.Op.sub q14 q5 q3
                                                         let q20 := Tropic.Op.sub q14 q4 q11
                                                         have q21 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         have q22 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 1 q21
                                                         have q23 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                         let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q25 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q24
                                                         let q26 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q27 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q26
                                                         have q28 := Tropic.X.NF.mul q14 q3 q3 q4 q25 q25 q27 rfl (Tropic.X.NF.atom q14 q3) (Tropic.X.NF.atom q14 q3) q23
                                                         let q37 := Tropic.Op.sub q14 q8 q7
                                                         let q38 := Tropic.Step.zero q14
                                                         let q39 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q5 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q40 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q39
                                                         have q41 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40
                                                         have q42 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ (Tropic.Op.subRow q14 q5 q38) (Tropic.X.NF.atom q14 q5) (@Eq.refl
                                                           (NSA.Obj.El q2) q38) q41
                                                         have q43 := Tropic.X.D.good _ true q5 false _ _ q42 (Tropic.Op.maxY q14 q3 q38)
                                                         have q44 := Tropic.X.D.donePos _ _ _ _ q43 (Tropic.X.NF.atom q14 q5)
                                                         have q46 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q49 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q39
                                                         have q54 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q55 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q54 q41
                                                         have q56 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q5 q3) (Tropic.X.NF.atom q14 q5) (Tropic.X.NF.atom q14 q3) q55
                                                         have q57 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q46 q54 q57
                                                         let q60 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q8 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q61 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q60
                                                         have q62 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q61
                                                         have q63 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ (Tropic.Op.subRow q14 q8 q38) (Tropic.X.NF.atom q14 q8) (@Eq.refl
                                                           (NSA.Obj.El q2) q38) q62
                                                         have q64 := Tropic.X.D.good _ true q8 false _ _ q63 (Tropic.Op.maxY q14 q7 q38)
                                                         have q65 := Tropic.X.D.donePos _ _ _ _ q64 (Tropic.X.NF.atom q14 q8)
                                                         have q66 := Tropic.X.D.good q14 true q5 false q8 q61 (Tropic.X.NF.atom q14 q8) q65
                                                         have q67 := Tropic.X.NF.sub _ q38 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ _ (Tropic.Op.negRow q14 q3) rfl (Tropic.X.NF.atom q14 q3) q54
                                                         have q68 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q69 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q68 q62
                                                         have q70 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q8 q7) (Tropic.X.NF.atom q14 q8) q67 q69
                                                         have q71 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q71 q68 q57
                                                         let q74 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q24
                                                         have q75 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q74
                                                         have q76 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q71 q75
                                                         have q77 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q50
                                                         have q78 := @Cash.Proof.left1 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q50 q25 q74 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q50 q68 q77
                                                         have q84 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         let q86 := Tropic.Op.mul q14 q8 q37
                                                         have q88 := Tropic.Step.prod_sign _ _ q37 q86 rfl _ false q65 (Tropic.Op.maxX q14 q7 q38)
                                                         have q92 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q8 _ _ _ 1 1 q21
                                                         have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                                         let q94 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q8 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q95 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q94
                                                         have q96 := Tropic.X.NF.mul q14 q8 q8 q9 q61 q61 q95 (Tropic.Op.powTwo q14 q8) (Tropic.X.NF.atom q14 q8) (Tropic.X.NF.atom q14 q8) q93
                                                         have q98 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         let q99 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q94
                                                         have q100 := @Cash.Proof.preB _ (Tropic.X.NF.setup q14) q5 _ _ _ 1 1 q21
                                                         have q101 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q100 rfl
                                                         have q102 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39
                                                         have q103 := @Cash.Proof.preR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 q39 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q39 1 q102
                                                         have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
                                                         let q105 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q5 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14))
                                                         let q106 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q105
                                                         let q107 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 1 q39
                                                         let q108 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q107
                                                         have q109 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q108
                                                         have q110 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q101 q104 q109
                                                         have q111 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q39
                                                         have q112 := @Cash.Proof.preL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q39 q39 1 q111
                                                         have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q112 (@Eq.refl Bool true)
                                                         have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                         have q115 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q108 q27
                                                         have q116 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q40 q74 q74 q108 q27 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q27 q108) q113 q114 q115
                                                         have q117 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q27
                                                         have q118 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q107 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         let q119 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q27
                                                         let q120 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q107
                                                         have q121 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q119 q120
                                                         have q122 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q117 q118 q121
                                                         have q123 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q110 q116 q122
                                                         have q126 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105
                                                         have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q126 (@Eq.refl Bool true)
                                                         have q128 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q107
                                                         have q129 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q128 (@Eq.refl Bool true)
                                                         let q130 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q105
                                                         let q131 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q107
                                                         have q132 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q130 q131
                                                         have q133 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q127 q129 q132
                                                         have q134 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q107 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have q135 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         let q136 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q105
                                                         have q137 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q136 q27
                                                         have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q135 q137
                                                         have q139 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q136 q27)
                                                         have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q138 q134 q139
                                                         have q142 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q136
                                                         let q143 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q136
                                                         have q144 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q143 q27
                                                         have q145 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q142 q144
                                                         have q147 := Tropic.X.NF.mul _ q5 q5 q6 _ _ _ (Tropic.Op.powTwo q14 q5) (Tropic.X.NF.atom q14 q5) (Tropic.X.NF.atom q14 q5) q101
                                                         have q148 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q149 := Tropic.X.NF.sub _ q38 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) _ _ (Tropic.Op.negRow q14 q9) (@Eq.refl (NSA.Obj.El q2) q38) q96 q148
                                                         have q150 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106
                                                         have q151 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q98 q150
                                                         have q152 := Tropic.X.NF.sub q14 q6 q10 q11 q106 q99 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q95 q106) (Tropic.Op.subRow q14 q6 q10) q147 q149 q151
                                                         have q153 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q154 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q136 q95 q106 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q148 q153 q57
                                                         have q155 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q27
                                                         have q156 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q143 q27 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q95 q106) (@Cash.Proof.z (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14)) q27 q154 q155
                                                         have q157 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q4 q11) q28 q152 q156
                                                         have q163 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q169 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
                                                         have q170 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60
                                                         have q171 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q5 _ _ _ 1 q170
                                                         have q172 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q171 rfl
                                                         let q173 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q5 1 q60
                                                         let q174 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q173
                                                         let q175 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q107
                                                         have q176 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q174 q175
                                                         have q177 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q172 q169 q176
                                                         have q178 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                                                         have q179 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q170
                                                         have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q179 rfl
                                                         let q181 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q3 1 q60
                                                         let q182 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q181
                                                         let q183 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q26
                                                         have q184 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q182 q183
                                                         have q185 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q180 q178 q184
                                                         have q186 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q174 q183
                                                         have q187 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q175 q182
                                                         have q188 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q174 q183) (@Cash.Proof.node (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14) q175 q182)
                                                         have q189 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q186 q187 q188
                                                         have q190 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q177 q185 q189
                                                         have q192 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q173
                                                         have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q192 (@Eq.refl Bool true)
                                                         have q194 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q26
                                                         have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q194 rfl
                                                         let q196 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q173
                                                         let q197 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q26
                                                         have q198 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q196 q197
                                                         have q199 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q193 q195 q198
                                                         have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q128 rfl
                                                         have q201 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q181
                                                         have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q201 (@Eq.refl Bool true)
                                                         let q203 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q181
                                                         have q204 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q203
                                                         have q205 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q200 q202 q204
                                                         let q206 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q196 q197
                                                         let q207 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q120 q203
                                                         have q208 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q206 q207
                                                         have q209 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q199 q205 q208
                                                         have q210 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q206
                                                         have q211 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q206) q207
                                                         have q212 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q210 q211
                                                         have q214 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q60
                                                         have q215 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q3 _ _ _ 1 q214
                                                         have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q215 rfl
                                                         let q217 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q181
                                                         have q218 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q95 q217
                                                         have q219 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q93 q216 q218
                                                         have q220 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
                                                         have q221 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q217 q27
                                                         have q222 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q61 q25 q25 q217 q27 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q27 q217) q220 q23 q221
                                                         have q223 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q95 q27
                                                         have q224 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q181 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         let q225 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q95 q27
                                                         have q226 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q225 q203
                                                         have q227 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q223 q224 q226
                                                         have q228 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q219 q222 q227
                                                         have q230 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q231 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q98 q230 q57
                                                         have q232 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q181 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         let q233 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 2, 0⟩) q181
                                                         have q234 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q225 q203 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q183) q233 (@Cash.Proof.z (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q231 q232 q57
                                                         have q236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q192 rfl
                                                         let q238 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q173
                                                         have q239 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q130 q238
                                                         have q240 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q130 q238) q131
                                                         have q241 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q239 q240
                                                         have q243 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q233 q131
                                                         have q244 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q130
                                                         have q245 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q183 q238
                                                         let q246 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q99 q130
                                                         let q247 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q238 q183
                                                         have q248 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q246 q247
                                                         have q249 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q244 q245 q248
                                                         have q250 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q246 q247) (@Cash.Proof.node (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14) q131 q233)
                                                         have q251 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q249 q243 q250
                                                         have q253 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q134 q232 q57
                                                         have q254 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q135 q142
                                                         have q255 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q173 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                         have q256 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q26 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q257 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q196 q197 q238 q183 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q27 q27 q255 q256 q155
                                                         let q258 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q143 q27
                                                         have q259 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q206 q246 q247 q143 q27 q258 q254 q257 q144
                                                         have q260 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q258
                                                         have q261 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q259 q253 q260
                                                         have q273 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q136 q99
                                                         have q275 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q27 q143
                                                         let q283 := Tropic.Op.mul q14 q5 q16
                                                         have q284 := Tropic.X.NF.mul _ q5 _ q283 _ _ _ rfl (Tropic.X.NF.atom q14 q5) q56 q110
                                                         have q285 := Tropic.Step.prod_sign _ _ q16 q283 rfl _ false q44 (Tropic.Op.maxX q14 q3 q38)
                                                         have q286 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q126 rfl
                                                         have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q128 rfl
                                                         let q288 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q105
                                                         have q289 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q288 q120
                                                         have q290 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q286 q287 q289
                                                         have q291 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q4 false _ _ q284 q285) q290
                                                         have q293 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q163 q230 q57
                                                         have q294 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q119 q120 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q136 q183) q131 (@Cash.Proof.z
                                                           (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q293 q134 q57
                                                         have q295 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q107 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                         have q296 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q105 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q297 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q183
                                                         let q298 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q183
                                                         have q299 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q136 q183 q288 q106 q298 q296 q297
                                                         have q300 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q298
                                                         have q301 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q299 q295 q300
                                                         have q303 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q183
                                                         have q304 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q106 q183 q136 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q183 q153 q303
                                                         have q306 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q314 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q50 q25
                                                         have q316 := Tropic.X.D.good _ true q16 false _ _ q70 (Tropic.Op.maxX q14 q7 q38)
                                                         have q317 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q25
                                                         have q318 := @Cash.Proof.right0 (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q61 q25 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q60) (@Cash.Proof.z
                                                           (NSA.Obj.El q2) (Tropic.X.NF.setup q14)) q25 q84 q317
                                                         have q321 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q49 q68 q57
                                                         have q323 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q14 q16 q37)
                                                         have q325 := Tropic.Step.prod_sign _ _ _ _ q323 false false (Tropic.Op.maxX q14 q3 q38) (Tropic.Op.maxX q14 q7 q38)
                                                         have q329 := fun (q1 : ¬q4 = q11) => have q33 := (fun (q31 : Tropic.Good q14 false false q20) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q14 q4 q11) q31) :); have q159 := (fun
                                                           (q34 : ¬Tropic.Good q14 false false q5) => have q52 := (fun (q45 : ¬Tropic.Good q14 false false q16) => have q47 := (Tropic.Step.of_zero _ (Tropic.Op.sub q14 q5 q38) true
                                                           (Tropic.Op.maxComp q14 q3 q38 q45) :); have q48 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q42 q47) q46 :);
                                                           have q51 := (Tropic.X.D.doneNeg q14 true q5 q50 q40 q48 (Tropic.X.NF.atom q14 q5) q49 :); (q34 (Tropic.Step.sign_zero _ _ q44 q51) :) :); have q53 := (Tropic.Step.of_zero _ _ true
                                                           (Classical.byContradiction q52) :); have q59 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q5 _ _ _ q56 q53) q58 :); have q81 := (fun (q36 : ¬Tropic.Cmp q14 q15 q5 q37) =>
                                                           have q73 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q70 q36) q72 :); have q79 := (Tropic.X.D.plus q14 true q5 (@Cash.Proof.node (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14) q50 q25) q74 q50 q59 (Tropic.X.D.plus _ _ _ _ _ _ q66 q73 q76) q78 :); have q80 := (Tropic.X.D.doneNeg _ _ _ _ _ q79 (Tropic.X.NF.atom q14 q5) q49 :); (q34
                                                           (Tropic.Step.sign_zero _ _ q44 q80) :) :); have q82 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q34 :); have q83 := (Tropic.X.D.negate _ _ _ _ _
                                                           (@Tropic.X.D.good q14 _ q8 _ _ q61 q63 (@Tropic.Step.of_zero q14 _ _ (@Tropic.Op.maxComp q14 q7 q38 q82))) q71 :); have q85 := (Tropic.X.D.doneNeg _ _ _ _ _ q83
                                                           (Tropic.X.NF.atom q14 q8) q84 :); have q87 := (Tropic.Step.prod_sign _ _ q37 q86 rfl _ false q85 (Tropic.Op.maxX q14 q7 q38) :); have q90 := (fun
                                                           (q35 : ¬Tropic.Good q14 false false q8) => Tropic.Step.prod_nz q14 q8 q37 q86 (@Eq.refl (NSA.Obj.El q2) q86) q35 q82 (Tropic.Step.sign_zero _ _ q88 q87) :);
                                                           have q91 := (Tropic.Step.prod_left q14 q8 q8 q9 (Tropic.Op.powTwo q14 q8) (Classical.byContradiction q90) :); have q97 := (Tropic.X.D.good q14 false q20 true q9 q95 q96 q91 :);
                                                           have q124 := (Tropic.X.D.good _ false q20 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q56 q56 q123) (@Tropic.Step.prod_left q14 q16 q16 _ rfl (Classical.byContradiction q52)) :);
                                                           have q125 := (Tropic.X.D.good _ false q20 true _ _ (@Tropic.X.NF.mul q14 q5 q16 _ q40 _ _ rfl (Tropic.X.NF.atom q14 q5) q56 q110) (@Tropic.Step.prod_right q14 q5 q16 _ rfl
                                                           (Classical.byContradiction q52)) :); have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q124 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q125 q133) q140 :); have q146 := (Tropic.X.D.plus _ _ _ _ _ _
                                                           (Tropic.X.D.negate q14 false q20 q95 q99 q97 q98) q141 q145 :); have q158 := (@Iff.mpr _ (Tropic.Good q14 false false q20) (Tropic.Op.eqSub q14 q4 q11)
                                                           (Tropic.X.D.donePos _ _ _ _ q146 q157) :); (q1 q158 :) :); have q160 := (Tropic.Step.prod_left q14 q5 q5 q6 (Tropic.Op.powTwo q14 q5) (Classical.byContradiction q159) :);
                                                           have q161 := (fun (q30 : Tropic.Cmp q14 q15 q20 q6) => Tropic.Step.cmp_link _ _ _ _ q30 q33 q160 :); have q162 := (Tropic.X.D.small q14 false q20 true q6 q106 q147 q161 :);
                                                           have q164 := (Tropic.X.D.negate q14 false q20 q106 q136 q162 q163 :); have q168 := (Tropic.X.D.good q14 false q20 false q6 q106 q147 q160 :);
                                                           have q235 := (Tropic.X.D.good _ false q20 true _ _ (@Tropic.X.NF.mul q14 q5 q16 _ q40 _ _ rfl (Tropic.X.NF.atom q14 q5) q56 q110) (@Tropic.Step.prod_left q14 q5 q16 _ rfl
                                                           (Classical.byContradiction q159)) :); have q237 := (Tropic.X.D.good _ false q20 false _ _ (@Tropic.X.NF.mul q14 q5 q8 _ q40 q61 q174 rfl (Tropic.X.NF.atom q14 q5)
                                                           (Tropic.X.NF.atom q14 q8) q172) (@Tropic.Step.prod_left q14 q5 q8 _ rfl (Classical.byContradiction q159)) :); have q242 := (Tropic.X.D.plus _ _ _ _ _ _
                                                           (Tropic.X.D.scale _ _ _ _ _ _ _ _ q235 q133) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q237 q236) q241 :); have q264 := (fun (q167 : Tropic.Good q14 false false q37) =>
                                                           have q191 := (Tropic.X.D.good _ false q20 true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q56 q70 q190) (@Tropic.Step.prod_right q14 q16 q37 _ rfl q167) :);
                                                           have q213 := (Tropic.X.D.plus _ _ _ _ _ _ q168 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q191 q209) q212 :); have q229 := (Tropic.X.D.good _ false q20 true _ _
                                                           (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q70 q70 q228) (@Tropic.Step.prod_left q14 q37 q37 _ rfl q167) :); have q252 := (Tropic.X.D.plus _ _ _ _ _ _
                                                           (Tropic.X.D.negate _ _ _ _ _ q229 q234) q242 q251 :); have q262 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q213 q252 q261) q157 :); have q263 := (@Iff.mpr _
                                                           (Tropic.Good q14 false false q20) (Tropic.Op.eqSub q14 q4 q11) q262 :); (q1 q263 :) :); have q265 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q14 _ q8 _ _ q61 q63
                                                           (@Tropic.Step.of_zero q14 _ _ (@Tropic.Op.maxComp q14 q7 q38 q264))) q71 :); have q266 := (Tropic.X.D.doneNeg _ _ _ _ _ q265 (Tropic.X.NF.atom q14 q8) q84 :);
                                                           have q267 := (Tropic.Step.prod_sign _ _ q37 q86 rfl _ false q266 (Tropic.Op.maxX q14 q7 q38) :); have q269 := (fun (q166 : ¬Tropic.Good q14 false false q8) =>
                                                           Tropic.Step.prod_nz q14 q8 q37 q86 (@Eq.refl (NSA.Obj.El q2) q86) q166 q264 (Tropic.Step.sign_zero _ _ q88 q267) :); have q270 := (Tropic.Step.prod_left q14 q8 q8 q9
                                                           (Tropic.Op.powTwo q14 q8) (Classical.byContradiction q269) :); have q271 := (fun (q165 : Tropic.Cmp q14 q15 q20 q9) => Tropic.Step.cmp_link _ _ _ _ q165 q33 q270 :);
                                                           have q272 := (Tropic.X.D.small q14 false q20 true q9 q95 q96 q271 :); have q274 := (Tropic.X.D.plus q14 false q20 q136 q99 q143 q164 (Tropic.X.D.negate _ _ _ _ _ q272 q98) q273 :);
                                                           have q278 := (fun (q19 : ¬Tropic.Cmp q14 q15 q20 q4) => have q29 := (Tropic.X.D.small q14 false q20 false q4 q27 q28 q19 :);
                                                           have q276 := (Tropic.X.D.plus q14 false q20 q27 q143 q258 q29 q274 q275 :); have q277 := (@Iff.mpr _ (Tropic.Good q14 false false q20) (Tropic.Op.eqSub q14 q4 q11)
                                                           (Tropic.X.D.donePos _ _ _ _ q276 q157) :); (q1 q277 :) :); have q280 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q278) q33 :); have q281 := (fun
                                                           (q279 : Tropic.Cmp q14 q15 q4 q6) => Tropic.Step.cmp_link _ _ _ _ q279 q280 q160 :); have q282 := (Tropic.X.D.small q14 true q4 true q6 q106 q147 q281 :); have q309 := (fun
                                                           (q18 : ¬Tropic.Cmp q14 q15 q4 (Tropic.Op.mul q14 q16 q16)) => have q292 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q56 q56 q123) q18 :);
                                                           have q302 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q292 q294) q291 q301 :); have q305 := (Tropic.X.D.plus q14 true q4 q136 q298 q183
                                                           (Tropic.X.D.negate _ _ _ _ _ q282 q163) q302 q304 :); have q307 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q14 q3 q4 rfl) (Tropic.X.D.doneNeg _ _ _ _ _ q305 q28 q306) :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q278) q33 q307 :) :); have q311 := (fun (q17 : Tropic.Good q14 false false q16) => Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q309) q280 (@Tropic.Step.prod_left q14 q16 q16 _ rfl q17) :); have q312 := (Tropic.Step.of_zero q14 q5 true (Classical.byContradiction q159) :);
                                                           have q313 := (Tropic.X.D.good _ _ q16 _ _ q40 (Tropic.X.NF.atom q14 q5) q312 :); have q327 := (fun (q12 : ¬Tropic.Cmp q14 q15 q16 q8) =>
                                                           have q315 := (Tropic.X.D.small q14 true q16 true q8 q61 (Tropic.X.NF.atom q14 q8) q12 :); have q319 := (Tropic.X.D.plus _ _ _ _ _ _
                                                           (Tropic.X.D.negate _ _ _ _ _ q315 q71) q316 q318 :); have q320 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q313 q46) q319 q314 :);
                                                           have q322 := (Tropic.X.D.doneNeg q14 true q16 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q14) q50 q25) (@Cash.Proof.node (NSA.Obj.El q2)
                                                           (Tropic.X.NF.setup q14) q40 q74) q320 q56 q321 :); have q324 := (Tropic.Step.prod_sign _ _ _ _ q323 _ false q322 (Tropic.Op.maxX q14 q7 q38) :);
                                                           (Tropic.Step.prod_nz _ _ _ _ rfl q311 q264 (Tropic.Step.sign_zero _ _ q325 q324) :) :);
                                                           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q327) q311 (Classical.byContradiction q269) :)
                                                         exact Classical.byContradiction q329)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Ray.energy (Ray.bend X f)
   let q3 := Ray.tr (Ray.bend X' (Curve.sun (Curve.flip f)))
   let q4 := Ray.tr (Ray.bend X (Curve.sun f)) + q3
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := q2 - q4
   let q9 := Ray.tr (Ray.bend X (Curve.flip (Curve.sun (Curve.flip f))))
   let q10 := q3 + q9
   let q11 := q10 - 0
   let q12 := Tropic.Step.one q7
   let q13 := Tropic.Step.zero q7
   let q14 := Tropic.Op.sub q7 q2 (Ray.tr (Ray.bend X (Curve.sun f)) - q9)
   let q15 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q11) (Tropic.fork q7 1 (fun h => q12) fun h => q8)) (Tropic.fork q7 3 (fun h => Ray.tr (Ray.bend X (Curve.sun f)))
                                      (Tropic.fork q7 4 (fun h => q3) fun h => q4))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q2) (Tropic.fork q7 7 (fun h => q9) fun h => q10)) (Tropic.fork q7 9 (fun h => q13) (Tropic.fork q7 10
     (fun h => Ray.tr (Ray.bend X (Curve.sun f)) - q9) fun h => q14))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 2 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 5 q4 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 6 q2 23 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 4 q3 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 7 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q10 23 rfl rfl) (@Eq.refl (Scale.R G) q10)
   have q18 := Tropic.Lin.rzNeg q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q7 _ 4 q3 23 rfl rfl) q4 _ (@Tropic.spot_intro q7 _ 5 q4 23 rfl rfl) rfl) _
     (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q15 0 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 9 q13 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 8 q10 23 rfl rfl) (Tropic.Op.subRow q7 q10 q13)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q15 _ _ (@Tropic.spot_intro q7 q15 10 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q15 7 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 3 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ q9)) _
     (@Tropic.Lin.rzNeg q7 q15 _ (@Tropic.Lin.radd q7 q15 q14 _ (@Tropic.spot_intro q7 q15 11 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q15 10 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q7 q15 6 q2 23 rfl rfl) (@Tropic.Op.subRow q7 q2 _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := Tropic.Lin.ofGood _ _ false q8 true _ _ (Tropic.spot_intro q7 q15 9 q13 23 rfl rfl) (@Eq.refl (Scale.R G) q13)
   have q24 := Tropic.Lin.ofZero _ _ false q8 _ q22
   have q25 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q23
   have q27 := @Iff.mp _ (Tropic.Good q7 false false q14) (@Tropic.Op.eqSub q7 q2 _) k
   have q28 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q7 q15 11 q14 23 rfl rfl) q27
   have q32 := @Iff.mp _ (¬Tropic.Cmp q7 p q12 q11) (@Iff.refl _) e
   have q39 := Tropic.checked q7 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))) 23 rfl rfl
   have q41 := fun (q1 : ¬AlmostEq p q2 q4) => have q31 := (fun (q30 : ¬Tropic.Cmp q7 p q12 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
     (Tropic.Step.cmp_z _ _ _ _ q32) :); have q35 := (fun (q5 : ¬Tropic.Cmp q7 (Tropic.Step.two q7) q8 q11) => have q26 := (Tropic.Lin.ofSmall q7 q15 false q8 true q11 (Tropic.Pack.spot (Nat.pow 23 0))
     (Tropic.spot_intro q7 q15 0 q11 23 rfl rfl) q5 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q26 (Tropic.Pack.spot (Nat.pow 23 11)) q28 :); (Tropic.Lin.finish q7 q15 false q8 false
     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q7 _ 2 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
     (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot (Nat.pow 23 11))))
     (Tropic.Lin.plus _ _ _ _ _ q25 _ q29) 0 (@Tropic.checked q7 q15 _ 23 rfl rfl) q33 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q33 :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q15 1 q12 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 2 q8 23 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q7 p) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q15 2 q8 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 0 q11 23 rfl rfl) (Classical.byContradiction q35) q33 (Tropic.Mag.twoMark q7 p) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q15 0 q11 23 rfl rfl) _ _ (Tropic.spot_intro q7 q15 1 q12 23 rfl rfl) q32 q36 _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
   exact Classical.byContradiction q41)

namespace Cable

variable {L : ℝˢ} {F : Bay E p} {P : Cable E p D q L}
variable {X X' Y Y' Z Z' : E.Ray} {U U' V V' W W' : D.Ray}

theorem one (P : Cable E p D q L) : 1 ≤ₐ[p.val] L := by
  have e := P.len P.top
  rw [Cut.dim_top,Cut.dim_top] at e; (set_option backward.isDefEq.respectTransparency false in
                                      have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                      let qq4 := 1 - L
                                      let qq5 := max qq4 0
                                      let qq6 := Tropic.Step.one qq3
                                      let qq7 := Tropic.Op.sub qq3 qq5 qq4
                                      let qq8 := Tropic.Step.zero qq3
                                      let qq9 := Tropic.Op.sub qq3 qq5 qq8
                                      let qq10 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ L (@Scale.R.val G 1)
                                      let qq11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 1) qq10
                                      let qq12 := max qq11 0
                                      let qq13 : (Tropic.Basis qq3) := { base := nat_lit 25, env := Tropic.fork qq3 (nat_lit 5) (Tropic.fork qq3 (nat_lit 2) (Tropic.fork qq3 (nat_lit 0) (fun (h : ℕ) => qq4) (Tropic.fork qq3 (nat_lit 1) (fun
                                                                           (h : ℕ) => L) fun (h : ℕ) => qq6)) (Tropic.fork qq3 (nat_lit 3) (fun (h : ℕ) => qq7) (Tropic.fork qq3 (nat_lit 4) (fun (h : ℕ) => qq5) fun (h : ℕ) => qq9)))
                                                                           (Tropic.fork qq3 (nat_lit 8) (Tropic.fork qq3 (nat_lit 6) (fun (h : ℕ) => qq8) (Tropic.fork qq3 (nat_lit 7) (fun (h : ℕ) => qq10) fun (h : ℕ) => qq11))
                                        (Tropic.fork qq3 (nat_lit 9) (fun (h : ℕ) => Tropic.Op.sub qq3 qq12 qq11) (Tropic.fork qq3 (nat_lit 10) (fun (h : ℕ) => qq12) fun (h : ℕ) => Tropic.Op.sub qq3 qq12 qq8))) }
                                      have qq14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq13 3 qq7 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 0 qq4 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl)
                                        (Tropic.Op.subRow qq3 qq5 qq4)
                                      have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq13 5 qq9 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 6 qq8 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl)
                                        (Tropic.Op.subRow qq3 qq5 qq8)
                                      have qq16 := Tropic.Lin.rzPlus _ _ _ qq14 _ (Tropic.Lin.rzNeg _ _ _ qq15)
                                      have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq13 0 qq4 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 1 L 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 2 qq6 25 rfl rfl)
                                        (Tropic.Op.subRow qq3 qq6 L)
                                      have qq18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq17) _ qq16
                                      have qq19 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul qq3 L qq6 qq10 rfl) (Tropic.Op.oneRow qq3)
                                      have qq20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro qq3 qq13 7 qq10 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 1 L 25 rfl rfl) _ _ qq19
                                      have qq21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq13 8 qq11 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 7 qq10 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 2 qq6 25 rfl rfl)
                                        (Tropic.Op.subRow qq3 qq6 qq10)
                                      have qq22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq20) _ qq21
                                      have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq13 _ (@Tropic.Lin.radd qq3 qq13 _ _ (@Tropic.spot_intro qq3 qq13 9 _ 25 rfl rfl) qq11 _
                                        (Tropic.spot_intro qq3 qq13 8 qq11 25 rfl rfl) qq12 _ (@Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) (@Tropic.Op.subRow qq3 qq12 qq11))) _ (@Tropic.Lin.radd qq3 qq13 _ _
                                        (@Tropic.spot_intro qq3 qq13 11 _ 25 rfl rfl) qq8 _ (Tropic.spot_intro qq3 qq13 6 qq8 25 rfl rfl) qq12 _ (@Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) (@Tropic.Op.subRow qq3 qq12 qq8))
                                      have qq24 := Tropic.Lin.rzPlus _ _ _ qq18 _ (Tropic.Lin.rzPlus _ _ _ qq22 _ qq23)
                                      have qq26 := Tropic.Lin.ofGood _ _ false qq5 false _ _ (Tropic.spot_intro qq3 qq13 6 qq8 25 rfl rfl) rfl
                                      have qq32 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.R.val p) qq6 qq12) (@Iff.refl _) e
                                      let qq40 := Tropic.Step.two qq3
                                      have qq41 := Tropic.Lin.rzPlus _ _ _ qq20 _ (@Tropic.Lin.rzPlus qq3 qq13 _ (@Tropic.Lin.rzNeg qq3 qq13 _ qq21) _ (@Tropic.Lin.radd qq3 qq13 _ _ (@Tropic.spot_intro qq3 qq13 9 _ 25 rfl rfl) qq11 _
                                        (Tropic.spot_intro qq3 qq13 8 qq11 25 rfl rfl) qq12 _ (@Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) (@Tropic.Op.subRow qq3 qq12 qq11)))
                                      have qq42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq3 qq13 _ qq17 _ (@Tropic.Lin.rzNeg qq3 qq13 _ qq14)) _ qq41
                                      have qq50 := Tropic.Lin.rzPlus _ _ _ qq21 _ (@Tropic.Lin.rzNeg qq3 qq13 _ (@Tropic.Lin.radd qq3 qq13 _ _ (@Tropic.spot_intro qq3 qq13 9 _ 25 rfl rfl) qq11 _
                                        (Tropic.spot_intro qq3 qq13 8 qq11 25 rfl rfl) qq12 _ (Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) (@Tropic.Op.subRow qq3 qq12 qq11)))
                                      have qq51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq20) _ qq50
                                      have qq52 := Tropic.Lin.ofZero _ _ true qq9 _ (Tropic.Lin.rzPlus _ _ _ qq18 _ qq51)
                                      have qq53 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) qq8)
                                      have qq54 := Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq3 qq13 6 qq8 25 rfl rfl) qq53
                                      have qq55 := Tropic.Lin.plus _ _ _ _ _ qq52 (Tropic.Pack.spot (Nat.pow 25 6)) qq54
                                      have qq57 := Tropic.Lin.ofGood _ _ true qq9 false _ _ (@Tropic.spot_intro qq3 qq13 9 _ 25 rfl rfl) (Tropic.Op.maxX qq3 qq11 qq8)
                                      have qq85 := fun (qq1 : ¬AlmostLE (Scale.R.val p) 1 L) => have qq31 := (fun (qq30 : ¬Tropic.Cmp qq3 (Scale.R.val p) qq6 qq5) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq30) :);
                                        have qq33 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq31) (Tropic.Step.cmp_z _ _ _ _ qq32) :); have qq35 := (fun (qq25 : ¬Tropic.Good qq3 false false qq7) =>
                                        have qq27 := (Tropic.Lin.ofGood _ _ false qq5 false _ _ (Tropic.spot_intro qq3 qq13 5 qq9 25 rfl rfl) (Tropic.Op.maxComp qq3 qq4 qq8 qq25) :); have qq28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                        (Nat.pow 25 6)) qq26 (Tropic.Pack.spot (Nat.pow 25 5)) qq27 :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq13 _ qq5 _ (Tropic.Lin.rzNeg _ _ _ qq15)) _ qq28 :);
                                        (Tropic.Lin.finish qq3 qq13 false qq5 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
                                        (Nat.pow 25 5)))) qq29 0 (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq33 :) :); have qq36 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq35) :);
                                        have qq37 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (Tropic.spot_intro qq3 qq13 3 qq7 25 rfl rfl) qq36 :); have qq38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq9 _ qq24) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 25 3))) qq37 :); have qq45 := (fun (qq43 : Tropic.Cmp qq3 qq40 qq5 qq7) => Tropic.Step.cmp_link _ _ _ _ qq43 qq33 (Classical.byContradiction qq35) :);
                                        have qq46 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq3 qq13 3 qq7 25 rfl rfl) qq45 :); have qq47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq5 _ qq42)
                                        (Tropic.Pack.spot (Nat.pow 25 3)) qq46 :); have qq66 := (fun (qq60 : Tropic.Good qq3 true true qq9) => have qq61 := (Tropic.Step.sign_zero _ qq9 (Tropic.Op.maxY qq3 qq4 qq8) qq60 :);
                                        have qq62 := (Tropic.Lin.ofGood _ _ false qq5 false _ _ (Tropic.spot_intro qq3 qq13 5 qq9 25 rfl rfl) qq61 :); have qq63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 6)) qq26
                                        (Tropic.Pack.spot (Nat.pow 25 5)) qq62 :); have qq64 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq3 qq13 _ qq5 _ (Tropic.Lin.rzNeg _ _ _ qq15)) _ qq63 :);
                                        (Tropic.Lin.finish qq3 qq13 false qq5 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot
                                        (Nat.pow 25 5)))) qq64 0 (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq33 :) :); have qq68 := (fun (qq49 : ¬Tropic.Promo qq3 true qq9 qq12) => have qq56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                        (Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) qq49 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) qq56 (Tropic.Pack.spot (Nat.pow 25 9)) qq57 :);
                                        have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) qq37 _ qq58 :); (Tropic.Lin.finish qq3 qq13 true qq9 true (Tropic.Pack.spot (Nat.pow 25 5))
                                        (Tropic.spot_intro qq3 qq13 5 qq9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                        (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                        (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 1)
                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 25 10)))))))) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 25 10))) (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Lin.plus _ _ _ _ _ qq55 _ qq59) 0 (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq66 :) :); have qq69 := (Tropic.Step.promo_cmp _ _ _ _
                                        (Classical.byContradiction qq68) :); have qq72 := (fun (qq70 : Tropic.Good qq3 false false qq9) => Tropic.Lin.finish qq3 qq13 false qq5 false (Tropic.Pack.spot (Nat.pow 25 4))
                                        (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 5)))) (@Tropic.Lin.plus qq3 qq13 _ qq5 _
                                        (@Tropic.Lin.ofZero qq3 qq13 _ qq5 _ (Tropic.Lin.rzNeg _ _ _ qq15)) _ (@Tropic.Lin.plus qq3 qq13 _ qq5 _ qq26 _ (@Tropic.Lin.ofGood qq3 qq13 _ qq5 _ qq9 _
                                        (Tropic.spot_intro qq3 qq13 5 qq9 25 rfl rfl) qq70))) 0 (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq33 :); have qq74 := (fun (qq48 : Tropic.Cmp qq3 qq40 qq5 qq12) =>
                                        have qq73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) _ _ (Tropic.spot_intro qq3 qq13 2 qq6 25 rfl rfl) qq32 (Tropic.Step.cmp_link _ qq40 _ _ qq69 qq72) _
                                        (@Tropic.Mag.plus qq3 qq13 _ _ (@Tropic.Mag.weak qq3 qq13 _ _ qq6 _ (Tropic.spot_intro qq3 qq13 2 qq6 25 rfl rfl) qq5 _ (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl) (Classical.byContradiction qq31)
                                        (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.rootMark qq3 _)) _ (@Tropic.Mag.weak qq3 qq13 _ qq40 qq5 _ (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl) qq12 _
                                        (Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) qq48 qq33 (@Tropic.Mag.twoMark qq3 _))) (@Tropic.checked qq3 qq13 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq73 :) :);
                                        have qq75 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq3 qq13 10 qq12 25 rfl rfl) qq74 :); have qq79 := (fun (qq39 : ¬Tropic.Cmp qq3 qq40 qq5 (Tropic.Op.sub qq3 qq12 qq11)) =>
                                        have qq76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro qq3 qq13 9 _ 25 rfl rfl) qq39 :); have qq77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) qq75
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) qq76 :); (Tropic.Lin.finish qq3 qq13 false qq5 false (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro qq3 qq13 4 qq5 25 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 25 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 1)))
                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.spot (Nat.pow 25 3)))
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Lin.plus _ _ _ _ _ qq47 _ qq77) 0
                                        (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq33 :) :); have qq80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq79) qq33 :); have qq81 := (Tropic.Step.of_zero _
                                        (Tropic.Op.sub qq3 qq12 qq8) true (Tropic.Op.maxComp qq3 qq11 qq8 qq80) :); have qq82 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (@Tropic.spot_intro qq3 qq13 11 _ 25 rfl rfl) qq81 :);
                                        have qq83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) qq57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) qq82 :);
                                        (Tropic.Lin.finish qq3 qq13 true qq9 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
                                           (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Lin.plus _ _ _ _ _ qq38 _ qq83) 0 (@Tropic.checked qq3 qq13 _ 25 rfl rfl) qq66 :)
                                      exact Classical.byContradiction qq85)

variable {f : Curve G} {g : Curve H}

set_option maxHeartbeats 4000000 in
/-- Cost comparison for nonnegative tame rescoring,
by length bound integrated over bits. -/
theorem Wire.cost (x : P.Wire X U) (eq : f.run = g.run) (t : f.Tame p) (pos : ∀ a, 0 ≤ f a) :
    (U.bend g).tr.val ≤ₐ[p.val] L * (X.bend f).tr.val := by
  obtain ⟨r,n,m,a,b⟩ := x.box
  have align := P.aligned
  have bud := P.budget
  have u := P.match_tame eq t
  let R : Reel p := ⟨r,n,m⟩
  let S : Reel q := ⟨r,n,by (set_option backward.isDefEq.respectTransparency false in
                             have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let qq3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                             let qq4 := Tropic.Step.one qq3
                             let qq7 := Tropic.Step.cost qq3 (Scale.R.val p)
                             have qq8 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 1 qq4 7 rfl rfl
                             have qq9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq8)
                             let qq11 := Tropic.Step.two qq3
                             have qq14 := fun (qq12 : Tropic.Good qq3 false false qq7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq12)
                             have qq16 := Tropic.Mag.ofUnit qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) (Scale.R.val q)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq9
                             have qq21 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 0 qq7 7 rfl rfl
                             have qq22 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 2
                               (Scale.R.val p) 7 rfl rfl
                             have qq26 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) 3
                               (hintCast r) 7 rfl rfl
                             have qq28 := Tropic.checked qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2 (fun h => Scale.R.val p) fun h => hintCast r) }) (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 3))))) 7 rfl rfl
                             have qq30 := fun (qq1 : ¬Grow (Scale.R.val q) (hintCast r) 1) => have qq5 := (Tropic.Step.cmp_z qq3 (Scale.R.val q) (hintCast r) qq4 qq1 :); have qq6 := (Tropic.Step.cmp_link qq3 (Scale.R.val p)
                               (hintCast r) qq4 m qq5 :); have qq20 := (fun (qq10 : Tropic.Cmp qq3 qq11 qq7 qq4) => have qq15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ _ qq8 qq10 qq14
                               (Tropic.Mag.twoMark qq3 (Scale.R.val q)) :); have qq17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq15)
                               (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq18 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) _ _ qq8 m qq5 qq17 :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _
                               (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) qq1 qq6 _ qq18 (@Tropic.checked qq3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :); have qq23 := (Tropic.Mag.weak _ _ _ qq11 _ _ qq21 _ _ qq22
                               (Tropic.Step.cost_ub _ _ qq20) qq14 (Tropic.Mag.twoMark qq3 (Scale.R.val q)) :); have qq24 := (Tropic.Mag.plus _ _ _ _ qq23 _ (@Tropic.Mag.weak qq3 _ _ _ _ _ qq22 qq4 _ qq8 (@And.left _ _ align)
                               (@Tropic.Step.cmp_link qq3 qq11 qq7 _ (Tropic.Step.cost_ub _ _ qq20) qq14) (@Tropic.Mag.rootMark qq3 _)) :); have qq25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 _ 7 rfl rfl) _
                               (Tropic.Mag.plus _ _ _ _ qq16 _ qq24) (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq8 m qq5 qq25 :);
                               have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ qq26 qq1 qq6 _ qq27 qq28 :); (Tropic.Mag.finish _ _ qq29 :)
                             exact Classical.byContradiction qq30)⟩
  have e : R.start f = S.start g := by unfold Reel.start; rw [eq]

  have ep : 0 ≤ R.start f := pos _
  suffices ((U.bend g).tr - H.res' (S.start g) (S.start_mod g u)).val ≤ₐ[p.val]
      L * ((X.bend f).tr - G.res' (R.start f) (R.start_mod f t)).val by
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := Scale.R.val (Ray.tr (Ray.bend U g))
     let qq3 := Scale.R.val (Ray.tr (Ray.bend X f))
     let qq4 := L * qq3
     have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
     let qq8 := 1 - L
     let qq9 := max qq8 0
     let qq11 := Tropic.Step.two qq7
     let qq12 := qq2 - qq4
     let qq13 := max qq12 0
     let qq14 := Reel.start R f
     let qq15 := Tropic.Op.mul qq7 qq14 qq9
     let qq17 := Tropic.Step.zero qq7
     let qq18 := Tropic.Op.sub qq7 qq13 qq17
     let qq20 := Tropic.Step.one qq7
     have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq25 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq25 rfl
     have qq27 := Tropic.X.NF.scale qq7 qq20 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨2, 0, 0⟩) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup qq7))) 0 2 1 0 rfl (Tropic.Op.castRow qq7 2) (Tropic.X.NF.one qq7) qq26
     have qq30 := fun (qq22 : ¬Tropic.Cmp qq7 qq11 2 qq20) => have qq24 := (Tropic.X.D.small _ false _ false qq20 _ (Tropic.X.NF.one qq7) qq22 :); have qq28 := (Tropic.X.D.donePos _ _ _ _
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq24 qq26) qq27 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq28) :)
     have qq33 := fun (qq31 : Tropic.Good qq7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq31)
     have qq34 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq30) qq33
     let qq35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     let qq36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq35
     have qq37 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq36
     have qq38 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) _ (Tropic.Op.subRow qq7 qq13 qq17) (Tropic.X.NF.atom qq7 qq13) (@Eq.refl (Hy ℝ) qq17) qq37
     let qq43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq44 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq43
     have qq45 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq44
     have qq46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq45 rfl
     let qq47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
     let qq48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq43
     let qq49 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq43
     let qq50 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq49
     have qq51 := Tropic.X.NF.mul qq7 L qq3 qq4 qq47 qq48 qq50 (@Eq.refl (Hy ℝ) qq4) (Tropic.X.NF.atom qq7 L) (Tropic.X.NF.atom qq7 qq3) qq46
     have qq52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq53 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     let qq54 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq53
     have qq55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq54
     have qq56 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq52 qq55
     have qq57 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq2 qq4) (Tropic.X.NF.atom qq7 qq2) qq51 qq56
     have qq58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq36
     let qq61 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq49
     have qq62 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 qq36 qq61 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq36 qq59 qq60
     have qq63 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq62 qq58 qq37
     have qq64 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq13 qq12) (Tropic.X.NF.atom qq7 qq13) qq57 qq63
     have qq69 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq71 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq35
     have qq72 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 qq36 qq61 qq71 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup qq7)) qq59 qq70 qq69
     have qq73 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq72 qq58 qq69
     let qq76 := Reel.start S g
     have qq77 := Reel.start_mod S _ u
     have qq78 := Reel.start_mod R _ t
     let qq79 := L * Scale.R.val (Ray.tr (Ray.bend X f) - Scale.res' G qq14 qq78)
     let qq80 := Scale.R.val (Ray.tr (Ray.bend U g) - Scale.res' H qq76 qq77) - qq79
     let qq81 := max qq80 0
     let qq82 := Tropic.Step.cost qq7 (Scale.R.val p)
     let qq83 := Scale.R.val (Scale.res H qq76)
     let qq84 := qq76 - qq83
     let qq85 := Tropic.Step.cost qq7 (Scale.R.val q)
     let qq86 := Scale.R.val (Scale.res G qq14)
     let qq87 := qq14 - qq86
     let qq88 := Tropic.Op.mul qq7 L qq87
     let qq89 : (Tropic.Basis qq7) := { base := 13, env := Tropic.fork qq7 6 (Tropic.fork qq7 2 (Tropic.fork qq7 0 (fun h => qq9) (Tropic.fork qq7 1 (fun h => qq20) fun h => qq13)) (Tropic.fork qq7 4 (Tropic.fork qq7 3 (fun h => qq14)
                                          fun h => qq15) (Tropic.fork qq7 5 (fun h => qq81) fun h => qq82))) (Tropic.fork qq7 10 (Tropic.fork qq7 8 (Tropic.fork qq7 7 (fun h => qq84) fun h => qq76) (Tropic.fork qq7 9 (fun h => qq85)
       fun h => Scale.R.val p)) (Tropic.fork qq7 12 (Tropic.fork qq7 11 (fun h => Scale.R.val q) fun h => qq87) (Tropic.fork qq7 13 (fun h => L) fun h => qq88))) }
     have qq90 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.R.val p) qq20 qq81) (@Iff.refl _) this
     have qq93 := Tropic.checked qq7 qq89 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     let qq96 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq81 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     let qq97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq96
     have qq99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq96 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq100 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq96
     let qq102 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq71
     have qq103 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq102 qq100
     let qq104 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq100 qq102
     have qq105 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq104 qq54
     have qq106 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq103 qq105
     let qq107 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq86 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq108 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq107
     have qq109 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq108
     have qq110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq109 rfl
     let qq111 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq107
     let qq112 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq111
     have qq113 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq112 qq50
     have qq114 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq110 qq46 qq113
     have qq115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq48
     have qq117 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq115 qq116
     let qq118 := qq3 - Scale.R.val (Scale.res' G qq14 qq78)
     let qq119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq107
     let qq120 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq119 qq48
     have qq121 := Tropic.X.NF.sub qq7 qq3 qq86 qq118 qq48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq107) qq120 (Tropic.Op.subRow qq7 qq3 qq86) (Tropic.X.NF.atom qq7 qq3) (Tropic.X.NF.atom qq7 qq86) qq117
     let qq122 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq112 qq50
     have qq123 := Tropic.X.NF.mul qq7 L qq118 qq79 qq47 qq120 qq122 (@Eq.refl (Hy ℝ) qq79) (Tropic.X.NF.atom qq7 L) qq121 qq114
     have qq124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq125 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq83 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     let qq126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq125
     have qq127 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq126
     have qq128 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq52 qq127
     have qq129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq126 qq54
     have qq130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq128 qq129
     let qq131 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq126 qq54
     have qq132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq131
     have qq133 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq124 qq130 qq132
     let qq134 := qq2 - Scale.R.val (Scale.res' H qq76 qq77)
     have qq135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq136 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq135 qq55
     let qq137 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq125
     have qq138 := Tropic.X.NF.sub qq7 qq2 qq83 qq134 qq54 qq137 qq131 (Tropic.Op.subRow qq7 qq2 qq83) (Tropic.X.NF.atom qq7 qq2) (Tropic.X.NF.atom qq7 qq83) qq136
     have qq139 := Tropic.X.NF.sub _ qq134 qq79 qq80 _ _ _ (Tropic.Op.subRow qq7 qq134 qq79) qq138 qq123 qq133
     have qq140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq141 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq97
     have qq142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq143 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq59 qq142 qq69
     let qq144 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 qq137
     let qq145 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq126
     have qq146 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq97 qq144 qq145 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq97 qq143 qq141
     have qq147 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq146 qq58 qq141
     have qq148 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq97
     let qq149 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq97 qq144
     let qq150 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq53
     let qq151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq149 qq150
     let qq152 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq111
     have qq153 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq112 qq151 qq152 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq145 qq54) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq97 qq97 qq140 qq147 qq148
     have qq154 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq81 qq80) (Tropic.X.NF.atom qq7 qq81) qq139 qq153
     have qq155 := Tropic.X.D.good _ true qq13 false _ _ qq154 (Tropic.Op.maxX qq7 qq80 qq17)
     let qq156 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq76 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq157 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq158 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     let qq159 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq158
     have qq160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq159
     have qq161 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq157 qq160
     have qq162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq14 qq76) (Tropic.X.NF.atom qq7 qq14) (Tropic.X.NF.atom qq7 qq76) qq161
     have qq163 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq14 qq76) e)
     have qq164 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq112 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq156)
     let qq165 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq156) qq112
     have qq166 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq165 qq159
     have qq167 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq164 qq166
     let qq168 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq165 qq159
     have qq169 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq168 qq151
     have qq170 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq167 qq169
     have qq171 := Tropic.X.D.plus _ _ _ _ _ _ qq155 (Tropic.X.D.good _ _ qq13 _ _ _ qq162 qq163) qq170
     have qq172 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq96 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq173 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq71
     have qq174 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq61 qq71 qq50 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq71 qq52 qq173
     have qq175 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq71 qq137
     let qq176 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq71 qq137
     have qq177 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 qq137 qq102 qq71 qq176 qq174 qq175
     have qq178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq176
     have qq179 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq172 qq177 qq178
     have qq180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq176
     have qq182 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq104 qq54 qq149 qq150 qq176 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq176 qq179 qq180 qq181
     have qq183 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq168 qq176
     let qq184 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq168 qq176
     have qq185 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq168 qq151 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq104 qq54) qq176 qq184 qq182 qq183
     have qq191 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl)
     have qq192 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ qq191)
     have qq193 := Tropic.spot_intro qq7 qq89 10 (Scale.R.val p) 13 rfl rfl
     have qq197 := fun (qq195 : Tropic.Good qq7 false false qq82) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq195)
     have qq206 := Tropic.spot_intro qq7 qq89 11 (Scale.R.val q) 13 rfl rfl
     have qq210 := fun (qq208 : Tropic.Good qq7 false false qq85) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq208)
     have qq231 := Tropic.X.D.good _ false qq76 true _ _ qq162 (@Iff.mp _ _ (@Tropic.Op.eqSub qq7 qq14 qq76) e)
     have qq232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq233 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq157 qq232 qq69
     let qq234 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq156
     have qq235 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq234
     have qq236 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq232 qq235
     have qq239 := fun (qq188 : ¬Tropic.Cmp qq7 (Scale.v H) qq76 qq20) => have qq229 := (fun (qq189 : Tropic.Cmp qq7 qq11 qq76 qq14) => have qq190 := (Tropic.Step.cmp_link _ _ _ _ qq189 (Tropic.Step.cmp_z _ _ _ _ qq188) :);
       have qq201 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 8 qq76 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) qq189 (Tropic.Step.cmp_z _ _ _ _ qq188) (Tropic.Mag.twoMark qq7 (Scale.v H)) :);
       have qq203 := (fun (qq194 : Tropic.Cmp qq7 qq11 qq82 qq20) => have qq198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq194 qq197
       (Tropic.Mag.twoMark qq7 (Scale.v H)) :); have qq199 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq192 _ qq198) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :);
       have qq200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t) qq190 qq199 :); have qq202 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 8 qq76 13 rfl rfl) qq188 qq34 _ (Tropic.Mag.plus _ _ _ _ qq200 _ qq201) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq202 :) :);
       have qq204 := (Tropic.Mag.weak qq7 qq89 (Scale.v H) qq11 qq82 (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 13 10)) qq193
       (Tropic.Step.cost_ub _ _ qq203) qq197 (Tropic.Mag.twoMark qq7 (Scale.v H)) :); have qq205 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq203) qq197 :); have qq218 := (fun (qq207 : Tropic.Cmp qq7 qq11 qq85 qq20) =>
       have qq211 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq207 qq210 (Tropic.Mag.twoMark qq7 (Scale.v H)) :);
       have qq212 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq192 _ qq211) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq213 := (Tropic.Mag.weak _ _ _ _ _ _ qq193 _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.left align) qq205 qq212 :); have qq214 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq204 _ qq213) :); have qq215 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ qq214 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t) qq190 qq215 :); have qq217 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 8 qq76 13 rfl rfl) qq188 qq34 _ (Tropic.Mag.plus _ _ _ _ qq216 _ qq201) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq217 :) :); have qq219 := (Tropic.Mag.weak qq7 qq89
       (Scale.v H) qq11 qq85 (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 13 11)) qq206 (Tropic.Step.cost_ub _ _ qq218) qq210 (Tropic.Mag.twoMark qq7
       (Scale.v H)) :); have qq220 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq218) qq210 :); have qq221 := (Tropic.Mag.weak qq7 qq89 (Scale.v H) (Scale.v H) (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 13 11)) qq206 qq20
       (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val H q) rfl) qq220 (Tropic.Mag.rootMark qq7 (Scale.v H)) :); have qq222 := (Tropic.Mag.plus _ _ _ _ qq192 _
       (Tropic.Mag.plus _ _ _ _ qq219 _ qq221) :); have qq223 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _ qq222 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :);
       have qq224 := (Tropic.Mag.weak _ _ _ _ _ _ qq193 _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.left align) qq205 qq223 :); have qq225 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq204 _ qq224) :);
       have qq226 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ qq225 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq227 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t) qq190 qq226 :); have qq228 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 8 qq76 13 rfl rfl) qq188 qq34 _ (Tropic.Mag.plus _ _ _ _ qq227 _ qq201) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq228 :) :);
       have qq230 := (Tropic.X.D.small qq7 false qq76 false qq14 qq159 (Tropic.X.NF.atom qq7 qq14) qq229 :); have qq237 := (Tropic.X.D.plus _ _ _ _ _ _ qq230 (Tropic.X.D.negate _ _ _ _ _ qq231 qq233) qq236 :);
       have qq238 := (Tropic.X.D.donePos _ _ _ _ qq237 (Tropic.X.NF.atom qq7 qq76) :); (Tropic.Step.cmp_z _ _ _ _ qq188 qq238 :)
     have qq240 := Tropic.Op.impApp _ _ (@Scale.res_approx H qq76) (Classical.byContradiction qq239)
     have qq241 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v H) qq20 qq84) (@Iff.refl _) qq240
     have qq268 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq135 qq235
     let qq269 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq234 qq126
     have qq270 := Tropic.X.NF.sub qq7 qq76 qq83 qq84 qq234 qq137 qq269 (Tropic.Op.subRow qq7 qq76 qq83) (Tropic.X.NF.atom qq7 qq76) (Tropic.X.NF.atom qq7 qq83) qq268
     have qq272 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq158
     have qq273 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq272
     have qq274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq273 rfl
     let qq275 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq158
     let qq276 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq275
     have qq277 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq112 qq276
     have qq278 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq110 qq274 qq277
     have qq279 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq115 qq160
     have qq280 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq14 qq86) (Tropic.X.NF.atom qq7 qq14) (Tropic.X.NF.atom qq7 qq86) qq279
     have qq281 := Tropic.X.NF.mul _ L qq87 qq88 _ _ _ (@Eq.refl (Hy ℝ) qq88) (Tropic.X.NF.atom qq7 L) qq280 qq278
     have qq287 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq191)
     have qq300 := fun (qq286 : ¬Tropic.Cmp qq7 (Scale.v G) qq14 qq20) => have qq292 := (fun (qq288 : Tropic.Cmp qq7 qq11 qq82 qq20) => have qq289 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _
       (@Tropic.Mag.plus qq7 qq89 _ _ qq287 _ (@Tropic.Mag.weak qq7 qq89 _ qq11 qq82 _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq288 qq197 (@Tropic.Mag.twoMark qq7 _)))
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t)
       (Tropic.Step.cmp_z _ _ _ _ qq286) qq289 :); have qq291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) qq286 qq34 _ qq290
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq291 :) :); have qq293 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ _ qq193 (Tropic.Step.cost_ub _ _ qq292) qq197
       (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq294 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq292) qq197 :); have qq295 := (Tropic.Mag.weak qq7 qq89 (Scale.v G) (Scale.v G) (Scale.R.val p) (Tropic.Pack.spot
       (Nat.pow 13 10)) qq193 qq20 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G p) rfl) qq294 (Tropic.Mag.rootMark qq7 (Scale.v G)) :);
       have qq296 := (Tropic.Mag.plus _ _ _ _ qq287 _ (Tropic.Mag.plus _ _ _ _ qq293 _ qq295) :); have qq297 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ qq296
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq298 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t)
       (Tropic.Step.cmp_z _ _ _ _ qq286) qq297 :); have qq299 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) qq286 qq34 _ qq298
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq299 :)
     have qq301 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq14) (Classical.byContradiction qq300)
     have qq302 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.v G) qq20 qq87) (@Iff.refl _) qq301
     let qq307 := Tropic.Mag.join qq7 qq11 (Scale.v G)
     have qq308 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq307)
     have qq311 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq7 qq307)
     have qq322 := Tropic.Mag.ofUnit _ _ qq11 _ (Tropic.Mag.negUnit _ _ _ qq191)
     have qq339 := Tropic.Mag.ofUnit _ _ qq307 _ (Tropic.Mag.negUnit _ _ _ qq191)
     have qq347 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq348 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq347 qq140 qq69
     have qq350 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq234 qq152
     let qq351 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq275
     let qq352 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq234 qq152
     have qq353 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq351 qq352
     have qq354 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq350 qq353
     let qq355 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq351 qq352
     have qq356 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq355 qq126
     have qq357 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq354 qq356
     have qq358 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq359 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
     have qq360 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq358 qq359
     have qq361 := Tropic.X.NF.sub _ qq20 _ qq8 _ _ _ (Tropic.Op.subRow qq7 qq20 L) (Tropic.X.NF.one qq7) (Tropic.X.NF.atom qq7 L) qq360
     have qq362 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq363 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq364 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
     have qq365 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq364)
     have qq366 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq363 qq365
     have qq367 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq362 qq366 qq365
     have qq368 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq9 qq8) (Tropic.X.NF.atom qq7 qq9) qq361 qq367
     have qq369 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq7) qq158
     have qq370 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq369 rfl
     have qq371 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq369
     have qq372 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq371 rfl
     have qq373 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq364
     have qq374 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) qq14 _ _ _ 1 qq373
     have qq375 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq374 rfl
     let qq376 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq14 1 qq364
     let qq377 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq376
     have qq378 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq377
     have qq379 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq372 qq375 qq378
     let qq380 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq158
     let qq381 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq377
     have qq382 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq380 qq381
     have qq383 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq370 qq379 qq382
     let qq384 := Tropic.Op.sub qq7 qq9 qq8
     let qq385 := Tropic.Op.mul qq7 qq14 qq384
     have qq386 := Tropic.X.NF.mul _ qq14 _ qq385 _ _ _ rfl (Tropic.X.NF.atom qq7 qq14) qq368 qq383
     have qq387 := Tropic.Step.prod_sign qq7 qq14 qq384 qq385 rfl false false ep (Tropic.Op.maxX qq7 qq8 qq17)
     have qq388 := Tropic.X.D.good qq7 true qq13 false qq385 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq381 qq380) qq386 qq387
     have qq390 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq376 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq391 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq376
     have qq393 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq276
     have qq394 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq377 qq391 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq276 qq390 qq393
     have qq395 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq380
     have qq396 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq381 qq380 qq391 qq276 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq380) qq394 qq395
     have qq397 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq398 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq352
     have qq399 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq351 qq352 qq276 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq352 qq397 qq398
     have qq400 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq352 qq380
     let qq401 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq352 qq380
     have qq402 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq276 qq380 qq355 qq352 qq401 qq399 qq400
     have qq403 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq401 qq126
     have qq404 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq402 qq403
     have qq406 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq157 qq140 qq69
     have qq407 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq406 qq232 qq69
     have qq408 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq71
     have qq409 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq71 qq137 qq126 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq71 qq142 qq408
     have qq410 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq168 qq176 qq401 qq126 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq71 qq71 qq407 qq409 qq173
     have qq412 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq429 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.R.val p) qq20 qq9) (@Iff.refl _) (@one G κ C E H κ' C' D p q L P)
     have qq430 := Tropic.checked qq7 qq89 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have qq432 := fun (qq1 : ¬AlmostLE (Scale.R.val p) qq2 qq4) => have qq21 := (fun (qq19 : ¬Tropic.Cmp qq7 (Scale.R.val p) qq20 qq13) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq19) :); have qq41 := (fun
       (qq16 : ¬Tropic.Cmp qq7 qq11 qq13 qq18) => have qq39 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq38 qq16) (Tropic.X.NF.atom qq7 qq13) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq21) qq34 qq39 :) :); have qq42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq21) qq34 :); have qq67 := (fun (qq65 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq13 qq12)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq41) qq42 (Tropic.Op.maxComp qq7 qq12 qq17 qq65) :); have qq68 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq67) :); have qq74 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.good _ _ qq13 _ _ _ qq64 qq68) qq73 :); have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) (Classical.byContradiction qq21) qq34
       (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :); have qq95 := (fun (qq75 : Tropic.Cmp qq7 qq11 qq13 qq81) => have qq92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 5 qq81 13 rfl rfl) qq75 qq42 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 5 qq81 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq90 (Tropic.Step.cmp_link _ _ _ _ qq75 qq42) _ (Tropic.Mag.plus _ _ _ _ qq91 _ qq92) qq93 :); (Tropic.Mag.finish _ _ qq94 :) :);
       have qq98 := (Tropic.X.D.small qq7 true qq13 true qq81 qq97 (@Tropic.X.NF.atom qq7 _) qq95 :); have qq101 := (Tropic.X.D.negate qq7 true qq13 qq97 qq100 qq98 qq99 :); have qq186 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ qq74 qq101 qq106) qq171 qq185 :); have qq267 := (fun (qq187 : Tropic.Promo qq7 false qq13 qq84) => have qq242 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq187) qq42 :);
       have qq245 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 7 qq84 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq187) qq42 (Tropic.Mag.twoMark qq7 (Scale.v H)) :);
       have qq247 := (fun (qq243 : Tropic.Cmp qq7 qq11 qq82 qq20) => have qq244 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl)
       (Classical.byContradiction qq21) qq34 (@Tropic.Mag.forceMark qq7 qq89 _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (@Tropic.Mag.plus qq7 qq89 _ _ qq192 _ (@Tropic.Mag.weak qq7 qq89 _ qq11 qq82 _
       (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq243 qq197 (Tropic.Mag.twoMark qq7 (Scale.v H)))) (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :);
       have qq246 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 7 qq84 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq241 qq242 _ (Tropic.Mag.plus _ _ _ _ qq244 _ qq245)
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq246 :) :); have qq248 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ _ qq193 (Tropic.Step.cost_ub _ _ qq247) qq197
       (Tropic.Mag.twoMark qq7 (Scale.v H)) :); have qq249 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq247) qq197 :); have qq256 := (fun (qq250 : Tropic.Cmp qq7 qq11 qq85 qq20) =>
       have qq251 := (Tropic.Mag.weak _ _ _ _ _ _ qq193 _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.left align) qq249 (@Tropic.Mag.forceMark qq7 qq89 _ _ _ (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _
       (@Tropic.Mag.plus qq7 qq89 _ _ qq192 _ (@Tropic.Mag.weak qq7 qq89 _ qq11 qq85 _ (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq250 qq210 (Tropic.Mag.twoMark qq7 (Scale.v H))))
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :); have qq252 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq248 _ qq251) :); have qq253 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ qq252 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq254 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) (Classical.byContradiction qq21) qq34 qq253 :); have qq255 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 7 qq84 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq241 qq242 _ (Tropic.Mag.plus _ _ _ _ qq254 _ qq245) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq255 :) :); have qq257 := (Tropic.Mag.weak _ _ _ qq11 _ _
       (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _ _ qq206 (Tropic.Step.cost_ub _ _ qq256) qq210 (Tropic.Mag.twoMark qq7 (Scale.v H)) :); have qq258 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq256) qq210 :);
       have qq259 := (Tropic.Mag.weak qq7 qq89 (Scale.v H) (Scale.v H) (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 13 11)) qq206 qq20 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Tropic.X.G.upper _ _ _
       (XRTrop.val H q) rfl) qq258 (Tropic.Mag.rootMark qq7 (Scale.v H)) :); have qq260 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq257 _ qq259) :); have qq261 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 9 qq85 13 rfl rfl) _ qq260 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq262 := (Tropic.Mag.weak _ _ _ _ _ _ qq193 _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.left align) qq249 qq261 :);
       have qq263 := (Tropic.Mag.plus _ _ _ _ qq192 _ (Tropic.Mag.plus _ _ _ _ qq248 _ qq262) :); have qq264 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ qq263
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq265 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) (Classical.byContradiction qq21) qq34 qq264 :);
       have qq266 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 7 qq84 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq241 qq242 _ (Tropic.Mag.plus _ _ _ _ qq265 _ qq245)
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq266 :) :); have qq271 := (Tropic.X.D.lack qq7 qq13 false qq84 qq269 qq270 qq267 :); have qq318 := (fun (qq284 : Tropic.Cmp qq7 qq11 qq13 qq87) =>
       have qq304 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) qq284 qq42 (Tropic.Mag.twoMark qq7 (Scale.v G)) :); have qq306 := (fun
       (qq285 : Tropic.Cmp qq7 qq11 qq82 qq20) => have qq303 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) (Classical.byContradiction qq21) qq34
       (@Tropic.Mag.forceMark qq7 qq89 _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (@Tropic.Mag.plus qq7 qq89 _ _ qq287 _ (@Tropic.Mag.weak qq7 qq89 _ qq11 qq82 _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq20 _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq285 qq197 (Tropic.Mag.twoMark qq7 (Scale.v G)))) (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :); have qq305 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq302 (Tropic.Step.cmp_link _ _ _ _ qq284 qq42) _ (Tropic.Mag.plus _ _ _ _ qq303 _ qq304) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ qq305 :) :); have qq309 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ _ qq193 (Tropic.Step.cost_ub _ _ qq306) qq197 qq308 :); have qq310 := (Tropic.Step.cmp_link _ qq11 _ _
       (Tropic.Step.cost_ub _ _ qq306) qq197 :); have qq312 := (Tropic.Mag.weak qq7 qq89 qq307 (Scale.v G) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 13 10)) qq193 qq20 (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G p) rfl) qq310 qq311 :); have qq313 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq306 qq34 _ (Tropic.Mag.plus _ _ _ _ qq309 _ qq312) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq314 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) (Classical.byContradiction qq21) qq34 (@Tropic.Mag.forceMark qq7 qq89 qq307 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _
       (@Tropic.Mag.plus qq7 qq89 qq307 _ (@Tropic.Mag.ofUnit qq7 qq89 qq307 _ (Tropic.Mag.negUnit _ _ _ qq191)) _ (Tropic.Mag.plus _ _ _ _ qq309 _ qq312)) (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :);
       have qq315 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) qq284 qq42 qq308 :); have qq316 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq302 (Tropic.Step.cmp_link _ _ _ _ qq284 qq42) _ (Tropic.Mag.plus _ _ _ _ qq314 _ qq315) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq313 qq316) :) :); have qq346 := (fun (qq282 : Tropic.Promo qq7 true qq13 qq88) => have qq321 := (fun (qq319 : Tropic.Good qq7 false false qq87) => Tropic.Step.cmp_link _ qq11 _ _
       (Tropic.Step.promo_cmp _ _ _ _ qq282) qq42 (Tropic.Step.prod_right qq7 L qq87 qq88 rfl qq319) :); have qq325 := (fun (qq323 : Tropic.Good qq7 false false L) => Tropic.Step.cmp_link _ qq11 _ _
       (Tropic.Step.promo_cmp _ _ _ _ qq282) qq42 (Tropic.Step.prod_left qq7 L qq87 qq88 rfl qq323) :); have qq328 := (Tropic.Mag.weak _ _ _ qq11 _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 14 qq88 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq282) qq42 (Tropic.Mag.rootMark qq7 qq11) :); have qq329 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq282) qq42 :);
       have qq330 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq7 qq89 13 L 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 14 qq88 13 rfl rfl) (@Eq.refl (Hy ℝ) qq88) qq329 :);
       have qq331 := (Tropic.Mag.ofUnit qq7 qq89 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14)))) qq330 :);
       have qq334 := (fun (qq283 : Tropic.Cmp qq7 qq11 qq82 qq20) => have qq326 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (@Tropic.Mag.plus qq7 qq89 qq11 _ qq322 _
       (@Tropic.Mag.weak qq7 qq89 qq11 qq11 qq82 _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq20 _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq283 qq197 (@Tropic.Mag.rootMark qq7 qq11)))
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq327 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 13 L 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.right bud) qq325 qq326 :);
       have qq332 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq322 _ qq327) _ (Tropic.Mag.plus _ _ _ _ qq331 _ qq328) :); have qq333 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) qq318 qq321 _ qq332 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq333 :) :); have qq335 := (Tropic.Mag.weak _ _ _ qq11 _ _
       (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ _ qq193 (Tropic.Step.cost_ub _ _ qq334) qq197 qq308 :); have qq336 := (Tropic.Step.cmp_link _ qq11 _ _ (Tropic.Step.cost_ub _ _ qq334) qq197 :);
       have qq337 := (Tropic.Mag.weak qq7 qq89 qq307 (Scale.v G) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 13 10)) qq193 qq20 (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Tropic.X.G.upper _ _ _
       (XRTrop.val G p) rfl) qq336 qq311 :); have qq338 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) qq334 qq34 _
       (Tropic.Mag.plus _ _ _ _ qq335 _ qq337) (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); have qq340 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl)
       (Classical.byContradiction qq21) qq34 (@Tropic.Mag.forceMark qq7 qq89 qq307 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (@Tropic.Mag.plus qq7 qq89 qq307 _ qq339 _ (Tropic.Mag.plus _ _ _ _ qq335 _ qq337))
       (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :); have qq341 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 13 L 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (And.right bud) qq325
       (@Tropic.Mag.forceMark qq7 qq89 qq307 _ _ (Tropic.spot_intro qq7 qq89 6 qq82 13 rfl rfl) _ (@Tropic.Mag.plus qq7 qq89 qq307 _ qq339 _ (Tropic.Mag.plus _ _ _ _ qq335 _ qq337)) (@Tropic.checked qq7 qq89 _ 13 rfl rfl)) :);
       have qq342 := (Tropic.Mag.plus _ _ _ _ qq341 _ (@Tropic.Mag.plus qq7 qq89 qq307 _ (@Tropic.Mag.ofUnit qq7 qq89 qq307 _ qq330) _ (@Tropic.Mag.weak qq7 qq89 qq307 qq11 qq13 _ (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) qq88 _
       (Tropic.spot_intro qq7 qq89 14 qq88 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq282) qq42 qq308)) :); have qq343 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq339 _ qq340) _ qq342 :);
       have qq344 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 12 qq87 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq302 qq321 _ qq343 (@Tropic.checked qq7 qq89 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ qq338 qq344) :) :); have qq349 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq281 qq346) qq348 :); have qq418 := (fun (qq10 : ¬Tropic.Cmp qq7 qq11 qq13 qq15) =>
       have qq389 := (Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.mul qq7 qq14 qq9 qq15 qq159 _ qq377 rfl (Tropic.X.NF.atom qq7 qq14) (Tropic.X.NF.atom qq7 qq9) qq375) qq10 :);
       have qq392 := (Tropic.X.D.negate qq7 true qq13 qq377 qq391 qq389 qq390 :); have qq405 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq271 qq349 qq357) (Tropic.X.D.plus _ _ _ _ _ _ qq388 qq392 qq396) qq404 :);
       have qq411 := (Tropic.X.D.plus qq7 true qq13 qq184 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq401 qq126) qq71 qq186 qq405 qq410 :); have qq413 := (Tropic.X.D.doneNeg qq7 true qq13 qq71 qq36 qq411
       (Tropic.X.NF.atom qq7 qq13) qq412 :); have qq414 := (Tropic.X.D.good _ _ qq18 _ _ qq36 (Tropic.X.NF.atom qq7 qq13) qq413 :); have qq415 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq414 qq70) qq38 qq412 :);
       have qq416 := (Tropic.Step.sign_zero _ qq18 (Tropic.Op.maxY qq7 qq12 qq17) qq415 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq41) qq42 qq416 :) :); have qq420 := (fun (qq5 : Tropic.Good qq7 false false qq9) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq418) qq42 (Tropic.Step.prod_right qq7 qq14 qq9 qq15 rfl qq5) :); have qq424 := (fun (qq421 : Tropic.Good qq7 false false qq14) =>
       have qq422 := (Tropic.Step.prod_left qq7 qq14 qq9 qq15 rfl qq421 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq418) qq42 qq422 :) :); have qq425 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) (Reel.start_tame R _ t) qq424 (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :); have qq426 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro qq7 qq89 2 qq13 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq89 4 qq15 13 rfl rfl) (Classical.byContradiction qq418) qq42 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq427 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit qq7 qq89 _ _ (@Tropic.Mag.ofMul qq7 qq89 qq14 _ (Tropic.spot_intro qq7 qq89 3 qq14 13 rfl rfl) qq9 _ (@Tropic.spot_intro qq7 qq89 0 qq9 13 rfl rfl) qq15 _ (@Tropic.spot_intro qq7 qq89 4 qq15 13 rfl rfl) rfl
       (@Tropic.Step.cmp_link qq7 qq11 qq13 qq15 (Classical.byContradiction qq418) qq42))) _ qq426 :); have qq428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq89 _ _ (@Tropic.Mag.ofUnit qq7 qq89 _ _
       (Tropic.Mag.negUnit _ _ _ qq191)) _ qq91) _ (Tropic.Mag.plus _ _ _ _ qq425 _ qq427) :); have qq431 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq89 0 qq9 13 rfl rfl) _ _
       (Tropic.spot_intro qq7 qq89 1 qq20 13 rfl rfl) qq429 qq420 _ qq428 qq430 :); (Tropic.Mag.finish _ _ qq431 :)
     exact Classical.byContradiction qq432)
  rw [R.trace f a t,S.trace g b u]
  have : G.Small S.Edge := inferInstanceAs (G.Small R.Edge)
  refine reval_cross _ (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_res' J) (Plot.app (Reel.legal_rise R f J) a)) (plot_proof fun i => Reel.rise_mod R f t (x i))))
                             (Plot.app (Cut.legal_dim J) (Plot.app (Plot.app (Ray.legal_cut J) (legal_auto X J)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ)
    (legal_auto Transfer.Prog.empty J) (Plot.app (Reel.legal_mark R J) a)))))) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (Plot.app (Plot.app (Scale.legal_res' J) (Plot.app (Reel.legal_rise S g J) a))
                                                                                     (plot_proof fun i => Reel.rise_mod S g u (x i)))) (Plot.app (Cut.legal_dim J) (Plot.app (Plot.app (Ray.legal_cut J) (legal_auto U J))
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (Reel.legal_mark S J) a)))))) ?_ (by 
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have qq2 := fun (qq1 : ¬Scale.Mod G (Scale.R.val p)) => qq1 (@Scale.R.mod G p)
                                                     exact Classical.byContradiction qq2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                let qq3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
                                                                                                let qq4 := Tropic.Step.one qq3
                                                                                                let qq7 := Tropic.Step.cost qq3 (Scale.R.val q)
                                                                                                have qq8 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) 1 qq4 7 rfl rfl
                                                                                                have qq9 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq8)
                                                                                                let qq11 := Tropic.Step.two qq3
                                                                                                have qq14 := fun (qq12 : Tropic.Good qq3 false false qq7) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq12)
                                                                                                have qq16 := Tropic.Mag.ofUnit qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) (Scale.v H) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq9
                                                                                                have qq21 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) 0 qq7 7 rfl rfl
                                                                                                have qq22 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) 2 (Scale.R.val q) 7 rfl rfl
                                                                                                have qq26 := Tropic.spot_intro qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) 3 (Scale.R.val p) 7 rfl rfl
                                                                                                have qq28 := Tropic.checked qq3 ({ base := 7, env := Tropic.fork qq3 1 (Tropic.fork qq3 0 (fun h => qq7) fun h => qq4) (Tropic.fork qq3 2
                                                                                                  (fun h => Scale.R.val q) fun h => Scale.R.val p) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap
                                                                                                  (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 7 3))))) 7 rfl rfl
                                                                                                have qq30 := fun (qq1 : ¬Scale.Mod H (Scale.R.val p)) => have qq5 := (Tropic.Step.cmp_z qq3 (Scale.v H) (Scale.R.val p) qq4 qq1 :);
                                                                                                  have qq6 := (Tropic.Step.cmp_link qq3 (Scale.R.val q) (Scale.R.val p) qq4 (And.left align) qq5 :); have qq20 := (fun
                                                                                                  (qq10 : Tropic.Cmp qq3 qq11 qq7 qq4) => have qq15 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _ _ qq8 qq10 qq14
                                                                                                  (Tropic.Mag.twoMark qq3 (Scale.v H)) :); have qq17 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 qq7 7 rfl rfl) _
                                                                                                  (Tropic.Mag.plus _ _ _ _ qq16 _ qq15) (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq18 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                  (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) _ _ qq8 (And.left align) qq5 qq17 :); have qq19 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _
                                                                                                  (@Tropic.spot_intro qq3 _ 3 _ 7 rfl rfl) qq1 qq6 _ qq18 (@Tropic.checked qq3 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq19 :) :);
                                                                                                  have qq23 := (Tropic.Mag.weak _ _ _ qq11 _ _ qq21 _ _ qq22 (Tropic.Step.cost_ub _ _ qq20) qq14 (Tropic.Mag.twoMark qq3 (Scale.v H)) :);
                                                                                                  have qq24 := (Tropic.Mag.plus _ _ _ _ qq23 _ (@Tropic.Mag.weak qq3 _ _ _ _ _ qq22 qq4 _ qq8 (@Scale.R.mod H q)
                                                                                                  (@Tropic.Step.cmp_link qq3 qq11 qq7 _ (Tropic.Step.cost_ub _ _ qq20) qq14) (@Tropic.Mag.rootMark qq3 _)) :);
                                                                                                  have qq25 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq3 _ 0 _ 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq16 _ qq24)
                                                                                                  (@Tropic.checked qq3 _ _ 7 rfl rfl) :); have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ qq26 _ _ qq8 (And.left align) qq5 qq25 :);
                                                                                                  have qq29 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq8 _ _ qq26 qq1 qq6 _ qq27 qq28 :); (Tropic.Mag.finish _ _ qq29 :)
                                                                                                exact Classical.byContradiction qq30)) bud.2 ?_
  · rw [HMeasure.mass_count,HFinset.card_univ]
    change (hcard R.Edge:ℝˢ) ≼ₐ[p.val] 1
    rw [hcard_hFin]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Hy ℝ) := hnatCast (Reel.count R)
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Tropic.Step.two qq5
     have qq7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq8 := Tropic.Step.one qq5
     have qq10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq10 rfl
     let qq12 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq13 := Tropic.X.NF.scale qq5 qq8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) qq12 0 2 1 0 rfl (Tropic.Op.castRow qq5 2) (Tropic.X.NF.one qq5) qq11
     have qq16 := fun (qq3 : ¬Tropic.Cmp qq5 qq6 2 qq8) => have qq9 := (Tropic.X.D.small _ false _ false qq8 _ (Tropic.X.NF.one qq5) qq3 :); have qq14 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq9 qq11) qq13 :);
       (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq14) :)
     have qq19 := fun (qq17 : Tropic.Good qq5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq5 2) (Tropic.Step.of_zero _ _ true qq17)
     have qq20 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq16) qq19
     let qq22 : (Hy ℝ) := hintCast R.r
     let qq23 : (Hy ℝ) := hintCast (hnatCast (Reel.count R))
     let qq24 : (Hy ℝ) := hintCast (2 * R.r)
     let qq25 := hintCast 2 * qq22
     have qq26 := Tropic.Op.aliasEq qq5 qq24 qq25 (Cash.NSARules.int_mul 2 R.r)
     have qq27 := Tropic.Op.aliasEq qq5 (hintCast 2) 2 (@Cash.NSARules.int_num _ qq7)
     have qq28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq10 rfl
     have qq29 := Tropic.X.NF.scale qq5 2 (hintCast 2) qq12 qq12 0 1 0 0 rfl qq27 qq13 qq28
     let qq30 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq31 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) qq30
     have qq32 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq31 rfl
     let qq33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) qq30
     have qq34 := Tropic.X.NF.mul qq5 (hintCast 2) qq22 qq25 qq12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq30) qq33 rfl qq29 (Tropic.X.NF.atom qq5 qq22) qq32
     have qq35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq31 rfl
     have qq36 := Tropic.X.NF.scale qq5 qq25 qq24 qq33 qq33 0 1 0 0 rfl qq26 qq34 qq35
     have qq37 := Tropic.Op.aliasEq qq5 qq23 qq2 (Cash.NSARules.int_nat (Reel.count R))
     let qq38 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) qq38
     have qq40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
     let qq41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq38
     have qq42 := Tropic.X.NF.scale qq5 qq2 qq23 qq41 qq41 0 1 0 0 rfl qq37 (Tropic.X.NF.atom qq5 qq2) qq40
     have qq43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq30 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq44 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq41
     have qq45 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq5) qq41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 2, 0⟩) qq30) qq33 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5)) qq41 qq43 qq44
     have qq46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq23 qq24) qq42 qq36 qq45
     have qq47 := Tropic.X.Map.eq qq5 (Hy ℤ) Cash.NSARules.instEmbeddingElFixedIntReal (hnatCast (Reel.count R)) (2 * R.r)
     have qq48 := @Iff.mp _ (Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq23 qq24)) qq47 (@Reel.count_val G p R)
     have qq49 := Tropic.X.D.good _ _ qq2 _ _ _ qq46 (Tropic.Step.of_zero _ _ true qq48)
     have qq50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq51 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq52 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq50 qq43 qq51
     have qq53 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq31 rfl
     have qq55 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) qq38)
     have qq56 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq43 qq55
     have qq58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq65 : (Tropic.Basis qq5) := { base := 7, env := Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq2) fun h => qq22) }
     have qq68 := Tropic.checked qq5 qq65 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
     have qq70 := fun (qq1 : ¬Grow (Scale.R.val p) qq2 1) => have qq62 := (fun (qq21 : ¬Tropic.Promo qq5 true qq2 qq22) => have qq54 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack qq5 qq2 _ qq22 _
       (Tropic.X.NF.atom qq5 qq22) qq21) qq53 :); have qq57 := (Tropic.X.D.plus _ _ _ _ _ _ qq54 (Tropic.X.D.negate _ _ _ _ _ qq49 qq52) qq56 :); have qq59 := (Tropic.X.D.doneNeg _ _ _ _ _ qq57 (Tropic.X.NF.atom qq5 qq2) qq58 :);
       have qq60 := (Tropic.Step.sign_zero qq5 qq2 (Cash.NSARules.nat_nonneg (Reel.count R)) qq59 :); (Tropic.Step.cmp_z qq5 (Scale.R.val p) qq2 qq8 qq1 qq60 :) :); have qq63 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction qq62) :); have qq64 := (Tropic.Step.cmp_z qq5 (Scale.R.val p) qq2 qq8 qq1 :); have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq65 2 qq22 7 rfl rfl) _ _
       (Tropic.spot_intro qq5 qq65 0 qq8 7 rfl rfl) (@Reel.tame G p R) (Tropic.Step.cmp_link _ qq6 _ _ qq63 qq64) (Tropic.Mag.rootMark qq5 (Scale.R.val p)) :); have qq67 := (Tropic.Mag.weak _ _ _ qq6 _ _
       (Tropic.spot_intro qq5 qq65 1 qq2 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq65 2 qq22 7 rfl rfl) qq63 qq64 (Tropic.Mag.twoMark qq5 (Scale.R.val p)) :); have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro qq5 qq65 0 qq8 7 rfl rfl) _ _ (Tropic.spot_intro qq5 qq65 1 qq2 7 rfl rfl) qq1 qq20 _ (Tropic.Mag.plus _ _ _ _ qq66 _ qq67) qq68 :); (Tropic.Mag.finish _ _ qq69 :)
     exact Classical.byContradiction qq70)
  intro i
  have e : R.rise f i = S.rise g i := by unfold Reel.rise; rw [eq]; rfl
  rw [show S.mark i = R.mark i by rfl]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Reel.rise S g i
   have qq3 := Reel.rise_mod S _ u i
   let qq4 := Scale.res' H qq2 qq3
   let qq5 := Cut.dim (Ray.cut U (hintCast (Reel.mark R i)))
   let qq6 := Scale.R.val (qq4 * qq5)
   let qq7 := Reel.rise R f i
   have qq8 := Reel.rise_mod R _ t i
   let qq9 := Scale.res' G qq7 qq8
   let qq10 := Cut.dim (Ray.cut X (hintCast (Reel.mark R i)))
   let qq11 := L * Scale.R.val (qq9 * qq10)
   have qq13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq13 }
   let qq15 := Scale.R.val qq5
   let qq16 := Scale.R.val qq10
   let qq17 := L * qq16
   let qq18 := qq15 - qq17
   let qq19 := max qq18 0
   let qq21 := Tropic.Step.two qq14
   let qq22 := qq6 - qq11
   let qq23 := max qq22 0
   let qq24 := Tropic.Op.mul qq14 qq7 qq19
   let qq26 := Tropic.Step.zero qq14
   let qq27 := Tropic.Op.sub qq14 qq23 qq26
   let qq29 := Tropic.Step.one qq14
   have qq32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq34 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq35 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq34 rfl
   have qq36 := Tropic.X.NF.scale qq14 qq29 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨2, 0, 0⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup qq14))) 0 2 1 0 rfl (Tropic.Op.castRow qq14 2) (Tropic.X.NF.one qq14) qq35
   have qq39 := fun (qq31 : ¬Tropic.Cmp qq14 qq21 2 qq29) => have qq33 := (Tropic.X.D.small _ false _ false qq29 _ (Tropic.X.NF.one qq14) qq31 :); have qq37 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq33 qq35) qq36 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq14 2) (Tropic.Step.of_zero _ _ true qq37) :)
   have qq42 := fun (qq40 : Tropic.Good qq14 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq14 2) (Tropic.Step.of_zero _ _ true qq40)
   have qq43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq39) qq42
   let qq44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   let qq45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq44
   have qq46 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq45
   have qq47 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) _ (Tropic.Op.subRow qq14 qq23 qq26) (Tropic.X.NF.atom qq14 qq23) (@Eq.refl (Hy ℝ) qq26) qq46
   let qq52 := Scale.R.val (Scale.res H qq2)
   let qq53 := Scale.R.val qq4 * qq15
   let qq54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq55 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq54
   have qq56 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq52 _ _ _ 1 qq55
   have qq57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 (@Eq.refl Bool true)
   let qq58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq54
   let qq59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq52 1 qq54
   let qq60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq59
   have qq61 := Tropic.X.NF.mul qq14 qq52 qq15 qq53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq52 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14)))) qq58 qq60
     (@Eq.refl (Hy ℝ) qq53) (Tropic.X.NF.atom qq14 qq52) (Tropic.X.NF.atom qq14 qq15) qq57
   let qq62 := Scale.R.val (Scale.res G qq7)
   let qq63 := Scale.R.val qq9 * qq16
   let qq64 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq16 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq65 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq64
   have qq66 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq62 _ _ _ 1 qq65
   have qq67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq66 (@Eq.refl Bool true)
   let qq68 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq62 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   let qq69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq68
   let qq70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq64
   let qq71 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq62 1 qq64
   let qq72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq71
   have qq73 := Tropic.X.NF.mul qq14 qq62 qq16 qq63 qq69 qq70 qq72 (@Eq.refl (Hy ℝ) qq63) (Tropic.X.NF.atom qq14 qq62) (Tropic.X.NF.atom qq14 qq16) qq67
   have qq74 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq71
   have qq75 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) L _ _ _ 1 qq74
   have qq76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq75 rfl
   let qq77 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) L 1 qq71
   let qq78 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq77
   have qq79 := Tropic.X.NF.mul qq14 L qq63 qq11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14)))) qq72 qq78 (@Eq.refl
     (Hy ℝ) qq11) (Tropic.X.NF.atom qq14 L) qq73 qq76
   have qq80 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq81 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq60
   have qq82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq80 qq81
   let qq83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq77
   let qq84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq60 qq83
   have qq85 := Tropic.X.NF.sub qq14 qq53 qq11 qq22 qq60 qq78 qq84 (Tropic.Op.subRow qq14 qq53 qq11) qq61 qq79 qq82
   have qq86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq88 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq89 := @Cash.Proof.both _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ _ qq86 qq87 qq88
   have qq90 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq89 qq46
   have qq91 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq23 qq22) (Tropic.X.NF.atom qq14 qq23) qq85 qq90
   have qq96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq97 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq59
   let qq98 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq44
   have qq99 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq14) qq45 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq97 qq78) qq98 qq84 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq96 qq89 qq88
   let qq101 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq102 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq101
   have qq103 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq15 _ _ _ 1 qq102
   have qq104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq103 rfl
   have qq105 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq14) qq54
   have qq106 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq14) qq52 _ _ _ 1 qq105
   have qq107 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq106 rfl
   let qq108 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq15 1 qq101
   let qq109 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq108
   have qq110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq109 qq97
   have qq111 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ qq104 qq107 qq110
   let qq112 := qq2 - qq52
   let qq113 := Tropic.Op.mul qq14 qq15 qq112
   have qq114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq52 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq115 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq101
   have qq116 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq115
   have qq117 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq114 qq116
   have qq118 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq2 qq52) (Tropic.X.NF.atom qq14 qq2) (Tropic.X.NF.atom qq14 qq52) qq117
   have qq119 := Tropic.X.NF.mul _ qq15 qq112 qq113 _ _ _ (@Eq.refl (Hy ℝ) qq113) (Tropic.X.NF.atom qq14 qq15) qq118 qq111
   let qq123 := Tropic.Step.cost qq14 (Scale.R.val p)
   let qq124 := qq7 - qq62
   let qq125 := Tropic.Step.cost qq14 (Scale.R.val q)
   let qq126 := Tropic.Op.mul qq14 qq17 qq124
   let qq127 : (Tropic.Basis qq14) := { base := 19, env := Tropic.fork qq14 8 (Tropic.fork qq14 3 (Tropic.fork qq14 1 (Tropic.fork qq14 0 (fun h => qq19) fun h => qq29) (Tropic.fork qq14 2 (fun h => qq23) fun h => qq7)) (Tropic.fork qq14 5
                                          (Tropic.fork qq14 4 (fun h => qq24) fun h => qq123) (Tropic.fork qq14 6 (fun h => qq112) (Tropic.fork qq14 7 (fun h => qq15) fun h => qq113)))) (Tropic.fork qq14 13 (Tropic.fork qq14 10
     (Tropic.fork qq14 9 (fun h => qq2) fun h => qq62) (Tropic.fork qq14 11 (fun h => qq124) (Tropic.fork qq14 12 (fun h => Scale.R.val p) fun h => qq125))) (Tropic.fork qq14 15 (Tropic.fork qq14 14 (fun h => Scale.R.val q) fun h => L)
     (Tropic.fork qq14 16 (fun h => qq16) (Tropic.fork qq14 17 (fun h => qq17) fun h => qq126)))) }
   have qq128 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl)
   have qq129 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq128)
   have qq130 := Tropic.spot_intro qq14 qq127 12 (Scale.R.val p) 19 rfl rfl
   have qq134 := fun (qq132 : Tropic.Good qq14 false false qq123) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq132)
   have qq147 := fun (qq122 : ¬Tropic.Cmp qq14 (Scale.v G) qq7 qq29) => have qq139 := (fun (qq131 : Tropic.Cmp qq14 qq21 qq123 qq29) => have qq135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq131 qq134 (Tropic.Mag.twoMark qq14 (Scale.v G)) :); have qq136 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ qq129 _ qq135) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Reel.rise_tame R _ t i) (Tropic.Step.cmp_z _ _ _ _ qq122) qq136 :); have qq138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) qq122 qq43 _ qq137 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq138 :) :); have qq140 := (Tropic.Mag.weak qq14 qq127 (Scale.v G) qq21 qq123
     (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 19 12)) qq130 (Tropic.Step.cost_ub _ _ qq139) qq134 (Tropic.Mag.twoMark qq14 (Scale.v G)) :);
     have qq141 := (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_ub _ _ qq139) qq134 :); have qq142 := (Tropic.Mag.weak qq14 qq127 (Scale.v G) (Scale.v G) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 19 12)) qq130 qq29 (Tropic.Pack.spot
     (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G p) rfl) qq141 (Tropic.Mag.rootMark qq14 (Scale.v G)) :); have qq143 := (Tropic.Mag.plus _ _ _ _ qq129 _
     (Tropic.Mag.plus _ _ _ _ qq140 _ qq142) :); have qq144 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq14 _ 5 _ 19 rfl rfl) _ qq143 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :);
     have qq145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Reel.rise_tame R _ t i) (Tropic.Step.cmp_z _ _ _ _ qq122) qq144 :);
     have qq146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq14 _ 1 qq29 19 rfl rfl) _ _ (@Tropic.spot_intro qq14 _ 3 qq7 19 rfl rfl) qq122 qq43 _ qq145 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ qq146 :)
   have qq148 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq7) (Classical.byContradiction qq147)
   have qq149 := @Iff.mp _ (¬Tropic.Cmp qq14 (Scale.v G) qq29 qq124) (@Iff.refl _) qq148
   have qq154 := Tropic.X.G.upper _ _ _ (XRTrop.val G (Scale.res G qq7)) rfl
   let qq156 := Tropic.Mag.join qq14 (Scale.v H) (Scale.v G)
   have qq157 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq14 qq156)
   have qq165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq166 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq7 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   let qq167 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq166
   have qq168 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq167
   have qq169 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq165 qq168
   have qq170 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq7 qq62) (Tropic.X.NF.atom qq14 qq7) (Tropic.X.NF.atom qq14 qq62) qq169
   let qq171 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq68
   let qq172 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq167 qq171
   have qq174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq175 := @Cash.Proof.both _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ _ qq174 qq165 qq88
   have qq177 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq69
   have qq178 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq174 qq177
   have qq184 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ qq128)
   have qq187 := Tropic.checked qq14 qq127 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 5)))))) 19 rfl rfl
   have qq195 := Tropic.spot_intro qq14 qq127 14 (Scale.R.val q) 19 rfl rfl
   have qq199 := fun (qq197 : Tropic.Good qq14 false false qq125) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq197)
   have qq222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq223 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq167
   have qq224 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq101) qq167 qq115 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq167 qq222 qq223
   have qq225 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq7 qq2) (Tropic.X.NF.atom qq14 qq7) (Tropic.X.NF.atom qq14 qq2) qq224
   let qq226 := Tropic.Op.sub qq14 qq7 qq2
   have qq227 := @Iff.mp _ (Tropic.Good qq14 false false qq226) (Tropic.Op.eqSub qq14 qq7 qq2) e
   have qq228 := @Cash.Proof.both _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ _ qq222 qq174 qq88
   have qq229 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ false qq2 true _ _ qq225 qq227) qq228
   have qq230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq115 qq171
   have qq231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq232 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq171
   have qq233 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq14) qq167 qq171 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq166) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq171 qq231 qq232
   have qq234 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq233 qq230
   have qq236 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq237 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq14) qq115 qq171 qq69 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq115 qq236 qq116
   have qq245 := fun (qq121 : ¬Tropic.Cmp qq14 (Scale.v H) qq2 qq29) => have qq220 := (fun (qq151 : Tropic.Cmp qq14 qq21 qq2 qq62) => have qq155 := (Tropic.Step.cmp_link _ _ _ _ qq151 (Tropic.Step.cmp_z _ _ _ _ qq121) :);
     have qq158 := (@Tropic.Mag.weak.{0} qq14 qq127 qq156 (Scale.v G) qq62 (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq29 (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq154 qq155 qq157 :); have qq159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq151
     (Tropic.Step.cmp_z _ _ _ _ qq121) (Tropic.Mag.twoMark qq14 qq156) :); have qq160 := (Tropic.Mag.plus qq14 qq127 qq156 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) qq158
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) qq159 :); have qq161 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq121 qq43 _ qq160 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq164 := (fun (qq153 : Tropic.Cmp qq14 qq21 qq62 qq124) =>
     have qq162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq149 (Tropic.Step.cmp_link _ _ _ _ qq153 qq155) _
     (@Tropic.Mag.plus qq14 qq127 qq156 _ (@Tropic.Mag.strong qq14 qq127 qq156 _ qq29 _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq2 _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq121 qq43) _
     (@Tropic.Mag.plus qq14 qq127 qq156 _ qq159 _ (@Tropic.Mag.weak qq14 qq127 qq156 qq21 qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq124 _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) qq153 qq155
     (Tropic.Mag.twoMark qq14 qq156)))) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq161 qq162) :) :);
     have qq173 := (Tropic.X.D.small qq14 false qq62 true qq124 qq172 qq170 qq164 :); have qq182 := (fun (qq152 : ¬Tropic.Cmp qq14 qq21 qq62 qq7) => have qq176 := (Tropic.X.D.small qq14 false qq62 false qq7 qq167
     (Tropic.X.NF.atom qq14 qq7) qq152 :); have qq179 := (Tropic.X.D.plus _ _ _ _ _ _ qq176 (Tropic.X.D.negate _ _ _ _ _ qq173 qq175) qq178 :); have qq180 := (Tropic.X.D.donePos _ _ _ _ qq179 (Tropic.X.NF.atom qq14 qq62) :);
     (Tropic.Step.cmp_link _ _ _ _ qq151 (Tropic.Step.cmp_z _ _ _ _ qq121) qq180 :) :); have qq183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq182) qq155 :); have qq192 := (fun (qq185 : Tropic.Cmp qq14 qq21 qq123 qq29) =>
     have qq186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq185 qq134 (Tropic.Mag.twoMark qq14 (Scale.v H)) :);
     have qq188 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq186) qq187 :); have qq189 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Reel.rise_tame R _ t i) qq183 qq188 :); have qq190 := (Tropic.Mag.plus _ _ _ _ qq189 _ (@Tropic.Mag.plus qq14 qq127 _ _
     (@Tropic.Mag.weak qq14 qq127 _ qq21 qq2 _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq151 (Tropic.Step.cmp_z _ _ _ _ qq121) (Tropic.Mag.twoMark qq14 (Scale.v H))) _
     (@Tropic.Mag.weak qq14 qq127 _ qq21 qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq7 _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) (Classical.byContradiction qq182) qq155 (Tropic.Mag.twoMark qq14 (Scale.v H)))) :);
     have qq191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq121 qq43 _ qq190 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ qq191 :) :); have qq193 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ _ qq130 (Tropic.Step.cost_ub _ _ qq192) qq134 (Tropic.Mag.twoMark qq14 (Scale.v H)) :);
     have qq194 := (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_ub _ _ qq192) qq134 :); have qq208 := (fun (qq196 : Tropic.Cmp qq14 qq21 qq125 qq29) => have qq200 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq196 qq199 (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq201 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq200) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq202 := (Tropic.Mag.weak _ _ _ _ _ _ qq130 _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (And.left align) qq194 qq201 :); have qq203 := (Tropic.Mag.plus _ _ _ _ qq184 _ (Tropic.Mag.plus _ _ _ _ qq193 _ qq202) :); have qq204 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ qq203 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Reel.rise_tame R _ t i) qq183 qq204 :); have qq206 := (Tropic.Mag.plus _ _ _ _ qq205 _ (@Tropic.Mag.plus qq14 qq127 _ _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq2 _
     (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq151 (Tropic.Step.cmp_z _ _ _ _ qq121) (Tropic.Mag.twoMark qq14 (Scale.v H))) _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq62 _
     (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq7 _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) (Classical.byContradiction qq182) qq155 (Tropic.Mag.twoMark qq14 (Scale.v H)))) :); have qq207 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq121 qq43 _ qq206 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq207 :) :);
     have qq209 := (Tropic.Mag.weak qq14 qq127 (Scale.v H) qq21 qq125 (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 19 14)) qq195
     (Tropic.Step.cost_ub _ _ qq208) qq199 (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq210 := (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_ub _ _ qq208) qq199 :); have qq211 := (Tropic.Mag.weak qq14 qq127 (Scale.v H) (Scale.v H)
     (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 19 14)) qq195 qq29 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val H q) rfl) qq210 (Tropic.Mag.rootMark qq14
     (Scale.v H)) :); have qq212 := (Tropic.Mag.plus _ _ _ _ qq184 _ (Tropic.Mag.plus _ _ _ _ qq209 _ qq211) :); have qq213 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ qq212
     (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq214 := (Tropic.Mag.weak _ _ _ _ _ _ qq130 _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (And.left align) qq194 qq213 :);
     have qq215 := (Tropic.Mag.plus _ _ _ _ qq184 _ (Tropic.Mag.plus _ _ _ _ qq193 _ qq214) :); have qq216 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ qq215 (@Tropic.checked qq14 qq127 _ 19 rfl
     (@Eq.refl Bool true)) :); have qq217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Reel.rise_tame R _ t i) qq183 qq216 :);
     have qq218 := (Tropic.Mag.plus _ _ _ _ qq217 _ (@Tropic.Mag.plus qq14 qq127 _ _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq2 _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq151
     (Tropic.Step.cmp_z _ _ _ _ qq121) (Tropic.Mag.twoMark qq14 (Scale.v H))) _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq62 _ (Tropic.spot_intro qq14 qq127 10 qq62 19 rfl rfl) qq7 _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl)
     (Classical.byContradiction qq182) qq155 (Tropic.Mag.twoMark qq14 (Scale.v H)))) :); have qq219 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) qq121 qq43 _ qq218 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq219 :) :); have qq221 := (Tropic.X.D.small qq14 false qq2 false qq62 qq69
     (Tropic.X.NF.atom qq14 qq62) qq220 :); have qq240 := (fun (qq150 : ¬Tropic.Cmp qq14 qq21 qq2 qq124) => have qq235 := (Tropic.X.D.plus _ _ _ _ _ _ qq229 (Tropic.X.D.small _ false _ false _ _ qq170 qq150) qq234 :);
     have qq238 := (Tropic.X.D.plus qq14 false qq2 qq69 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq115 qq171) qq115 qq221 qq235 qq237 :); have qq239 := (Tropic.X.D.donePos _ _ _ _ qq238 (Tropic.X.NF.atom qq14 qq2) :);
     (Tropic.Step.cmp_z _ _ _ _ qq121 qq239 :) :); have qq241 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq240) (Tropic.Step.cmp_z _ _ _ _ qq121) :); have qq242 := (Tropic.Mag.strong _ _ (Scale.v H) _ _ _
     (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq149 qq241 :); have qq243 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 9 qq2 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) (Classical.byContradiction qq240) (Tropic.Step.cmp_z _ _ _ _ qq121) (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq244 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq14 _ 1 qq29 19 rfl rfl) _ _ (@Tropic.spot_intro qq14 _ 9 qq2 19 rfl rfl) qq121 qq43 _ (Tropic.Mag.plus _ _ _ _ qq242 _ qq243) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ qq244 :)
   have qq246 := Tropic.Op.impApp _ _ (@Scale.res_approx H qq2) (Classical.byContradiction qq245)
   have qq247 := @Iff.mp _ (¬Tropic.Cmp qq14 (Scale.v H) qq29 qq112) (@Iff.refl _) qq246
   have qq286 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq166
   have qq287 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq16 _ _ _ 1 qq286
   have qq288 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) L _ _ _ 1 qq287
   have qq289 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq288 (@Eq.refl Bool true)
   have qq290 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq14) qq64
   have qq291 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq14) qq62 _ _ _ 1 qq290
   have qq292 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) L _ _ _ 1 qq291
   have qq293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq292 (@Eq.refl Bool true)
   let qq294 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) L 1 (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq16 1 qq166)
   let qq295 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq294
   have qq296 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq295 qq83
   have qq297 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ qq289 qq293 qq296
   have qq298 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) L _ _ _ 1 qq65
   have qq299 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq298 rfl
   let qq300 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) L 1 qq64
   let qq301 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq300
   have qq302 := Tropic.X.NF.mul qq14 L qq16 qq17 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14)))) qq70 qq301 (@Eq.refl
     (Hy ℝ) qq17) (Tropic.X.NF.atom qq14 L) (Tropic.X.NF.atom qq14 qq16) qq299
   have qq303 := Tropic.X.NF.mul _ qq17 _ qq126 _ _ _ (@Eq.refl (Hy ℝ) qq126) qq302 qq170 qq297
   have qq324 := Tropic.Step.prod_sign qq14 L qq16 qq17 rfl false false (And.left bud) (@Iff.mp _ _ (@RTrop.le G _ qq10) (@Cut.dim_nonneg G κ C E _))
   let qq325 := Tropic.Op.mul qq14 L qq17
   have qq326 := Tropic.Step.prod_sign qq14 L qq17 qq325 (@Eq.refl (Hy ℝ) qq325) false false (And.left bud) qq324
   let qq337 := Tropic.Mag.join qq14 qq21 (Scale.v G)
   have qq338 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq14 qq337)
   have qq341 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq14 qq337)
   have qq344 := Tropic.Mag.ofUnit _ _ qq337 _ (Tropic.Mag.negUnit _ _ _ qq128)
   have qq356 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq357 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq294
   have qq358 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq14) qq295 qq83 qq357 qq78 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup qq14)) qq356 qq80 qq88
   have qq360 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq14) qq97 qq357
   let qq361 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq357 qq97
   have qq362 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq361 qq78
   have qq363 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq360 qq362
   have qq364 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq109 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq361 qq78)
   have qq365 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq363 qq364
   have qq367 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq14) qq98 qq109
   have qq368 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq369 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq357
   have qq370 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq14) qq357 qq97 qq60 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq357 qq368 qq369
   have qq371 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq14) qq60 qq83 qq361 qq78 qq357 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq357 qq370 qq80 qq369
   let qq372 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq109 qq98
   have qq373 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq372 qq357
   have qq374 := @Cash.Proof.both _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ _ qq367 qq371 qq373
   let qq375 := Tropic.Op.mul qq14 qq15 qq226
   have qq376 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq103 rfl
   have qq377 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq15 _ _ _ 1 qq286
   have qq378 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq377 rfl
   let qq379 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq108
   let qq380 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq15 1 qq166
   let qq381 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq380
   have qq382 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq381
   have qq383 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ qq376 qq378 qq382
   have qq384 := Tropic.X.NF.mul _ qq15 _ qq375 _ _ _ (@Eq.refl (Hy ℝ) qq375) (Tropic.X.NF.atom qq14 qq15) qq225 qq383
   have qq385 := Tropic.Step.of_zero _ _ false (Tropic.Step.prod_right _ qq15 _ qq375 rfl qq227)
   have qq386 := Tropic.X.D.good qq14 true qq23 false qq375 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq381) qq384 qq385
   have qq387 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq300 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq388 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq58
   let qq389 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq300
   have qq390 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq14) qq389 qq58 qq301 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq58 qq387 qq388
   have qq391 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq15 qq17) (Tropic.X.NF.atom qq14 qq15) qq302 qq390
   have qq392 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq393 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq394 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq14) qq301 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq54) qq389 qq58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup qq14)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq392 qq393 qq88
   let qq395 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq14))
   have qq396 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq395)
   have qq397 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq14) _ _ _ _ _ qq394 qq396
   have qq398 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq14 qq19 qq18) (Tropic.X.NF.atom qq14 qq19) qq391 qq397
   have qq399 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup qq14) qq166
   have qq400 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq14) qq16 _ _ _ 1 qq399
   have qq401 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq14) L _ _ _ 1 qq400
   have qq402 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq401 (@Eq.refl Bool true)
   have qq403 := @Cash.Proof.preR _ (Tropic.X.NF.setup qq14) qq15 _ _ _ 1 qq399
   have qq404 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq403 rfl
   let qq405 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq380
   have qq406 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq295 qq405
   have qq407 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ qq402 qq404 qq406
   have qq408 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq14) qq395
   have qq409 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq14) qq7 _ _ _ 1 qq408
   have qq410 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq409 rfl
   let qq411 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq295 qq405
   let qq412 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq14) qq7 1 qq395
   let qq413 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨1, 0, 0⟩) qq412
   have qq414 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq14) qq411 qq413
   have qq415 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq14) _ _ _ _ _ _ qq407 qq410 qq414
   let qq416 := Tropic.Op.sub qq14 qq19 qq18
   let qq417 := Tropic.Op.mul qq14 qq7 qq416
   have qq418 := Tropic.X.NF.mul _ qq7 _ qq417 _ _ _ rfl (Tropic.X.NF.atom qq14 qq7) qq398 qq415
   have qq419 := Tropic.Step.prod_sign qq14 qq7 qq416 qq417 rfl false false (@Reel.rise_nn G p R f i) (Tropic.Op.maxX qq14 qq18 qq26)
   have qq420 := Tropic.X.D.good qq14 true qq23 false qq417 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq413 qq411) qq418 qq419
   have qq422 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq412 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq424 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq411
   have qq425 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq14) qq413 qq411 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq412) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq411 qq422 qq424
   have qq426 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq380 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq427 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq295
   have qq428 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq14) qq295 qq405 qq381 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq295 qq426 qq427
   have qq429 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq295
   have qq430 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq381 qq411 qq295 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq295) qq428 qq429
   have qq432 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq433 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq14) qq98
   have qq434 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq14) qq109 qq98 qq379 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq98 qq432 qq433
   have qq435 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq436 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq14) qq98
   have qq437 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq14) qq372 qq357 qq379 qq295 qq98 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq14)) qq98 qq434 qq435 qq436
   have qq439 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq14) qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq460 := @Iff.mp _ (¬Tropic.Cmp qq14 (Scale.R.val p) qq29 qq19) (@Iff.refl _) (len _ (cut x (Reel.mark R i)))
   have qq461 := Tropic.checked qq14 qq127 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))))) 19 rfl rfl
   have qq463 := fun (qq1 : ¬AlmostLE (Scale.R.val p) qq6 qq11) => have qq30 := (fun (qq28 : ¬Tropic.Cmp qq14 (Scale.R.val p) qq29 qq23) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq28) :); have qq50 := (fun
     (qq25 : ¬Tropic.Cmp qq14 qq21 qq23 qq27) => have qq48 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq47 qq25) (Tropic.X.NF.atom qq14 qq23) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq30) qq43 qq48 :) :); have qq51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq30) qq43 :); have qq94 := (fun (qq92 : ¬Tropic.Good qq14 false false (Tropic.Op.sub qq14 qq23 qq22)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq50) qq51 (Tropic.Op.maxComp qq14 qq22 qq26 qq92) :); have qq95 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq94) :); have qq100 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ qq23 _ _ _ qq91 qq95) qq99 :); have qq285 := (fun (qq120 : Tropic.Promo qq14 false qq23 qq113) => have qq251 := (fun (qq248 : Tropic.Good qq14 false false qq112) =>
     have qq249 := (Tropic.Step.prod_right qq14 qq15 qq112 qq113 rfl qq248 :); (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq120) qq51 qq249 :) :); have qq257 := (fun (qq254 : Tropic.Good qq14 false false qq15) =>
     have qq255 := (Tropic.Step.prod_left qq14 qq15 qq112 qq113 rfl qq254 :); (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq120) qq51 qq255 :) :); have qq258 := (@Tropic.Mag.weak.{0} qq14 qq127 (Scale.v H)
     (Scale.v H) qq15 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro qq14 qq127 7 qq15 19 rfl rfl) qq29 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _
     (XRTrop.val H qq5) rfl) qq257 (Tropic.Mag.rootMark qq14 (Scale.v H)) :); have qq259 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 8 qq113 19 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq120) qq51 (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq260 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq127 _ _ (@Tropic.Mag.ofMul qq14 qq127 qq15 _
     (Tropic.spot_intro qq14 qq127 7 qq15 19 rfl rfl) qq112 _ (Tropic.spot_intro qq14 qq127 6 qq112 19 rfl rfl) qq113 _ (@Tropic.spot_intro qq14 qq127 8 qq113 19 (@Eq.refl (Hy ℝ) qq113) rfl) (@Eq.refl (Hy ℝ) qq113)
     (@Tropic.Step.cmp_link qq14 qq21 qq23 qq113 (Tropic.Step.promo_cmp _ _ _ _ qq120) qq51))) _ qq259 :); have qq263 := (fun (qq252 : Tropic.Cmp qq14 qq21 qq123 qq29) => have qq253 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) (Classical.byContradiction qq30) qq43 (@Tropic.Mag.forceMark qq14 qq127 _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _
     (@Tropic.Mag.plus qq14 qq127 _ _ qq184 _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq123 _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) qq29 _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq252 qq134 (Tropic.Mag.twoMark qq14
     (Scale.v H)))) qq187) :); have qq261 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq253) _ (Tropic.Mag.plus _ _ _ _ qq258 _ qq260) :); have qq262 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 6 qq112 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq247 qq251 _ qq261 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq262 :) :);
     have qq264 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ _ qq130 (Tropic.Step.cost_ub _ _ qq263) qq134 (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq265 := (Tropic.Step.cmp_link _ qq21 _ _
     (Tropic.Step.cost_ub _ _ qq263) qq134 :); have qq273 := (fun (qq266 : Tropic.Cmp qq14 qq21 qq125 qq29) => have qq267 := (Tropic.Mag.weak _ _ _ _ _ _ qq130 _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (And.left align) qq265
     (@Tropic.Mag.forceMark qq14 qq127 _ _ _ (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ (@Tropic.Mag.plus qq14 qq127 _ _ qq184 _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq125 _ (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) qq29 _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq266 qq199 (Tropic.Mag.twoMark qq14 (Scale.v H)))) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true))) :); have qq268 := (Tropic.Mag.plus _ _ _ _ qq184 _
     (Tropic.Mag.plus _ _ _ _ qq264 _ qq267) :); have qq269 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ qq268 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :);
     have qq270 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) (Classical.byContradiction qq30) qq43 qq269 :); have qq271 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq184 _ qq270) _ (Tropic.Mag.plus _ _ _ _ qq258 _ qq260) :); have qq272 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 6 qq112 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq247 qq251 _ qq271 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq272 :) :); have qq274 := (Tropic.Mag.weak _ _ _ qq21 _ _
     (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ _ qq195 (Tropic.Step.cost_ub _ _ qq273) qq199 (Tropic.Mag.twoMark qq14 (Scale.v H)) :); have qq275 := (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.cost_ub _ _ qq273) qq199 :);
     have qq276 := (Tropic.Mag.weak qq14 qq127 (Scale.v H) (Scale.v H) (Scale.R.val q) (Tropic.Pack.spot (Nat.pow 19 14)) qq195 qq29 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _
     (XRTrop.val H q) rfl) qq275 (Tropic.Mag.rootMark qq14 (Scale.v H)) :); have qq277 := (Tropic.Mag.plus _ _ _ _ qq184 _ (Tropic.Mag.plus _ _ _ _ qq274 _ qq276) :); have qq278 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 13 qq125 19 rfl rfl) _ qq277 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq279 := (Tropic.Mag.weak _ _ _ _ _ _ qq130 _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl)
     (And.left align) qq265 qq278 :); have qq280 := (Tropic.Mag.plus _ _ _ _ qq184 _ (Tropic.Mag.plus _ _ _ _ qq264 _ qq279) :); have qq281 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ qq280
     (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq282 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl)
     (Classical.byContradiction qq30) qq43 qq281 :); have qq283 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq184 _ qq282) _ (Tropic.Mag.plus _ _ _ _ qq258 _ qq260) :); have qq284 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq14 _ 6 qq112 19 rfl rfl) _ _ (@Tropic.spot_intro qq14 _ 1 qq29 19 rfl rfl) qq247 qq251 _ qq283 (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq284 :) :); have qq355 := (fun
     (qq304 : Tropic.Promo qq14 true qq23 qq126) => have qq309 := (fun (qq306 : Tropic.Good qq14 false false qq124) => have qq307 := (Tropic.Step.prod_right qq14 qq17 qq124 qq126 rfl qq306 :); (Tropic.Step.cmp_link _ qq21 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51 qq307 :) :); have qq314 := (fun (qq311 : Tropic.Good qq14 false false qq17) => have qq312 := (Tropic.Step.prod_left qq14 qq17 qq124 qq126 rfl qq311 :); (Tropic.Step.cmp_link _ qq21 _ _
     (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51 qq312 :) :); have qq315 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq14 qq127 15 L 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 16 qq16 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 17 qq17 19 rfl rfl) (@Eq.refl (Hy ℝ) qq17) qq314 :); have qq316 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq315 :); have qq321 := (fun (qq318 : Tropic.Good qq14 false false L) =>
     have qq319 := (Tropic.Step.prod_left qq14 qq17 qq124 qq126 rfl (Tropic.Step.prod_left qq14 L qq16 qq17 rfl qq318) :); (Tropic.Step.cmp_link _ qq21 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51 qq319 :) :); have qq330 := (fun
     (qq323 : Tropic.Good qq14 false false qq16) => have qq327 := (Tropic.Step.prod_sign qq14 L qq16 qq17 rfl false true (And.left bud) (Tropic.Step.of_zero qq14 qq16 true qq323) :); have qq328 := (Tropic.Step.prod_sign qq14 L qq17 qq325
     (@Eq.refl (Hy ℝ) qq325) false true (And.left bud) qq327 :); (Tropic.Step.prod_nz qq14 L qq17 qq325 (@Eq.refl (Hy ℝ) qq325) qq321 qq314 (Tropic.Step.sign_zero qq14 qq325 qq326 qq328) :) :); have qq331 := (Tropic.Mag.weak qq14 qq127
     (Scale.v G) (Scale.v G) qq16 (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro qq14 qq127 16 qq16 19 rfl rfl) qq29 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _
     (XRTrop.val G qq10) rfl) qq330 (Tropic.Mag.rootMark qq14 (Scale.v G)) :); have qq332 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 18 qq126 19 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51 (Tropic.Mag.twoMark qq14 (Scale.v G)) :); have qq333 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq127 _ _ (@Tropic.Mag.ofMul qq14 qq127 qq17 _
     (Tropic.spot_intro qq14 qq127 17 qq17 19 rfl rfl) qq124 _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) qq126 _ (@Tropic.spot_intro qq14 qq127 18 qq126 19 (@Eq.refl (Hy ℝ) qq126) rfl) (@Eq.refl (Hy ℝ) qq126)
     (@Tropic.Step.cmp_link qq14 qq21 qq23 qq126 (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51))) _ qq332 :); have qq336 := (fun (qq305 : Tropic.Cmp qq14 qq21 qq123 qq29) => have qq310 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) (Classical.byContradiction qq30) qq43 (@Tropic.Mag.forceMark qq14 qq127 _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _
     (@Tropic.Mag.plus qq14 qq127 _ _ qq129 _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq123 _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) qq29 _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq305 qq134 (Tropic.Mag.twoMark qq14
     (Scale.v G)))) qq187) :); have qq317 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq129 2) _ (Tropic.Mag.plus _ _ _ _ qq310 _ qq316) :); have qq322 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 15 L 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (And.right bud) qq321 (@Tropic.Mag.forceMark qq14 qq127 _ _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _
     (@Tropic.Mag.plus qq14 qq127 _ _ qq129 _ (@Tropic.Mag.weak qq14 qq127 _ qq21 qq123 _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) qq29 _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq305 qq134 (Tropic.Mag.twoMark qq14
     (Scale.v G)))) qq187) :); have qq334 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq322 _ qq331) _ qq333 :); have qq335 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq149 qq309 _ (Tropic.Mag.plus _ _ _ _ qq317 _ qq334) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ qq335 :) :);
     have qq339 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ _ qq130 (Tropic.Step.cost_ub _ _ qq336) qq134 qq338 :); have qq340 := (Tropic.Step.cmp_link _ qq21 _ _
     (Tropic.Step.cost_ub _ _ qq336) qq134 :); have qq342 := (Tropic.Mag.weak qq14 qq127 qq337 (Scale.v G) (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 19 12)) qq130 qq29 (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G p) rfl) qq340 qq341 :); have qq343 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) qq336 qq43 _ (Tropic.Mag.plus _ _ _ _ qq339 _ qq342) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); have qq345 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) (Classical.byContradiction qq30) qq43 (@Tropic.Mag.forceMark qq14 qq127 qq337 _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _
     (@Tropic.Mag.plus qq14 qq127 qq337 _ qq344 _ (Tropic.Mag.plus _ _ _ _ qq339 _ qq342)) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true))) :); have qq346 := (Tropic.Mag.plus _ _ _ _ qq345 _
     (@Tropic.Mag.ofUnit qq14 qq127 qq337 _ qq315) :); have qq347 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq344 2) _ qq346 :); have qq348 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 15 L 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (And.right bud) qq321 (@Tropic.Mag.forceMark qq14 qq127 qq337 _ _ (Tropic.spot_intro qq14 qq127 5 qq123 19 rfl rfl) _ (@Tropic.Mag.plus qq14 qq127 qq337 _ qq344 _
     (Tropic.Mag.plus _ _ _ _ qq339 _ qq342)) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true))) :); have qq349 := (Tropic.Mag.weak qq14 qq127 qq337 (Scale.v G) qq16 (Tropic.Pack.spot (Nat.pow 19 16))
     (Tropic.spot_intro qq14 qq127 16 qq16 19 rfl rfl) qq29 (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) (Tropic.X.G.upper _ _ _ (XRTrop.val G qq10) rfl) qq330 qq341 :);
     have qq350 := (Tropic.Mag.weak _ _ _ qq21 _ _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 18 qq126 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51 qq338 :);
     have qq351 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq14 qq127 qq337 _ (@Tropic.Mag.ofMul qq14 qq127 qq17 _ (Tropic.spot_intro qq14 qq127 17 qq17 19 rfl rfl) qq124 _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) qq126 _
     (Tropic.spot_intro qq14 qq127 18 qq126 19 rfl rfl) (@Eq.refl (Hy ℝ) qq126) (@Tropic.Step.cmp_link qq14 qq21 qq23 qq126 (Tropic.Step.promo_cmp _ _ _ _ qq304) qq51))) _ qq350 :); have qq352 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ qq348 _ qq349) _ qq351 :); have qq353 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 11 qq124 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq149 qq309 _
     (Tropic.Mag.plus _ _ _ _ qq347 _ qq352) (@Tropic.checked qq14 qq127 _ 19 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq343 qq353) :) :); have qq359 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ qq303 qq355) qq358 :); have qq366 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq119 qq285) qq359 qq365 :); have qq445 := (fun (qq20 : ¬Tropic.Cmp qq14 qq21 qq23 qq24) =>
     have qq421 := (Tropic.X.D.small _ true _ true _ _ (@Tropic.X.NF.mul qq14 qq7 qq19 qq24 qq167 _ qq413 rfl (Tropic.X.NF.atom qq14 qq7) (Tropic.X.NF.atom qq14 qq19) qq410) qq20 :); have qq423 := (Tropic.X.D.negate qq14 true qq23 qq413
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq14) (⟨0, 1, 0⟩) qq412) qq421 qq422 :); have qq431 := (Tropic.X.D.plus _ _ _ _ _ _ qq386 (Tropic.X.D.plus _ _ _ _ _ _ qq420 qq423 qq425) qq430 :);
     have qq438 := (Tropic.X.D.plus qq14 true qq23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq372 qq357) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq14) qq379 qq295) qq98
     (Tropic.X.D.plus _ _ _ _ _ _ qq100 qq366 qq374) qq431 qq437 :); have qq440 := (Tropic.X.D.doneNeg qq14 true qq23 qq98 qq45 qq438 (Tropic.X.NF.atom qq14 qq23) qq439 :); have qq441 := (Tropic.X.D.good _ _ qq27 _ _ qq45
     (Tropic.X.NF.atom qq14 qq23) qq440 :); have qq442 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq441 qq96) qq47 qq439 :); have qq443 := (Tropic.Step.sign_zero _ qq27 (Tropic.Op.maxY qq14 qq22 qq26) qq442 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq50) qq51 qq443 :) :); have qq448 := (fun (qq12 : Tropic.Good qq14 false false qq19) => have qq446 := (Tropic.Step.prod_right qq14 qq7 qq19 qq24 rfl qq12 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq445) qq51 qq446 :) :); have qq452 := (fun (qq449 : Tropic.Good qq14 false false qq7) => have qq450 := (Tropic.Step.prod_left qq14 qq7 qq19 qq24 rfl qq449 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq445) qq51 qq450 :) :); have qq453 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl)
     (Reel.rise_tame R _ t i) qq452 (Tropic.Mag.rootMark qq14 (Scale.R.val p)) :); have qq454 := (Tropic.Mag.weak qq14 qq127 (Scale.R.val p) qq21 qq23 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) qq24
     (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro qq14 qq127 4 qq24 19 rfl rfl) (Classical.byContradiction qq445) qq51 (Tropic.Mag.twoMark qq14 (Scale.R.val p)) :); have qq455 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq445) qq51 :); have qq456 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq14 qq127 3 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 0 qq19 19 rfl rfl) _ _
     (Tropic.spot_intro qq14 qq127 4 qq24 19 rfl rfl) rfl qq455 :); have qq457 := (Tropic.Mag.ofUnit _ _ (Scale.R.val p) _ qq456 :); have qq458 := (Tropic.Mag.plus _ _ _ _ qq453 _ (Tropic.Mag.plus _ _ _ _ qq457 _ qq454) :);
     have qq459 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq14 qq127 _ _ (@Tropic.Mag.ofUnit qq14 qq127 _ _ (Tropic.Mag.negUnit _ _ _ qq128)) _ (@Tropic.Mag.weak qq14 qq127 _ _ qq29 _
     (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq23 _ (Tropic.spot_intro qq14 qq127 2 qq23 19 rfl rfl) (Classical.byContradiction qq30) qq43 (@Tropic.Mag.rootMark qq14 _))) _ qq458 :); have qq462 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq14 qq127 0 qq19 19 rfl rfl) _ _ (Tropic.spot_intro qq14 qq127 1 qq29 19 rfl rfl) qq460 qq448 _ qq459 qq461 :); (Tropic.Mag.finish _ _ qq462 :)
   exact Classical.byContradiction qq463)

/-- Energy is controlled too (recover lower tails by
wave opposition); here even after a common tame bend at both ends. -/
theorem Twin.energy (x : P.Twin F X X' U U') (eq : f.run = g.run) (t : f.Tame p) :
    (U.bend g).energy.val ≤ₐ[p.val] L * (X.bend f).energy.val := by
  have u := P.match_tame eq t
  have e : f.sun.run = g.sun.run := by dsimp [Curve.sun]; rw [eq]
  have e' : f.flip.sun.run = g.flip.sun.run := by dsimp [Curve.sun,Curve.flip]; rw [eq]
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Scale.R.val (Ray.energy (Ray.bend U g))
   let qq3 := Scale.R.val (Ray.energy (Ray.bend X f))
   let qq4 := L * qq3
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Tropic.Step.one qq7
   let qq9 := qq3 - Scale.R.val (Ray.tr (Ray.bend X (Curve.sun f)) + Ray.tr (Ray.bend X' (Curve.sun (Curve.flip f))))
   have qq11 := fun (qq5 : Tropic.Cmp qq7 (Scale.R.val p) qq8 qq9) => Iff.mp (@Iff.refl _) (Bay.Wave.energy (wave x) _ t) (@Iff.mpr _ _ (@RTrop.grow G p _ _) qq5)
   let qq14 := qq2 - qq4
   let qq15 := max qq14 0
   let qq16 := Tropic.Op.mul qq7 L qq9
   let qq18 := Tropic.Step.two qq7
   let qq19 := Tropic.Step.zero qq7
   let qq20 := Tropic.Op.sub qq7 qq15 qq19
   have qq24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have qq26 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq26 rfl
   have qq28 := Tropic.X.NF.scale qq7 qq8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup qq7))) 0 2 1 0 rfl (Tropic.Op.castRow qq7 2) (Tropic.X.NF.one qq7) qq27
   have qq31 := fun (qq23 : ¬Tropic.Cmp qq7 qq18 2 qq8) => have qq25 := (Tropic.X.D.small _ false _ false qq8 _ (Tropic.X.NF.one qq7) qq23 :); have qq29 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq25 qq27) qq28 :);
     (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq29) :)
   have qq34 := fun (qq32 : Tropic.Good qq7 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow qq7 2) (Tropic.Step.of_zero _ _ true qq32)
   have qq35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq31) qq34
   let qq36 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq15 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq36
   have qq38 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq37
   have qq39 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) _ (Tropic.Op.subRow qq7 qq15 qq19) (Tropic.X.NF.atom qq7 qq15) (@Eq.refl (Hy ℝ) qq19) qq38
   let qq44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq44
   have qq46 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq45
   have qq47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq46 rfl
   let qq48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7)))
   let qq49 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq44
   let qq50 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq44
   let qq51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq50
   have qq52 := Tropic.X.NF.mul qq7 L qq3 qq4 qq48 qq49 qq51 (@Eq.refl (Hy ℝ) qq4) (Tropic.X.NF.atom qq7 L) (Tropic.X.NF.atom qq7 qq3) qq47
   have qq53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq54 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq54
   have qq56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq55
   have qq57 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq53 qq56
   have qq58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq2 qq4) (Tropic.X.NF.atom qq7 qq2) qq52 qq57
   have qq59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq61 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq37
   let qq62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq50
   have qq63 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq37 qq62 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq37 qq60 qq61
   have qq64 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq63 qq59 qq38
   have qq65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq15 qq14) (Tropic.X.NF.atom qq7 qq15) qq58 qq64
   have qq70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq36
   have qq73 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq37 qq62 qq72 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq60 qq71 qq70
   have qq74 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq73 qq59 qq70
   let qq76 := Scale.R.val (Ray.tr (Ray.bend U (Curve.sun g)))
   let qq77 := Scale.R.val (Ray.tr (Ray.bend U' (Curve.sun (Curve.flip g))))
   let qq78 := qq76 + qq77
   let qq79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq76 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq80 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq79
   let qq81 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq77 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq82 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq81
   have qq83 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq80 qq82
   let qq84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq82 qq80
   have qq85 := Tropic.X.NF.add qq7 qq76 qq77 qq78 qq80 qq82 qq84 (@Eq.refl (Hy ℝ) qq78) (Tropic.X.NF.atom qq7 qq76) (Tropic.X.NF.atom qq7 qq77) qq83
   have qq86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq88 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq55
   let qq89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq79
   have qq90 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq55 qq89 qq80 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq55 qq87 qq88
   have qq91 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq86 qq90 qq56
   let qq92 := qq2 - Scale.R.val (Ray.tr (Ray.bend U (Curve.sun g)) + Ray.tr (Ray.bend U' (Curve.sun (Curve.flip g))))
   let qq93 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq81
   let qq94 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq93 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq55 qq89)
   have qq95 := Tropic.X.NF.sub qq7 qq2 qq78 qq92 qq55 qq84 qq94 (Tropic.Op.subRow qq7 qq2 qq78) (Tropic.X.NF.atom qq7 qq2) qq85 qq91
   have qq99 := fun (qq97 : Tropic.Cmp qq7 (Scale.R.val q) qq8 qq92) => Iff.mp (@Iff.refl _) (Bay.Wave.energy (out x) _ u) (@Iff.mpr _ _ (@RTrop.grow H q _ _) qq97)
   let qq101 := Tropic.Step.cost qq7 (Scale.R.val p)
   let qq102 := Scale.R.val (Ray.tr (Ray.bend X (Curve.sun f)))
   let qq103 := L * qq102
   let qq104 := qq76 - qq103
   let qq105 := max qq104 0
   let qq106 := Scale.R.val (Ray.tr (Ray.bend X' (Curve.sun (Curve.flip f))))
   let qq107 := L * qq106
   let qq108 := qq77 - qq107
   let qq109 := max qq108 0
   let qq110 : (Tropic.Basis qq7) := { base := 13, env := Tropic.fork qq7 4 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => qq8) (Tropic.fork qq7 2 (fun h => qq15) (Tropic.fork qq7 3 (fun h => L) fun h => qq16)))
                                         (Tropic.fork qq7 6 (Tropic.fork qq7 5 (fun h => qq101) fun h => qq92) (Tropic.fork qq7 7 (fun h => Scale.R.val p) (Tropic.fork qq7 8 (fun h => qq105) fun h => qq109))) }
   have qq111 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl)
   have qq112 := Tropic.Mag.ofUnit _ _ (Scale.R.val q) _ (Tropic.Mag.negUnit _ _ _ qq111)
   have qq113 := Tropic.spot_intro qq7 qq110 7 (Scale.R.val p) 13 rfl rfl
   have qq117 := fun (qq115 : Tropic.Good qq7 false false qq101) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq115)
   have qq133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq134 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq133 qq87 qq70
   have qq135 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq86 qq134 qq70
   have qq138 := @AddGroup.existsAddOfLE ℝ Real.instAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
   have qq139 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have qq140 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ qq139)
   have qq141 := @instIsOrderedAddMonoidHy _ _ _ Real.instIsOrderedAddMonoid
   have qq143 := fun (qq137 : NSA.Obj.El (fixed ℝ)) => @sq_nonneg _ _ _ (@instExistsAddOfLEHy _ _ _ qq138) qq140 (@IsOrderedAddMonoid.toAddLeftMono _ _ _ qq141) (max (f.run qq137) 0)
   have qq144 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.R.val p) qq8 qq105) (@Iff.refl _) (Wire.cost (fst x) e (Curve.Tame.sun t) qq143)
   let qq147 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq105 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq147
   have qq150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq147
   have qq153 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq82 qq151
   let qq154 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq151 qq82
   let qq155 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq54
   have qq156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq154 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq155 qq80)
   have qq157 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq153 qq156
   have qq159 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq80
   have qq160 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq155 qq80 qq55 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq80 qq133 qq159
   let qq161 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq62 qq72
   have qq162 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq161 qq80
   have qq163 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq160 qq162
   let qq164 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq161 qq80
   have qq165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq154 qq164
   have qq166 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq163 qq165
   let qq167 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq102 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq168 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq167
   have qq169 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq168
   have qq170 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq169 (@Eq.refl Bool true)
   let qq171 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq167
   let qq172 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq167
   let qq173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq172
   have qq174 := Tropic.X.NF.mul qq7 L qq102 qq103 qq48 qq171 qq173 (@Eq.refl (Hy ℝ) qq103) (Tropic.X.NF.atom qq7 L) (Tropic.X.NF.atom qq7 qq102) qq170
   have qq175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq176 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq175 qq159
   have qq177 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq76 qq103) (Tropic.X.NF.atom qq7 qq76) qq174 qq176
   have qq178 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq148
   have qq179 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq180 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq179 qq87 qq70
   have qq181 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq180 qq178
   have qq182 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq105 qq104) (Tropic.X.NF.atom qq7 qq105) qq177 qq181
   have qq183 := Tropic.X.D.good _ true qq15 false _ _ qq182 (Tropic.Op.maxX qq7 qq104 qq19)
   have qq187 := fun (qq185 : NSA.Obj.El (fixed ℝ)) => @sq_nonneg _ _ _ (@instExistsAddOfLEHy _ _ _ qq138) qq140 (@IsOrderedAddMonoid.toAddLeftMono _ _ _ qq141) (max ((Curve.flip f).run qq185) 0)
   have qq188 := Wire.cost (snd x) e' (Curve.Tame.sun (Curve.Tame.flip t)) qq187
   have qq189 := @Iff.mp _ (¬Tropic.Cmp qq7 (Scale.R.val p) qq8 qq109) (@Iff.refl _) qq188
   let qq192 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq109 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   let qq193 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq192
   have qq195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq196 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq192
   have qq198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq148 qq196
   let qq199 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq173 qq89
   have qq200 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq148 qq196) qq199
   have qq201 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq198 qq200
   let qq202 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) qq106 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq7))
   have qq203 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq7) qq202
   have qq204 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq7) L _ _ _ 1 qq203
   have qq205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq204 (@Eq.refl Bool true)
   let qq206 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq202
   let qq207 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq7) L 1 qq202
   let qq208 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨1, 0, 0⟩) qq207
   have qq209 := Tropic.X.NF.mul qq7 L qq106 qq107 qq48 qq206 qq208 (@Eq.refl (Hy ℝ) qq107) (Tropic.X.NF.atom qq7 L) (Tropic.X.NF.atom qq7 qq106) qq205
   have qq210 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq211 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq82
   let qq212 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq207
   have qq213 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq212 qq82 qq208 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq82 qq210 qq211
   have qq214 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq77 qq107) (Tropic.X.NF.atom qq7 qq77) qq209 qq213
   have qq215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq216 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq193
   have qq217 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq193 qq93 qq82 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq193 qq86 qq216
   have qq218 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq193
   let qq219 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq193 qq93
   have qq220 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq208 qq219 qq212 qq82 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq193 qq193 qq215 qq217 qq218
   have qq221 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq7 qq109 qq108) (Tropic.X.NF.atom qq7 qq109) qq214 qq220
   have qq222 := Tropic.X.D.good _ true qq15 false _ _ qq221 (Tropic.Op.maxX qq7 qq108 qq19)
   let qq223 := qq102 + qq106
   have qq224 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq171 qq206
   let qq225 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq206 qq171
   have qq226 := Tropic.X.NF.add qq7 qq102 qq106 qq223 qq171 qq206 qq225 rfl (Tropic.X.NF.atom qq7 qq102) (Tropic.X.NF.atom qq7 qq106) qq224
   have qq227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq202 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq228 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq49
   have qq229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq230 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq7) _ _ _ _ _ qq229 qq228
   have qq231 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq227 qq230 qq228
   let qq232 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq202) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7)
     (⟨0, 1, 0⟩) qq167) qq49)
   have qq233 := Tropic.X.NF.sub qq7 qq3 qq223 qq9 qq49 qq225 qq232 (Tropic.Op.subRow qq7 qq3 qq223) (Tropic.X.NF.atom qq7 qq3) qq226 qq231
   have qq234 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq204 rfl
   have qq235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq169 rfl
   let qq236 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq7) (⟨0, 1, 0⟩) qq172
   have qq237 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq7) qq236 qq51
   have qq238 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq235 qq47 qq237
   let qq239 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq236
   have qq240 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq212 qq239
   have qq241 := @Cash.Proof.mulR _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ qq234 qq238 qq240
   have qq242 := Tropic.X.NF.mul qq7 L qq9 qq16 qq48 qq232 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq212 qq239) (@Eq.refl (Hy ℝ) qq16) (Tropic.X.NF.atom qq7 L) qq233 qq241
   have qq243 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq219
   have qq244 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq208 qq219 qq212 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq219 qq215 qq243
   have qq245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq219 qq239
   have qq246 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq212 qq239 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq208 qq219) qq219 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq219 qq239) qq244 qq245
   have qq248 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq192 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq249 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq93
   have qq250 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq193 qq93 qq196 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq93 qq248 qq249
   have qq251 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq148 qq93
   let qq252 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq148 qq93
   have qq253 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq148 qq196 qq219 qq93 qq252 qq250 qq251
   have qq254 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq89
   have qq255 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq173 qq89 qq236 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq89 qq179 qq254
   have qq256 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq89
   let qq257 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq89
   have qq258 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup qq7) qq51 qq236 qq199 qq89 qq257 qq255 qq256
   have qq259 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq7) qq252 qq257
   have qq260 := @Cash.Proof.both _ (Tropic.X.NF.setup qq7) _ _ _ _ _ _ _ qq253 qq258 qq259
   have qq262 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq263 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq264 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq151 qq82 qq148 qq93 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup qq7)) qq262 qq263 qq70
   have qq265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq7) qq72
   have qq266 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup qq7) qq62 qq72 qq51 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq72 qq53 qq265
   have qq267 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq268 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq7) qq72
   have qq269 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq161 qq80 qq51 qq89 qq72 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq72 qq266 qq267 qq268
   have qq270 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup qq7) qq154 qq164 qq252 qq257 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq7)) qq72 qq72 qq264 qq269 qq265
   have qq272 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq7) qq36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq289 := Tropic.checked qq7 qq110 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
   have qq291 := fun (qq1 : ¬AlmostLE (Scale.R.val p) qq2 qq4) => have qq22 := (fun (qq21 : ¬Tropic.Cmp qq7 (Scale.R.val p) qq8 qq15) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq21) :); have qq42 := (fun (qq17 : ¬Tropic.Cmp qq7 qq18 qq15 qq20) =>
     have qq40 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ qq39 qq17) (Tropic.X.NF.atom qq7 qq15) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq22) qq35 qq40 :) :);
     have qq43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq22) qq35 :); have qq68 := (fun (qq66 : ¬Tropic.Good qq7 false false (Tropic.Op.sub qq7 qq15 qq14)) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction qq42) qq43 (Tropic.Op.maxComp qq7 qq14 qq19 qq66) :); have qq69 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq68) :); have qq75 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ qq15 _ _ _ qq65 qq69) qq74 :); have qq131 := (fun (qq96 : Tropic.Promo qq7 true qq15 qq92) => have qq100 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq96) qq43 :);
     have qq121 := (Tropic.Mag.weak _ _ _ qq18 _ _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 6 qq92 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq96) qq43 (Tropic.Mag.twoMark qq7 (Scale.R.val q)) :);
     have qq123 := (fun (qq114 : Tropic.Cmp qq7 qq18 qq101 qq8) => have qq118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 5 qq101 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq114 qq117
     (Tropic.Mag.twoMark qq7 (Scale.R.val q)) :); have qq119 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq7 qq110 5 qq101 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq112 _ qq118) (@Tropic.checked qq7 qq110 _ 13 rfl rfl) :);
     have qq120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) (Classical.byContradiction qq22) qq35 qq119 :);
     have qq122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 6 qq92 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq99 qq100 _ (Tropic.Mag.plus _ _ _ _ qq120 _ qq121)
     (@Tropic.checked qq7 qq110 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq122 :) :); have qq124 := (Tropic.Mag.weak qq7 qq110 (Scale.R.val q) qq18 qq101 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro qq7 qq110 5 qq101 13 rfl rfl)
     (Scale.R.val p) (Tropic.Pack.spot (Nat.pow 13 7)) qq113 (Tropic.Step.cost_ub _ _ qq123) qq117 (Tropic.Mag.twoMark qq7 (Scale.R.val q)) :); have qq125 := (Tropic.Step.cmp_link _ qq18 _ _ (Tropic.Step.cost_ub _ _ qq123) qq117 :);
     have qq126 := (Tropic.Mag.weak _ _ _ _ _ _ qq113 _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) (And.left (@aligned G κ C H κ' C' E p D q L P)) qq125 (Tropic.Mag.rootMark qq7 (Scale.R.val q)) :);
     have qq127 := (Tropic.Mag.plus _ _ _ _ qq112 _ (Tropic.Mag.plus _ _ _ _ qq124 _ qq126) :); have qq128 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq7 _ 5 _ 13 rfl rfl) _ qq127 (@Tropic.checked qq7 qq110 _ 13 rfl rfl) :);
     have qq129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) (Classical.byContradiction qq22) qq35 qq128 :);
     have qq130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 6 qq92 13 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 1 qq8 13 rfl rfl) qq99 qq100 _ (Tropic.Mag.plus _ _ _ _ qq129 _ qq121)
     (@Tropic.checked qq7 qq110 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq130 :) :); have qq132 := (Tropic.X.D.lack qq7 qq15 true qq92 qq94 qq95 qq131 :); have qq146 := (fun (qq136 : Tropic.Cmp qq7 qq18 qq15 qq105) =>
     have qq145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 8 qq105 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq144 (Tropic.Step.cmp_link _ _ _ _ qq136 qq43) _ (@Tropic.Mag.plus qq7 qq110 _ _
     (@Tropic.Mag.weak qq7 qq110 _ _ qq8 _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) (Classical.byContradiction qq22) qq35 (@Tropic.Mag.rootMark qq7 _)) _
     (@Tropic.Mag.weak qq7 qq110 _ qq18 qq15 _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) qq105 _ (Tropic.spot_intro qq7 qq110 8 qq105 13 rfl rfl) qq136 qq43 (@Tropic.Mag.twoMark qq7 _))) (@Tropic.checked qq7 qq110 _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq145 :) :); have qq149 := (Tropic.X.D.small qq7 true qq15 true qq105 qq148 (Tropic.X.NF.atom qq7 qq105) qq146 :); have qq152 := (Tropic.X.D.negate qq7 true qq15 qq148 qq151 qq149 qq150 :);
     have qq158 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq132 qq135) qq152 qq157 :); have qq191 := (fun (qq184 : Tropic.Cmp qq7 qq18 qq15 qq109) => have qq190 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro qq7 qq110 9 qq109 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq189 (Tropic.Step.cmp_link _ _ _ _ qq184 qq43) _ (@Tropic.Mag.plus qq7 qq110 _ _ (@Tropic.Mag.weak qq7 qq110 _ _ qq8 _
     (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) (Classical.byContradiction qq22) qq35 (@Tropic.Mag.rootMark qq7 _)) _ (@Tropic.Mag.weak qq7 qq110 _ qq18 qq15 _
     (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) qq109 _ (Tropic.spot_intro qq7 qq110 9 qq109 13 rfl rfl) qq184 qq43 (@Tropic.Mag.twoMark qq7 _))) (@Tropic.checked qq7 qq110 _ 13 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ qq190 :) :); have qq194 := (Tropic.X.D.small qq7 true qq15 true qq109 qq193 (Tropic.X.NF.atom qq7 qq109) qq191 :); have qq197 := (Tropic.X.D.negate qq7 true qq15 qq193 qq196 qq194 qq195 :); have qq278 := (fun
     (qq13 : ¬Tropic.Promo qq7 false qq15 qq16) => have qq247 := (Tropic.X.D.plus _ _ _ _ _ _ qq222 (Tropic.X.D.lack _ _ _ _ _ qq242 qq13) qq246 :); have qq261 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ qq183 qq197 qq201) qq247 qq260 :); have qq271 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq75 qq158 qq166) qq261 qq270 :); have qq273 := (Tropic.X.D.doneNeg qq7 true qq15 qq72 qq37 qq271
     (Tropic.X.NF.atom qq7 qq15) qq272 :); have qq274 := (Tropic.X.D.good _ _ qq20 _ _ qq37 (Tropic.X.NF.atom qq7 qq15) qq273 :); have qq275 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq274 qq71) qq39 qq272 :);
     have qq276 := (Tropic.Step.sign_zero _ qq20 (Tropic.Op.maxY qq7 qq14 qq19) qq275 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq42) qq43 qq276 :) :); have qq279 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq278) :); have qq281 := (fun (qq12 : Tropic.Good qq7 false false qq9) => Tropic.Step.cmp_link _ qq18 _ _ qq279 qq43 (Tropic.Step.prod_right qq7 L qq9 qq16 rfl qq12) :); have qq284 := (fun
     (qq282 : Tropic.Good qq7 false false L) => Tropic.Step.cmp_link _ qq18 _ _ qq279 qq43 (Tropic.Step.prod_left qq7 L qq9 qq16 rfl qq282) :); have qq285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 3 L 13 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) (And.right (@budget G κ C H κ' C' E p D q L P)) qq284 (Tropic.Mag.rootMark qq7 (Scale.R.val p)) :); have qq286 := (Tropic.Mag.weak _ _ _ qq18 _ _
     (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 4 qq16 13 rfl rfl) qq279 qq43 (Tropic.Mag.twoMark qq7 (Scale.R.val p)) :); have qq287 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq7 qq110 _ _
     (@Tropic.Mag.ofMul qq7 qq110 L _ (Tropic.spot_intro qq7 qq110 3 L 13 rfl rfl) qq9 _ (@Tropic.spot_intro qq7 qq110 0 qq9 13 rfl rfl) qq16 _ (@Tropic.spot_intro qq7 qq110 4 qq16 13 (@Eq.refl (Hy ℝ) qq16) rfl) (@Eq.refl (Hy ℝ) qq16)
     (@Tropic.Step.cmp_link qq7 qq18 qq15 qq16 qq279 qq43))) _ qq286 :); have qq288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq7 qq110 _ _ (@Tropic.Mag.ofUnit qq7 qq110 _ _ (Tropic.Mag.negUnit _ _ _ qq111)) _
     (@Tropic.Mag.weak qq7 qq110 _ _ qq8 _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq15 _ (Tropic.spot_intro qq7 qq110 2 qq15 13 rfl rfl) (Classical.byContradiction qq22) qq35 (@Tropic.Mag.rootMark qq7 _))) _
     (Tropic.Mag.plus _ _ _ _ qq285 _ qq287) :); have qq290 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq7 qq110 0 qq9 13 rfl rfl) _ _ (Tropic.spot_intro qq7 qq110 1 qq8 13 rfl rfl) qq11 qq281 _ qq288 qq289 :);
     (Tropic.Mag.finish _ _ qq290 :)
   exact Classical.byContradiction qq291)

end Cable
end OAI.NumberTheory.RankCircuits.XTR.Lab
