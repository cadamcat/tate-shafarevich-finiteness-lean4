-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Grain
public import OAI.NumberTheory.RankCircuits.HX.Sub

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth
-- Discharge simple moderateness goals.

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Criterion for cuts to make a flag on score set s.
`le` expresses both antitonicity and constancy between scores. -/
structure Grained (f : ℝˢ → V.Sub) (s : Grain G) : Prop where
  le {t u} (h : ∀ x ∈ s, t ≤ x → u ≤ x) : f t ≤ f u
  full {t} (h : ∀ x ∈ s, t ≤ x) : f t = ⊤
  empty {t} (h : ∀ x ∈ s, x < t) : f t = ⊥

structure Flag (V : C.Obj) where
  cut : ℝˢ → V.Sub
  legal : Legal cut
  support : ∃ s, Grained cut s

namespace Flag

structure Within (X : V.Flag) (a b : ℝˢ) : Prop where
  low {t} (h : t ≤ a) : X.cut t = ⊤
  high {t} (h : b < t) : X.cut t = ⊥

abbrev box (X : V.Flag) (a : ℝˢ) := X.Within (-a) a

abbrev On (X : V.Flag) (s : Grain G) := Grained X.cut s

variable {X Y : V.Flag} {s : Grain G} {a b t : ℝˢ}

@[ext] theorem ext (e : ∀ t, X.cut t = Y.cut t) : X = Y := by
  cases X; cases Y; congr; exact funext e

instance : PartialOrder V.Flag where
  le X Y := ∀ t, X.cut t ≤ Y.cut t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm _ _ h k := ext fun t => le_antisymm (h t) (k t)

theorem le_iff : X ≤ Y ↔ ∀ t, X.cut t ≤ Y.cut t := .rfl

theorem grain (X : V.Flag) : ∃ s, X.On s := X.support

theorem antitone (X : V.Flag) : Antitone X.cut :=
  let ⟨_,hx⟩ := X.grain
  fun _ _ h => hx.le fun _ _ k => h.trans k

theorem On.mono (hx : X.On s) {r} (h : s ⊆ r) : X.On r where
  le k := hx.le fun _ w => k _ (h w)
  full k := hx.full fun _ w => k _ (h w)
  empty k := hx.empty fun _ w => k _ (h w)

theorem On.within (hx : X.On s) : X.Within s.lo s.hi where
  low h := hx.full fun _ w => h.trans (Grain.lo_le w)
  high h := hx.empty fun _ w => (Grain.le_hi w).trans_lt h

theorem On.low (hx : X.On s) (h : t ≤ s.lo) : X.cut t = ⊤ := hx.within.low h
theorem On.high (hx : X.On s) (h : s.hi < t) : X.cut t = ⊥ := hx.within.high h

theorem On.ceil (hx : X.On s) (h : t ≤ s.hi) : X.cut (s.ceil t) = X.cut t :=
  le_antisymm (X.antitone (Grain.le_ceil h)) (hx.le fun _ w => Grain.ceil_le w)

theorem On.le_of (hx : X.On s) (k : ∀ t ∈ s, X.cut t ≤ Y.cut t) : X ≤ Y := by
  intro t
  rcases le_or_gt t s.hi with h | h
  · rw [← hx.ceil h]
    exact (k _ (Grain.ceil_mem h)).trans (Y.antitone (Grain.le_ceil h))
  · rw [hx.high h]; exact bot_le

theorem Within.mono (hx : X.Within a b) {c d} (l : c ≤ a) (r : b ≤ d) :
    X.Within c d where
  low h := hx.low (h.trans l)
  high h := hx.high (r.trans_lt h)

theorem box.mono (hx : X.box a) (l : a ≤ b) : X.box b :=
  Within.mono hx (neg_le_neg l) l

theorem On.box (hx : X.On s) : X.box (max (-s.lo) s.hi) :=
  hx.within.mono (by (set_option backward.isDefEq.respectTransparency false in
                      let q2 := max (-Grain.lo s) (Grain.hi s)
                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                      let q5 := Tropic.Op.sub q4 (-q2) (Grain.lo s)
                      let q6 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => -Grain.lo s) (Tropic.fork q4 1 (fun h => Grain.lo s) fun h => Tropic.Step.zero q4)) (Tropic.fork q4 4 (Tropic.fork q4 3
                        (fun h => Tropic.Op.sub q4 q2 (-Grain.lo s)) fun h => q2) (Tropic.fork q4 5 (fun h => -q2) fun h => q5)) }
                      have q7 := Tropic.spot_intro q4 q6 0 (-Grain.lo s) 15 rfl rfl
                      have q8 := Tropic.spot_intro q4 q6 1 (Grain.lo s) 15 rfl rfl
                      have q9 := Tropic.spot_intro q4 q6 2 (Tropic.Step.zero q4) 15 rfl rfl
                      have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.negRow q4 (Grain.lo s))
                      have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 3 _ 15 rfl rfl) _ _ q7 q2 _ (@Tropic.spot_intro q4 q6 4 q2 15 rfl rfl) (@Tropic.Op.subRow q4 q2 _))
                      have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.radd q4 q6 _ _ (@Tropic.spot_intro q4 q6 5 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q4 q6 4 q2 15 rfl rfl) _ _ q9 (@Tropic.Op.negRow q4 q2))) _
                        (@Tropic.Lin.rzNeg q4 q6 _ (@Tropic.Lin.radd q4 q6 q5 _ (@Tropic.spot_intro q4 q6 6 q5 15 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro q4 q6 5 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                      have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q12
                      have q14 := Tropic.spot_intro q4 q6 3 (Tropic.Op.sub q4 q2 (-Grain.lo s)) 15 rfl rfl
                      have q15 := Tropic.Lin.ofGood _ _ true q5 false _ _ q14 (Tropic.Op.maxX q4 (-Grain.lo s) (Grain.hi s))
                      have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q13) (Tropic.Pack.spot (Nat.pow 15 3)) q15
                      have q20 := fun (q1 : ¬-q2 ≤ Grain.lo s) => have q18 := (fun (q17 : Tropic.Good q4 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) q17) :);
                        (Tropic.Lin.finish q4 q6 true q5 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                           (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                           (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.spot (Nat.pow 15 3))) q16 0 (@Tropic.checked q4 q6 _ 15 rfl rfl) q18 :)
                      exact Classical.byContradiction q20)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                 have q4 := Tropic.Op.subRow q3 (max (-Grain.lo s) (Grain.hi s)) (Grain.hi s)
                                                                 let q5 := Tropic.Op.sub q3 (Grain.hi s) (max (-Grain.lo s) (Grain.hi s))
                                                                 have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-Grain.lo s) (Grain.hi s)) (Grain.hi s)) fun h =>
                                                                                                      Grain.hi s) (Tropic.fork q3 2 (fun h => max (-Grain.lo s) (Grain.hi s)) fun h => q5) }) 0 (Tropic.Op.sub q3 (max (-Grain.lo s)
                                                                   (Grain.hi s)) (Grain.hi s)) 9 rfl rfl
                                                                 have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-Grain.lo s) (Grain.hi s)) (Grain.hi s)) fun h =>
                                                                                                      Grain.hi s) (Tropic.fork q3 2 (fun h => max (-Grain.lo s) (Grain.hi s)) fun h => q5) }) 1 (Grain.hi s) 9 rfl rfl
                                                                 have q8 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-Grain.lo s) (Grain.hi s)) (Grain.hi s)) fun h =>
                                                                                                      Grain.hi s) (Tropic.fork q3 2 (fun h => max (-Grain.lo s) (Grain.hi s)) fun h => q5) }) 2 (max (-Grain.lo s) (Grain.hi s)) 9 rfl rfl
                                                                 have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4)
                                                                 have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ q5 _ (@Tropic.spot_intro q3 _ 3 q5 9 rfl rfl) _ _ q8 _ _ q7 (@Tropic.Op.subRow q3 _ _))
                                                                 have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                                                 have q12 := Tropic.Lin.ofGood _ _ true q5 false _ _ q6 (Tropic.Op.maxY q3 (-Grain.lo s) (Grain.hi s))
                                                                 have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.spot (Nat.pow 9 0)) q12
                                                                 have q17 := fun (q1 : ¬Grain.hi s ≤ max (-Grain.lo s) (Grain.hi s)) => have q15 := (fun (q14 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _
                                                                   (@Tropic.Op.leSub q3 _ _) q14) :); (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (max (-Grain.lo s) (Grain.hi s))
                                                                                                                                 (Grain.hi s)) fun h => Grain.hi s) (Tropic.fork q3 2 (fun h => max (-Grain.lo s) (Grain.hi s)) fun h =>
                                                                                                         q5) }) true q5 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot
                                                                                                         (Nat.pow 9 0))) q13 0 (@Tropic.checked q3 _ _ 9 rfl rfl) q15 :)
                                                                 exact Classical.byContradiction q17))

theorem exists_box (X : V.Flag) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ X.box b :=
  let ⟨s,h⟩ := X.grain
  ⟨_,by (set_option backward.isDefEq.respectTransparency false in
         let q2 := max (-Grain.lo s) (Grain.hi s)
         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
         let q6 := Tropic.Step.two q5
         let q8 := Tropic.Step.one q5
         have q10 := fun (q7 : Tropic.Good q5 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
         let q12 := Tropic.Op.sub q5 q2 (Grain.hi s)
         let q13 := Tropic.Step.zero q5
         let q14 := Tropic.Op.sub q5 q2 (-Grain.lo s)
         let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Grain.hi s) fun h => q2) (Tropic.fork q5 2 (fun h => q12) fun h => q8)) (Tropic.fork q5 5 (Tropic.fork q5 4
           (fun h => -Grain.lo s) fun h => Grain.lo s) (Tropic.fork q5 6 (fun h => q13) fun h => q14)) }
         have q16 := Tropic.spot_intro q5 q15 0 (Grain.hi s) 15 rfl rfl
         have q19 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) 15 rfl rfl
         have q23 := Tropic.spot_intro q5 q15 4 (-Grain.lo s) 15 rfl rfl
         have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) _ _ q23 _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (-Grain.lo s))
         have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ q16 q2 _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _)))
         have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 5 _ 15 rfl rfl) q13 _
           (@Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) (@Tropic.Op.negRow q5 _))) _ q25
         have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
         have q28 := Tropic.Lin.ofGood q5 q15 true q12 true q13 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q13 15 rfl rfl) q27
         have q29 := Tropic.Lin.plus q5 q15 true q12 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Lin.ofZero _ _ true q12 _ q26) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 15 6))) q28
         have q30 := Tropic.spot_intro q5 q15 5 (Grain.lo s) 15 rfl rfl
         have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) (Tropic.Op.subRow q5 q2 (Grain.hi s))
         have q63 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
         have q65 := fun (q1 : ¬Scale.Mod G q2) => have q21 := (fun (q3 : Tropic.Cmp q5 q6 q2 (Grain.hi s)) => have q11 := (Tropic.Step.cmp_link _ _ _ _ q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :);
           have q17 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (@Grain.hi_mod G s) q11 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q18 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ q16 q3 (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _
           (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q17 _ q18) q19 :); (Tropic.Mag.finish _ _ q20 :) :); have q38 := (fun (q32 : ¬Tropic.Cmp q5 q6 q2 q12) =>
           have q33 := (Tropic.Lin.ofSmall q5 q15 false q2 true q12 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) q32 :); have q34 := (Tropic.Lin.plus q5 q15 false q2 (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q21) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q33 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q2 _ q35) _ q34 :);
           (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ q36 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q44 := (fun (q31 : Tropic.Promo q5 false q12 (Grain.lo s)) => have q40 := (Tropic.Step.cmp_link _ q6 _ _
           (Tropic.Step.promo_cmp _ _ _ _ q31) q39 :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) (@Grain.lo_mod G s) q40 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
           have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.plus q5 q15 _ _ (@Tropic.Mag.weak q5 q15 _ q6 q2 _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl)
           (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q15 _ q6 q12 _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ q30
           (Tropic.Step.promo_cmp _ _ _ _ q31) q39 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 3 q8 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q1 q10 _ q42
           (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofNotPromo q5 q15 q12 false (Grain.lo s) (Tropic.Pack.spot (Nat.pow 15 5)) q30 q44 :); have q49 := (fun
           (q46 : ¬Tropic.Good q5 false false q14) => have q47 := (Tropic.Op.maxComp q5 (-Grain.lo s) (Grain.hi s) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) q47 :) :);
           have q50 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q49) :); have q51 := (Tropic.Lin.ofGood q5 q15 true q12 true q14 (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q5 q15 7 q14 15 rfl rfl) q50 :);
           have q57 := (fun (q54 : Tropic.Good q5 true true q12) => have q55 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q5 (-Grain.lo s) (Grain.hi s)) q54 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38)
           (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) q55 :) :); have q59 := (fun (q22 : ¬Tropic.Promo q5 false q12 (Grain.hi s)) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0))
           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 5)) q45 _ q52 :); (Tropic.Lin.finish q5 q15 true q12 true
           (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
           (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 4)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q53) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q57 :) :); have q60 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) (Classical.byContradiction q38) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) (Tropic.Mag.rootMark q5 q6) :);
           have q62 := (Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q15 2 q12 15 rfl rfl) _ _ q16 q60 q39 (Tropic.Mag.rootMark q5 q6) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _
           (Tropic.spot_intro q5 q15 1 q2 15 rfl rfl) q21 (Tropic.Step.cmp_link _ q6 _ _ q60 q39) _ (Tropic.Mag.plus _ _ _ _ q61 _ q62) q63 :); (Tropic.Mag.finish _ _ q64 :)
         exact Classical.byContradiction q65),by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 := max (-Grain.lo s) (Grain.hi s)
                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                  let q5 := Tropic.Step.zero q4
                                                  let q6 := Tropic.Op.sub q4 (Grain.lo s) (Grain.hi s)
                                                  let q7 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => -Grain.lo s) fun h => Grain.lo s) (Tropic.fork q4 2 (fun h => q5) fun h =>
                                                                                    Tropic.Op.sub q4 q2 (-Grain.lo s))) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q2) fun h => Tropic.Op.sub q4 q2 (Grain.hi s)) (Tropic.fork q4 6 (fun h =>
                                                    Grain.hi s) fun h => q6)) }
                                                  have q8 := Tropic.spot_intro q4 q7 0 (-Grain.lo s) 19 rfl rfl
                                                  have q9 := Tropic.spot_intro q4 q7 1 (Grain.lo s) 19 rfl rfl
                                                  have q10 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ (Tropic.spot_intro q4 q7 2 q5 19 rfl rfl) (Tropic.Op.negRow q4 (Grain.lo s))
                                                  have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 3 _ 19 rfl rfl) _ _ q8 q2 _ (@Tropic.spot_intro q4 q7 4 q2 19 rfl rfl) (@Tropic.Op.subRow q4 q2 _))
                                                  have q12 := Tropic.spot_intro q4 q7 6 (Grain.hi s) 19 rfl rfl
                                                  have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 7 q6 19 rfl rfl) _ _ q12 _ _ q9 (Tropic.Op.subRow q4 (Grain.lo s) (Grain.hi s))
                                                  have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 _ _ (@Tropic.spot_intro q4 q7 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q7 6 _ 19 rfl rfl) q2 _
                                                    (@Tropic.spot_intro q4 q7 4 q2 19 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q13
                                                  have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q14
                                                  have q16 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5)
                                                  have q17 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q7 2 q5 19 rfl rfl) q16
                                                  have q18 := Tropic.Lin.plus q4 q7 true q2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
                                                    (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Lin.ofZero _ _ true q2 _ q15) (Tropic.Pack.spot (Nat.pow 19 2)) q17
                                                  have q19 := @Iff.mp _ (Tropic.Good q4 true true q6) (Tropic.Op.leSub q4 (Grain.lo s) (Grain.hi s)) (@Grain.lo_le_hi G s)
                                                  have q20 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q4 q7 7 q6 19 rfl rfl) q19
                                                  have q21 := Tropic.spot_intro q4 q7 5 (Tropic.Op.sub q4 q2 (Grain.hi s)) 19 rfl rfl
                                                  have q22 := Tropic.Lin.ofGood _ _ true q2 false _ _ q21 (Tropic.Op.maxY q4 (-Grain.lo s) (Grain.hi s))
                                                  have q23 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q20
                                                  have q24 := Tropic.spot_intro q4 q7 3 (Tropic.Op.sub q4 q2 (-Grain.lo s)) 19 rfl rfl
                                                  have q25 := Tropic.Lin.ofGood _ _ true q2 false _ _ q24 (Tropic.Op.maxX q4 (-Grain.lo s) (Grain.hi s))
                                                  have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q25 _ q23
                                                  have q27 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 19 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 19 4)) 2))) 19 rfl rfl
                                                  have q29 := fun (q1 : ¬0 ≤ q2) => Tropic.Lin.finish q4 q7 true q2 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q7 4 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 19 1)))))) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q26) 1 q27 q1
                                                  exact Classical.byContradiction q29),h.box⟩

theorem common (X Y : V.Flag) : ∃ s, X.On s ∧ Y.On s :=
  let ⟨s,h⟩ := X.grain
  let ⟨r,k⟩ := Y.grain
  ⟨s ∪ r,h.mono Grain.subset_union_left,k.mono Grain.subset_union_right⟩

/-! ## Law and constructors -/

def Rep (p : Grain G × (ℝˢ → V.Sub)) (X : V.Flag) : Prop :=
  X.On p.1 ∧ p.2 = X.cut

abbrev space (C : HX G κ) :=
  let t := internalSpace Dyn.{0}
  (t.prod (t.hom C.zoneSpace)).witness

instance : Law V.Flag (space C) := Law.present Rep

instance : AllLegal V.Flag := by
  constructor
  intro X
  obtain ⟨s,h⟩ := X.grain
  have := X.legal
  exact legal_present (R := Rep) (a := (s,X.cut)) (by exact fun I => plot_pair (legal_auto s I) (this I)) ⟨h,rfl⟩

section
variable {I : NSA.Obj} [Testable I] {U : I → C.Obj} {x : ∀ i, (U i).Flag}

/-- Characterization of legal families. Does not require legal U. -/
theorem legal_iff (x : ∀ i, (U i).Flag) :
    Legal x ↔ Legal (fun i => (x i).cut) ∧
      ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) := by
  refine (legal_family_present_iff (fun _ => Rep) x).trans ?_
  constructor
  · rintro ⟨p,_,r⟩
    rw [← funext fun i => (r i).2]
    exact ⟨by exact fun I_1 => plot_fun fun J r x a => plot_snd (Plot.app (‹Legal p› J) a),_,by exact fun I_1 => plot_fun fun J r x a => plot_fst (Plot.app (‹Legal p› J) a),fun i => (r i).1⟩
  · rintro ⟨_,s,_,r⟩
    exact ⟨fun i => (s i,(x i).cut),by exact fun I_1 => plot_fun fun J r x_1 a => plot_pair (Plot.app (‹Legal s› J) a) (Plot.app (‹Legal fun i => (x i).cut› J) a),fun i => ⟨r i,rfl⟩⟩

theorem grains (h : Legal x) : ∃ s : I → Grain G, Legal s ∧ ∀ i, (x i).On (s i) :=
  ((legal_iff x).mp h).2

theorem boxes (h : Legal x) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨s,_,r⟩ := grains h
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
      (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.low ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app
      (Grain.legal_points J) (Plot.app (‹Legal s› J) a))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => Grain.high ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ)
      (legal_auto Transfer.Prog.empty J) (Plot.app (Grain.legal_points J) (Plot.app (‹Legal s› J) a)))))) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,by (set_option backward.isDefEq.respectTransparency false in
                 exact Classical.byContradiction (fun (q1 : ¬0 ≤ b) => q1 p)),fun i => (r i).box.mono (le_of_abs_le (k i))⟩

end

theorem plot_of {I : Probe} {U : I → C.Obj} {x : ∀ i, (U i).Flag} (s : I → Grain G)
    (h : ∀ i, (x i).On (s i))
    (l : Plot (fun i => (x i).cut)) (ls : Legal s) :
    Plot x :=
  plot_iff_legal.mpr ((legal_iff x).mpr ⟨l.asLegal,s,ls,h⟩)

theorem legal_cut : Legal (@cut G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Flag (x i)), Plot x_1 → Plot fun i => (x_1 i).cut from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun I U hU x hx => (?_ : Plot fun i => (x i).cut)
  exact plot_iff_legal.mpr ((legal_iff x).mp hx.asLegal).1

def make (s : Grain G) (f : ℝˢ → V.Sub) (h : Grained f s)
    (l : Legal f) : V.Flag := ⟨f,l,s,h⟩

theorem make_on (s : Grain G) (f : ℝˢ → V.Sub) (h l) : (make s f h l).On s := h

theorem legal_make : Legal (@make G κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → Grain G), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → NSA.Obj.El (fixed ℝ) → Obj.Sub (x i)), Plot x_2 → ∀ (x_3 : ∀ (i : NSA.Obj.El ↑I), Grained
    (x_2 i) (x_1 i)), Plot x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), Legal (x_2 i)), Plot x_4 → Plot fun i => make (x_1 i) (x_2 i) (x_3 i) (x_4 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun
    fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3)
    (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j))
    (Plot.reindex a_3 r_3) x_4 a_4
  refine fun I U hU s hs f hf r hr l hl => (?_ : Plot fun i => make (s i) (f i) (r i) (l i))
  exact plot_of (ls := by exact fun I_1 => Plot.asLegal hs I_1) s (fun i => r i) hf

end Flag

/-- Constant-score flag. -/
def const (V : C.Obj) (a : ℝˢ) (ma : G.Mod a) : V.Flag :=
  Flag.make (l := by exact fun I => plot_fun fun J r x a_1 => plot_ite (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                       (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a_1) (legal_auto a J))) (legal_auto ⊤ J) (legal_auto ⊥ J)) (.single a ma) (fun t => if t ≤ a then ⊤ else ⊥) {
    le h := by
      split
      · rw [if_pos (h a (by simp) ‹_›)]
      · exact bot_le
    full h := if_pos (h a (by simp))
    empty h := if_neg (not_le.mpr (h a (by simp)))
  }

set_option maxRecDepth 100000 in
theorem legal_const : Legal (@const G κ C) := by unfold const; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q9 := fixed ℝ
                                                                         let q11 := internalSpace Dyn
                                                                         have q122 := fun (q91 : HX.Obj C) (q92 : NSA.Obj.El q9) (q93 : Scale.Mod G q92) => have q106 := (Eq.trans (propext (@Grain.mem_single _ _ q92 q93)) (@eq_self
                                                                           (NSA.Obj.El q9) q92) :); have q109 := (@le_refl (Obj.Sub q91) Sub.instPartialOrder.toPreorder ⊤ :);
                                                                           have q112 : (∀ {q94 q95 : NSA.Obj.El q9}, (∀ x ∈ Grain.single q92 q93, q94 ≤ x → q95 ≤ x) → LE.le (α := Obj.Sub q91) (if q94 ≤ q92 then ⊤ else ⊥)
                                                                             (if q95 ≤ q92 then ⊤ else ⊥)) := (fun {q94 : NSA.Obj.El q9} {q95 : NSA.Obj.El q9} (q96 : ∀ x ∈ Grain.single q92 q93, q94 ≤ x → q95 ≤ x) =>
                                                                           let q99 : (Obj.Sub q91) := if q95 ≤ q92 then ⊤ else ⊥; have q101 := (@bot_le (Obj.Sub q91) Sub.instPartialOrder.toLE Sub.instBoundedOrder.toOrderBot q99 :);
                                                                           have q102 := (fun (q97 : ¬q94 ≤ q92) => have q98 := (@if_neg _ (LinearOrder.toDecidableLE q94 q92) q97 (Obj.Sub q91) ⊤ ⊥ :); have q100 := (congrFun' (@congrArg _
                                                                           (Obj.Sub q91 → Prop) _ _ LE.le q98) q99 :); (Eq.mpr (id q100) q101 :) :); have q110 := (fun (q103 : q94 ≤ q92) => have q104 := (@if_pos _
                                                                           (LinearOrder.toDecidableLE q94 q92) q103 (Obj.Sub q91) ⊤ ⊥ :); have q105 := (congrFun' (@congrArg _ (Obj.Sub q91 → Prop) _ _ LE.le q104) q99 :);
                                                                           have q107 := (@if_pos _ (LinearOrder.toDecidableLE q95 q92) (q96 _ (of_eq_true q106) q103) (Obj.Sub q91) ⊤ ⊥ :); have q108 := (id (@congrArg _ Prop _ _ (fun _a =>
                                                                           ⊤ ≤ _a) q107) :); (Eq.mpr (id q105) (Eq.mpr q108 q109) :) :); (@Decidable.casesOn (q94 ≤ q92) (fun (x : Decidable (q94 ≤ q92)) => @LE.le (Obj.Sub q91) _ (@ite
                                                                           (Obj.Sub q91) (q94 ≤ q92) (LinearOrder.toDecidableLE q94 q92) ⊤ ⊥) q99) (LinearOrder.toDecidableLE q94 q92) q102 q110 :) :);
                                                                           have q116 := (fun {q113 : NSA.Obj.El q9} (q114 : ∀ x ∈ Grain.single q92 q93, q113 ≤ x) => @if_pos _ (LinearOrder.toDecidableLE q113 q92) (q114 _ (of_eq_true q106))
                                                                           (Obj.Sub q91) ⊤ ⊥ :); have q121 := (fun {q117 : NSA.Obj.El q9} (q118 : ∀ x ∈ Grain.single q92 q93, x < q117) => have q119 := (@not_le
                                                                           (NSA.Obj.El q9) instLinearOrderHy q117 q92 :); (@if_neg _ (LinearOrder.toDecidableLE q117 q92) (Iff.mpr q119 (q118 _ (of_eq_true q106))) (Obj.Sub q91) ⊤ ⊥ :) :);
                                                                           (Grained.mk @q112 @q116 @q121 :)
                                                                         have q139 := fun (q123 : HX.Obj C) (q124 : NSA.Obj.El q9) (q125 : Probe) => have q137 := (fun (q126 : Probe) (q127 : NSA.Obj.El (Arr q126.obj q125.obj))
                                                                           (q128 : NSA.Obj.El q126.obj → NSA.Obj.El q9) (q129 : Plot q128) => have q130 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                           (Option Unit))) Transfer.Prog.empty q126 :); have q131 := (@legal_auto _ _ _ (NSA.instAllLegalEl q9) q124 q126 :); have q132 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                           ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q130 q129) q131 :); have q133 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q132 :);
                                                                           have q134 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C q123) ⊤ q126 :); have q135 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C q123) ⊥ q126 :);
                                                                           (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (q128 i) q124) _ _ q133 q134 q135 :) :);
                                                                           (@plot_fun q125 (fun i => NSA.Obj.El q9) (fun i x => Obj.Sub q123) q11 C.zoneSpace (fun i => instLawElInternalSpaceDyn q9) (fun i x => Sub.instLawZoneSpace)
                                                                              (fun i t => if t ≤ q124 then ⊤ else ⊥) q137 :)
                                                                         exact fun (q1 : Probe) => have q143 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q141 := (fun
                                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → NSA.Obj.El q9) (q10 : Plot q8) => have q90 := (fun (q12 : Probe) (q13 : NSA.Obj.El
                                                                           (Arr q12.obj q6.obj)) (q14 : ∀ (j : NSA.Obj.El q12.obj), Scale.Mod G (q8 (ieval q13 j))) (q15 : Plot q14) => have q16 := (Plot.app
                                                                           (@legal_ieval_const q12.obj q6.obj q13 q12) (plot_id q12) :); have q17 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q12) q16 :); have q18 := (Plot.app
                                                                           (@Flag.legal_make G κ C q12) (Plot.app (Plot.asLegal q5 q12) q17) :); have q19 := (Plot.app (@Grain.legal_single G q12) (Plot.app (Plot.asLegal q10 q12) q16) :);
                                                                           have q21 := (plot_proof (fun (q20 : NSA.Obj.El q12.obj) => q14 q20) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q12.obj) =>
                                                                           q14 q20) q21 :); have q36 := (fun (q23 : Probe) (q24 : NSA.Obj.El (Arr q23.obj q12.obj)) (q25 : NSA.Obj.El q23.obj → NSA.Obj.El q9) (q26 : Plot q25) =>
                                                                           have q27 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q23 :); have q28 := (Plot.app
                                                                           (@legal_ieval_const q23.obj q12.obj q24 q23) (plot_id q23) :); have q29 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q23) q28 :);
                                                                           have q30 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q26) (Plot.app (Plot.asLegal q10 q23) q29) :);
                                                                           have q31 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q30 :); have q32 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q23) q29 :);
                                                                           have q33 := (Plot.app (@Sub.legal_top G κ C q23) (Plot.app (Plot.asLegal q5 q23) q32) :); have q34 := (Plot.app (@Sub.legal_bot G κ C q23) (Plot.app
                                                                           (Plot.asLegal q5 q23) q32) :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (q25 i) (q8 (ieval q13 (ieval q24 i)))) _ _ q31 q33 q34 :) :);
                                                                           have q37 := (@plot_fun q12 (fun i => NSA.Obj.El q9) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q13 i)))) q11 C.zoneSpace (fun i => instLawElInternalSpaceDyn q9)
                                                                           (fun i x => Sub.instLawZoneSpace) (fun i t => if t ≤ q8 (ieval q13 i) then ⊤ else ⊥) q36 :);
                                                                           have q71 : (∀ (q38 : NSA.Obj.El q12.obj), Grained (κ := κ) (C := C) (V := q4 (ieval q7 (ieval q13 q38))) (fun (t : NSA.Obj.El q9) => if t ≤ q8
                                                                             (ieval q13 q38) then ⊤ else ⊥) (Grain.single (q8 (ieval q13 q38)) (q14 q38))) := (fun (q38 : NSA.Obj.El q12.obj) => let q42 := (q8 (ieval q13 q38) :);
                                                                           have q43 := (q14 q38 :); let q44 := (Grain.single q42 q43 :); let q46 := (q4 (ieval q7 (ieval q13 q38)) :); have q55 := (Eq.trans (propext
                                                                           (@Grain.mem_single _ _ q42 q43)) (@eq_self (NSA.Obj.El q9) q42) :); have q57 := (@le_refl (Obj.Sub q46) Sub.instPartialOrder.toPreorder ⊤ :);
                                                                           have q61 : (∀ {q39 q40 : NSA.Obj.El q9}, (∀ x ∈ q44, q39 ≤ x → q40 ≤ x) → LE.le (α := Obj.Sub q46) (if q39 ≤ q42 then ⊤ else ⊥)
                                                                             (if q40 ≤ q42 then ⊤ else ⊥)) := (fun {q39 : NSA.Obj.El q9} {q40 : NSA.Obj.El q9} (q41 : ∀ x ∈ q44, q39 ≤ x → q40 ≤ x) =>
                                                                           let q48 : (Obj.Sub q46) := if q40 ≤ q42 then ⊤ else ⊥; have q50 := (@bot_le (Obj.Sub q46) Sub.instPartialOrder.toLE Sub.instBoundedOrder.toOrderBot q48 :);
                                                                           have q51 := (fun (q45 : ¬q39 ≤ q42) => have q47 := (@if_neg _ (LinearOrder.toDecidableLE q39 q42) q45 (Obj.Sub q46) ⊤ ⊥ :); have q49 := (congrFun' (@congrArg _
                                                                           (Obj.Sub q46 → Prop) _ _ LE.le q47) q48 :); (Eq.mpr (id q49) q50 :) :); have q59 := (fun (q52 : q39 ≤ q42) => have q53 := (@if_pos _
                                                                           (LinearOrder.toDecidableLE q39 q42) q52 (Obj.Sub q46) ⊤ ⊥ :); have q54 := (congrFun' (@congrArg _ (Obj.Sub q46 → Prop) _ _ LE.le q53) q48 :); have q56 := (@if_pos _
                                                                           (LinearOrder.toDecidableLE q40 q42) (q41 _ (of_eq_true q55) q52) (Obj.Sub q46) ⊤ ⊥ :); have q58 := (Eq.mpr (id (@congrArg _ Prop _ _ (fun _a => ⊤ ≤ _a) q56)) q57 :);
                                                                           (Eq.mpr (id q54) q58 :) :); (@Decidable.casesOn (q39 ≤ q42) (fun (x : Decidable (q39 ≤ q42)) => @LE.le (Obj.Sub q46) _ (@ite (Obj.Sub q46) (q39 ≤ q42)
                                                                           (LinearOrder.toDecidableLE q39 q42) ⊤ ⊥) q48) (LinearOrder.toDecidableLE q39 q42) q51 q59 :) :); have q65 := (fun {q62 : NSA.Obj.El q9} (q63 : ∀ x ∈ q44, q62 ≤ x) =>
                                                                           @if_pos _ (LinearOrder.toDecidableLE q62 q42) (q63 _ (of_eq_true q55)) (Obj.Sub q46) ⊤ ⊥ :); have q70 := (fun {q66 : NSA.Obj.El q9} (q67 : ∀ x ∈ q44, x < q66) =>
                                                                           have q68 := (@not_le (NSA.Obj.El q9) instLinearOrderHy q66 q42 :); (@if_neg _ (LinearOrder.toDecidableLE q66 q42) (Iff.mpr q68 (q67 _ (of_eq_true q55)))
                                                                           (Obj.Sub q46) ⊤ ⊥ :) :); (Grained.mk @q61 @q65 @q70 :) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app q18 q22) q37) q71 (@plot_proof q12 _ q71) :);
                                                                           have q88 := (fun (q73 : NSA.Obj.El q12.obj) => have q83 := (@Sub.instAllLegal G κ C (q4 (ieval q7 (ieval q13 q73))) :); (fun (q74 : Probe) => have q85 := (fun
                                                                           (q75 : Probe) (q76 : NSA.Obj.El (Arr q75.obj q74.obj)) (q77 : NSA.Obj.El q75.obj → NSA.Obj.El q9) (q78 : Plot q77) => have q79 := (@legal_auto _ _ _
                                                                           (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q75 :); have q80 := (@legal_auto _ _ _ (NSA.instAllLegalEl q9) (q8 (ieval q13 q73)) q75 :);
                                                                           have q81 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q79 q78) q80 :); have q82 := (Transfer.Prog.plot_readProp _ (fun ρ =>
                                                                           ρ.1.2 ≤ ρ.2) q81 :); (@plot_ite _ _ _ _ _ (fun i => LinearOrder.toDecidableLE (q77 i) (q8 (ieval q13 q73))) _ _ q82 (@legal_auto _ _ _ q83 ⊤ q75)
                                                                           (@legal_auto _ _ _ q83 ⊥ q75) :) :); (@plot_fun q74 (fun i => NSA.Obj.El q9) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q13 q73)))) q11 C.zoneSpace (fun i =>
                                                                           instLawElInternalSpaceDyn q9) (fun i x => Sub.instLawZoneSpace) (fun i t => if t ≤ q8 (ieval q13 q73) then ⊤ else ⊥) q85 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q72 q88
                                                                           (@plot_proof q12 _ q88) :) :); (@plot_fun q6 (fun i => Scale.Mod G (q8 i)) (fun i x => Flag (q4 (ieval q7 i))) (trivialSpace Unit) (Flag.space C) (fun i =>
                                                                           instLawTrivialSpaceUnit (Scale.Mod G (q8 i))) (fun i x => Flag.instLawSpace) (fun i ma => Flag.make (Grain.single (q8 i) ma) (fun t => if t ≤ q8 i then ⊤ else ⊥)
                                                                           (q122 (q4 (ieval q7 i)) (q8 i) ma) (q139 (q4 (ieval q7 i)) (q8 i))) q90 :) :); (@plot_fun q2 (fun i => NSA.Obj.El q9) (fun i x => Scale.Mod G x → Flag (q4 i)) q11
                                                                           (Space.hom (trivialSpace Unit) (Flag.space C)) (fun i => instLawElInternalSpaceDyn q9) (fun i x => instLawForallHom) (fun i a ma => Flag.make (Grain.single a ma)
                                                                           (fun t => if t ≤ a then ⊤ else ⊥) (q122 (q4 i) a ma) (q139 (q4 i) a)) q141 :) :);
                                                                           (@plot_fun q1 (fun i => HX.Obj C) (fun i x => (a : NSA.Obj.El q9) → Scale.Mod G a → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q11 (Space.hom (trivialSpace Unit) (Flag.space C))) (fun i =>
                                                                              instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i V a ma => Flag.make (Grain.single a ma) (fun t => if t ≤ a then ⊤ else ⊥) (q122 V a ma)
                                                                              (q139 V a)) q143 :))

namespace Flag

@[simp] theorem cut_const (V : C.Obj) (a ma t) :
    (V.const a ma).cut t = if t ≤ a then ⊤ else ⊥ := rfl

instance : Zero V.Flag := ⟨V.const 0 G.mod_zero⟩
instance : Inhabited V.Flag := ⟨0⟩
theorem legal_zero : Legal (fun V : C.Obj => (0 : V.Flag)) := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_const J) a) (legal_auto 0 J)) (plot_proof fun i => Scale.mod_zero G)

@[simp] theorem const_zero (V : C.Obj) : V.const (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                 have q5 := fun (q1 : ¬Scale.Mod G 0) => Tropic.Step.cmp_z q3 (Scale.v G) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 (@Eq.refl (Hy ℝ) (Tropic.Step.zero q3))
                                                 exact Classical.byContradiction q5)) 0 = 0 := rfl

@[simp] theorem cut_zero (V : C.Obj) (t) :
    (0 : V.Flag).cut t = if t ≤ 0 then ⊤ else ⊥ := rfl

variable {a b : ℝˢ} {ma : G.Mod a} {mb : G.Mod b} {s : Grain G}

theorem on_const (h : a ∈ s) : (V.const a ma).On s :=
  (show (V.const a ma).On (.single a ma) from make_on ..).mono
    (fun _ g => ((Grain.mem_single ma).mp g).symm ▸ h)

theorem on_zero (h : 0 ∈ s) : (0 : V.Flag).On s := on_const h

theorem const_mono (h : a ≤ b) : V.const a ma ≤ V.const b mb := by
  intro t; simp only [cut_const]
  split
  · rw [if_pos (le_trans ‹_› h)]
  · exact bot_le

theorem within_iff (X : V.Flag) (a b)
    (ma : G.Mod a) (mb : G.Mod b) :
    X.Within a b ↔ V.const a ma ≤ X ∧ X ≤ V.const b mb := by
  constructor
  · intro h
    constructor <;> intro t <;> rw [cut_const] <;> split
    · rw [h.low ‹_›]
    · exact bot_le
    · exact le_top
    · rw [h.high (not_le.mp ‹_›)]
  · rintro ⟨l,r⟩
    constructor <;> intro t h
    · simpa [h] using l t
    · simpa [not_le.mpr h] using r t

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
