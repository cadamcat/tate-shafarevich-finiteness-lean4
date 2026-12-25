-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

/-!
# Realification, hot

Core of the hot link. We track all HX lattice comparisons at finite depths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage Tower
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {H : HX G κ} [H.Rolls]
variable {B : G.R} {D : Stage} {M : D.Motion}

section
variable {X Y : H.Obj}

/-- A free bar of given depth and bounded density. -/
def Bar (B : G.R) (X : H.Obj) : Prop := ∃ m, X.Free B m ∧ m ≼ 1

/-- An HX subobject determined at finite depth. -/
def Brief (U : X.Sub) : Prop := ∃ d : G.R, 0 ≤ d ∧ d ≼ 1 ∧ X.rollIm d ≤ U

variable {U V : X.Sub}

theorem Brief.mono (h : Brief U) (e : U ≤ V) : Brief V := by
  obtain ⟨d,hd,sd,k⟩ := h
  exact ⟨d,hd,sd,k.trans e⟩

theorem brief_top : Brief (⊤ : X.Sub) := ⟨0,le_rfl,by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       have q3 := @Scale.instIsStrictOrderedRingR G
                                                       let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                                       have q6 := fun (q1 : @Not (@Grow (Scale.R G) _ _ 2 0 1)) => Tropic.Step.cmp_z _ (Tropic.Step.two q4) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 rfl
                                                       exact Classical.byContradiction q6),le_top⟩

theorem brief_rollIm (X : H.Obj) {d : G.R} (hd : d ≼ 1) : Brief (X.rollIm d) :=
  ⟨max d 0, le_max_right .., by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q3 := max d 0
                                 have q5 := @Scale.instIsStrictOrderedRingR G
                                 let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                 let q11 := Tropic.Step.zero q6
                                 let q12 := Tropic.Op.sub q6 q3 q11
                                 let q13 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => d)) (Tropic.fork q6 3 (fun h => q12) (Tropic.fork q6 4 (fun h =>
                                   Tropic.Op.sub q6 q3 d) fun h => q11)) }
                                 have q14 := Tropic.spot_intro q6 q13 4 (Tropic.Op.sub q6 q3 d) 11 rfl rfl
                                 have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 d)
                                 have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 q11 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 q11)
                                 have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                 have q18 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q11)
                                 have q19 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q6 q13 5 q11 11 rfl rfl) q18
                                 have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q17) (Tropic.Pack.spot (Nat.pow 11 5)) q19
                                 let q24 := Tropic.Step.two q6
                                 have q25 := Tropic.Lin.ofGood _ _ false q3 false _ _ (Tropic.spot_intro q6 q13 5 q11 11 rfl rfl) rfl
                                 have q29 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                   (Nat.pow 11 1)) 1))) 11 rfl rfl
                                 have q46 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                 have q48 := fun (q1 : ¬Grow 2 q3 1) => have q31 := (fun (q23 : ¬Tropic.Cmp q6 q24 q3 q12) => have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) q23 :);
                                   have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 5)) q25 (Tropic.Pack.spot (Nat.pow 11 3)) q26 :); have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q3 _
                                   (Tropic.Lin.rzNeg _ _ _ q16)) _ q27 :); (Tropic.Lin.finish q6 q13 false q3 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q28 0 q29 (Tropic.Step.cmp_z q6 q24 q3 q7 q1) :) :); have q33 := (fun (q22 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q3 d)) =>
                                   Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) (Tropic.Step.cmp_z q6 q24 q3 q7 q1) (Tropic.Op.maxComp q6 d q11 q22) :); have q34 := (Tropic.Step.of_zero _ _ true
                                   (Classical.byContradiction q33) :); have q39 := (fun (q36 : Tropic.Good q6 true true q12) => have q37 := (Tropic.Step.sign_zero _ q12 (Tropic.Op.maxY q6 d q11) q36 :); (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q31) (Tropic.Step.cmp_z q6 q24 q3 q7 q1) q37 :) :); have q41 := (fun (q10 : ¬Tropic.Promo q6 true q12 d) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) q10 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                   (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q14 q34) :); (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 5)))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q35) 0
                                   (@Tropic.checked q6 q13 _ 11 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31)
                                   (Tropic.Step.cmp_z q6 q24 q3 q7 q1) :); have q44 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) hd
                                   (Tropic.Step.cmp_link _ q24 _ _ q42 q43) (Tropic.Mag.rootMark q6 q24) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _ (@Tropic.Mag.plus q6 q13 q24 _ (@Tropic.Mag.weak q6 q13 q24 q24 q3 _
                                   (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) q12 _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q6 q24 q3 q7 q1) (Tropic.Mag.rootMark q6 q24)) _
                                   (@Tropic.Mag.weak q6 q13 q24 q24 q12 _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) d _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) q42 q43 (Tropic.Mag.rootMark q6 q24))) :);
                                   have q47 := (Tropic.Mag.forceOut _ _ _ q24 _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) q1 q9 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :)
                                 exact Classical.byContradiction q48), X.rollIm_anti (le_max_left ..)⟩


theorem Brief.inf (h : Brief U) (k : Brief V) : Brief (U ⊓ V) := by
  obtain ⟨d,hd,sd,u⟩ := h
  obtain ⟨e,he,se,v⟩ := k
  exact ⟨max d e,by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Scale.instIsStrictOrderedRingR G
                     have q3 := Tropic.Op.subRow ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }) (max d e) d
                     have q4 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) 0
                       (Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d) 7 rfl rfl
                     have q5 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) 1 d 7 rfl rfl
                     have q6 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) 2 (max d e) 7 rfl rfl
                     have q7 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q4 _ _ q5 _ _ q6 q3)
                     have q8 := Tropic.Lin.ofZero ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) true (max d e) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q7
                     have q9 := Tropic.Lin.ofGood ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) true (max d e) false d (Tropic.Pack.spot (Nat.pow 7 1)) q5 hd
                     have q10 := Tropic.Op.maxX ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 }) d e
                     have q11 := Tropic.Lin.ofGood ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                       ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h =>
                            Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d)
                            (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => max d e) }) true (max d e) false
                       (Tropic.Op.sub { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } (max d e) d) (Tropic.Pack.spot (Nat.pow 7 0)) q4 q10
                     have q12 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 1)) q9 (Tropic.Pack.spot (Nat.pow 7 0)) q11
                     have q14 := fun (q1 : ¬0 ≤ max d e) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q8 _ q12) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                     exact Classical.byContradiction q14),by (set_option backward.isDefEq.respectTransparency false in
                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q3 := max d e
                                                              have q5 := @Scale.instIsStrictOrderedRingR G
                                                              let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                                                              let q7 := Tropic.Step.one q6
                                                              have q9 := fun (q4 : Tropic.Good q6 false false q7) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q4)
                                                              let q11 := Tropic.Step.two q6
                                                              let q12 := Tropic.Op.sub q6 q3 e
                                                              let q13 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => d)) (Tropic.fork q6 3 (fun h => q12)
                                                                (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 q3 d) fun h => e)) }
                                                              have q14 := Tropic.spot_intro q6 q13 4 (Tropic.Op.sub q6 q3 d) 11 rfl rfl
                                                              have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) (Tropic.Op.subRow q6 q3 d)
                                                              have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 e 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl)
                                                                (Tropic.Op.subRow q6 q3 e)
                                                              have q17 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                              have q20 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q6 q13 5 e 11 rfl rfl) he
                                                              have q49 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                              have q51 := fun (q1 : ¬Grow 2 q3 1) => have q28 := (fun (q23 : Tropic.Cmp q6 q11 q3 e) => have q24 := (Tropic.Step.cmp_link _ _ _ _ q23 (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :);
                                                                have q25 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q13 5 e 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) se q24 (Tropic.Mag.rootMark q6 q11) :);
                                                                have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 e 11 rfl rfl) q23 (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                                                                (Tropic.Mag.rootMark q6 q11) :); have q27 := (Tropic.Mag.forceOut _ _ _ q11 _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) _ _
                                                                (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) q1 q9 _ (Tropic.Mag.plus _ _ _ _ q25 _ q26) (@Tropic.checked q6 q13 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
                                                                have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 5 e 11 rfl rfl) q28 :); have q34 := (fun (q22 : ¬Tropic.Cmp q6 q11 q3 q12) =>
                                                                have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) q22 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                (Nat.pow 11 5)) q29 (Tropic.Pack.spot (Nat.pow 11 3)) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q3 _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q31 :);
                                                                (Tropic.Lin.finish q6 q13 false q3 false (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3)))) q32 0 (@Tropic.checked q6 q13 _ 11 rfl rfl) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :) :); have q36 := (fun
                                                                (q21 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q3 d)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z q6 q11 q3 q7 q1)
                                                                (Tropic.Op.maxComp q6 d e q21) :); have q37 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q36) :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                (Nat.pow 11 5)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q14 q37) :); have q42 := (fun
                                                                (q39 : Tropic.Good q6 true true q12) => have q40 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q6 d e) q39 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34)
                                                                (Tropic.Step.cmp_z q6 q11 q3 q7 q1) q40 :) :); have q44 := (fun (q10 : ¬Tropic.Cmp q6 q11 q12 d) => have q18 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) q10 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 11 2))) q18 :); (Tropic.Lin.finish q6 q13 true q12 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q6 _ 3 q12 11 rfl rfl) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q38) 0 (@Tropic.checked q6 q13 _ 11 rfl rfl) q42 :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q34) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q45 :);
                                                                have q47 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) sd q46 (Tropic.Mag.rootMark q6 q11) :);
                                                                have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.plus q6 q13 q11 _ (@Tropic.Mag.weak q6 q13 q11 q11 q3 _ (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) q12 _
                                                                (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z q6 q11 q3 q7 q1) (Tropic.Mag.rootMark q6 q11)) _
                                                                (@Tropic.Mag.weak q6 q13 q11 q11 q12 _ (Tropic.spot_intro q6 q13 3 q12 11 rfl rfl) d _ (Tropic.spot_intro q6 q13 2 d 11 rfl rfl) (Classical.byContradiction q44) q45
                                                                (Tropic.Mag.rootMark q6 q11))) :); have q50 := (Tropic.Mag.forceOut _ _ _ q11 _ _ (Tropic.spot_intro q6 q13 0 q7 11 rfl rfl) _ _
                                                                (Tropic.spot_intro q6 q13 1 q3 11 rfl rfl) q1 q9 _ q48 q49 :); (Tropic.Mag.finish _ _ q50 :)
                                                              exact Classical.byContradiction q51),le_inf ((X.rollIm_anti (le_max_left ..)).trans u)
    ((X.rollIm_anti (le_max_right ..)).trans v)⟩

theorem Brief.roll (h : Brief U) {d : G.R} (hd : d ≼ 1) : Brief (U.roll d) := by
  rcases le_total d 0 with le|le
  · rwa [U.roll_nonpos le]
  obtain ⟨e,he,se,u⟩ := h
  refine ⟨e+d,by (set_option backward.isDefEq.respectTransparency false in
                  have q2 := @Scale.instIsStrictOrderedRingR G
                  have q3 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => e)
                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => e + d) }) 0 e 7 rfl rfl
                  have q4 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => e)
                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => e + d) }) 1 d 7 rfl rfl
                  have q5 := Tropic.spot_intro ({ K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 })
                    ({ base := 7, env := Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 0 (fun h => e)
                         (Tropic.fork { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q2 } 1 (fun h => d) fun h => e + d) }) 2 (e + d) 7 rfl rfl
                  have q6 := Tropic.Lin.radd _ _ _ _ q3 _ _ q4 _ _ q5 (@Eq.refl (Scale.R G) (e + d))
                  have q7 := Tropic.Lin.ofZero _ _ true (e + d) _ (Tropic.Lin.rzNeg _ _ _ q6)
                  have q8 := Tropic.Lin.ofGood _ _ true (e + d) false _ _ q3 he
                  have q9 := Tropic.Lin.ofGood _ _ true (e + d) false _ _ q4 le
                  have q10 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) q8 (Tropic.Pack.spot (Nat.pow 7 1)) q9
                  have q12 := fun (q1 : ¬0 ≤ e + d) => Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q7 _ q10) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q1
                  exact Classical.byContradiction q12),by (set_option backward.isDefEq.respectTransparency false in
                                                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           have q4 := @Scale.instIsStrictOrderedRingR G
                                                           let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
                                                           let q6 := Tropic.Step.one q5
                                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                           let q10 := Tropic.Step.two q5
                                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => e + d) (Tropic.fork q5 2 (fun h => d) fun h => e) }) 3 e 7 rfl rfl
                                                           have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => e + d) (Tropic.fork q5 2 (fun h => d) fun h => e) }) 2 d 7 rfl rfl
                                                           have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => e + d) (Tropic.fork q5 2 (fun h => d) fun h => e) }) 1
                                                             (e + d) 7 rfl rfl
                                                           have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Scale.R G) (e + d))
                                                           have q15 := Tropic.Lin.ofZero _ _ false (e + d) _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                           have q24 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => e + d) (Tropic.fork q5 2 (fun h => d) fun h => e) }) 0 q6 7 rfl rfl
                                                           have q27 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => e + d) (Tropic.fork q5 2 (fun h => d) fun h => e) }) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                           have q29 := fun (q1 : ¬Grow 2 (e + d) 1) => have q19 := (fun (q16 : Tropic.Cmp q5 q10 (e + d) e) => have q17 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q10 q10 e _ q11 q6 _
                                                             (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) se (@Tropic.Step.cmp_link q5 q10 _ e q16 (@Tropic.Step.cmp_z q5 q10 _ q6 q1)) (@Tropic.Mag.rootMark q5 q10)) _
                                                             (@Tropic.Mag.weak q5 _ q10 q10 _ _ q13 e _ q11 q16 (@Tropic.Step.cmp_z q5 q10 _ q6 q1) (@Tropic.Mag.rootMark q5 q10)) :); have q18 := (Tropic.Mag.forceOut _ _ _ q10 _ _
                                                             (@Tropic.spot_intro q5 _ 0 q6 7 rfl rfl) _ _ q13 q1 q8 _ q17 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q18 :) :); have q22 := (fun (q9 : ¬Tropic.Cmp q5 q10
                                                             (e + d) d) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q19) (Tropic.Pack.spot (Nat.pow 7 2))
                                                             (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q9) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q20) 0
                                                             (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 q10 (e + d) q6 q1) :) :); have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22)
                                                             (Tropic.Step.cmp_z q5 q10 (e + d) q6 q1) :); have q25 := (Tropic.Mag.weak _ _ _ q10 _ _ q12 _ _ q24 hd q23 (Tropic.Mag.rootMark q5 q10) :);
                                                             have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.weak q5 _ q10 q10 _ _ q13 d _ q12 (Classical.byContradiction q22) (Tropic.Step.cmp_z q5 q10 (e + d) q6 q1)
                                                             (Tropic.Mag.rootMark q5 q10)) :); have q28 := (Tropic.Mag.forceOut _ _ _ q10 _ _ q24 _ _ q13 q1 q8 _ q26 q27 :); (Tropic.Mag.finish _ _ q28 :)
                                                           exact Classical.byContradiction q29),?_⟩
  unfold HX.Obj.rollIm
  rw [← HX.Obj.Sub.roll_roll _ he le]
  exact HX.Obj.Sub.roll_mono d u

theorem Brief.preimage (h : Brief U) (f : Y ⟶ₕ X) : Brief (f.preimage U) := by
  obtain ⟨d,hd,sd,u⟩ := h
  refine ⟨d,hd,sd,?_⟩
  intro s x hx
  exact HX.Hom.mem_preimage.mpr (u (f.apply_mem_rollIm hx))

end
/-- Lattice-level realification of free HX bars of a fixed depth.
`read` is the local leak observable to be read by standard part. -/
structure Heat (H : HX G κ) [H.Rolls] (B : G.R)
    (read : ∀ X : H.Obj, X.Sub → X.Sub → G.R) (M : D.Motion) where
  loc (X : H.Obj) : Bar B X → Tower M
  lat {X : H.Obj} (h) : X.Sub → (loc X h).Lat
  map {X Y} (h k) : (X ⟶ₕ Y) → (loc X h ⟶ₜ loc Y k)

  map_id {X} (h) : map h h (HX.Hom.id X) = (loc X h).id
  map_add {X Y} (h k) (f g : X ⟶ₕ Y) :
    map h k (f + g) = map h k f + map h k g
  map_comp {X Y Z} (h k l) (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    map h l (g.comp f) = (map k l g).comp (map h k f)
  inf {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U ⊓ V) = lat h U ⊓ lat h V
  sup {X} (h : Bar B X) {U V} : Brief U → Brief V →
    lat h (U ⊔ V) = lat h U ⊔ lat h V
  roll {X} (h : Bar B X) {U : X.Sub} (d : ℝ) : Brief U → 0 ≤ d →
    lat h (U.roll (G.ofReal d)) = (lat h U).down d
  preimage {X Y} (h k) (f : X ⟶ₕ Y) {V} : Brief V →
    ∀ z, z ∈ lat h (f.preimage V) ↔ z ∈ lat h ⊤ ∧ map h k f z ∈ lat k V
  image {X Y} (h k) (f : X ⟶ₕ Y) {U V} : Brief U → Brief V →
    (lat k (f.image U ⊔ V)).sg = ((lat h U).sg.map (map h k f).toAdd ⊔ (lat k V).sg)
  measure {X} (h : Bar B X) {U V} : Brief U → Brief V →
    HasSt (read X U V) (gap (lat h U) (lat h V))


namespace Heat
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  (P : Heat H B read M)

structure Link (X : H.Obj) (x : Tower M) where
  bar : Bar B X
  iso : P.loc X bar ≅ₜ x

def root (X) (h) : P.Link X (P.loc X h) := ⟨h, .refl _⟩

namespace Link
variable {P} {X Y : H.Obj} {x y : Tower M}
  (l : P.Link X x) (m : P.Link Y y)

def lat (U : X.Sub) : x.Lat := l.iso.lat (P.lat l.bar U)

/-- The HX top lattice. -/
def base : x.Lat := l.lat ⊤

def map (f : X ⟶ₕ Y) : x ⟶ₜ y :=
  m.iso.hom.comp ((P.map l.bar m.bar f).comp l.iso.inv)

/-- Witness that a Tower subobject models a free HX subobject, including its intersections. -/
def Models (R : X.Sub) (r : x.Sub) : Prop :=
  ∀ {U V}, Brief U → Brief V →
    (l.lat (R ⊓ U ⊔ V)).sg = r.sg ⊓ (l.lat U).sg ⊔ (l.lat V).sg

end OAI.NumberTheory.ShaFiniteness.RC.Heat.Link
