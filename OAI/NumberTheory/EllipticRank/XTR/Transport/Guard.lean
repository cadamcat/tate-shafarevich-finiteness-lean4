-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Transport.Forest
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

theorem lowerLeg (h : G ≤ H) {I : NSA.Obj.{0}} [Testable I] {f : I → H.R}
    (leg : Legal f) (m : ∀ i, G.Mod (f i).val) :
    Legal (fun i => G.res (f i).val) := by
  obtain ⟨g,a⟩ := leg.approxRes
  exact legal_of_approx g (by exact fun I_1 => legal_ieval_const g I_1) (fun i => by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 := Scale.R.val (Scale.res G (Scale.R.val (f i)))
                                                                                      have q3 := Tropic.Op.impApp _ _ (@Scale.res_approx G (Scale.R.val (f i))) (m i)
                                                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                      let q6 := Tropic.Step.one q5
                                                                                      have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 (Scale.R.val (f i) - q2)) (@Iff.refl _) q3
                                                                                      let q9 := Tropic.Step.two q5
                                                                                      let q10 := ieval g i - q2
                                                                                      have q11 := Tropic.Op.subRow q5 (ieval g i) (Scale.R.val (f i))
                                                                                      let q12 := Tropic.Step.cost q5 (Scale.v G)
                                                                                      have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                      let q14 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Scale.R.val (f i) - q2) fun h => q6)
                                                                                                                         (Tropic.fork q5 2 (fun h => q10) (Tropic.fork q5 3 (fun h => q2) fun h => ieval g i))) (Tropic.fork q5 7
                                                                                        (Tropic.fork q5 5 (fun h => ieval g i - Scale.R.val (f i)) (Tropic.fork q5 6 (fun h => Scale.R.val (f i)) fun h => q12)) (Tropic.fork q5 8 (fun h =>
                                                                                        Scale.v G) (Tropic.fork q5 9 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v G)))) }
                                                                                      have q15 := Tropic.spot_intro q5 q14 5 (ieval g i - Scale.R.val (f i)) 13 rfl rfl
                                                                                      have q16 := Tropic.spot_intro q5 q14 6 (Scale.R.val (f i)) 13 rfl rfl
                                                                                      have q17 := Tropic.spot_intro q5 q14 4 (ieval g i) 13 rfl rfl
                                                                                      have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q11)
                                                                                      have q19 := Tropic.spot_intro q5 q14 0 (Scale.R.val (f i) - q2) 13 rfl rfl
                                                                                      have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q5 q14 3 q2 13 rfl rfl) _ _ q16 (Tropic.Op.subRow q5 (Scale.R.val (f i)) q2)
                                                                                      have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q20)
                                                                                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 _ q10 _ (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) q2 _
                                                                                        (@Tropic.spot_intro q5 _ 3 q2 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ q2)) _ q21
                                                                                      have q24 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v H) q6 (ieval g i - Scale.R.val (f i))) (@Iff.refl _) (a i)
                                                                                      have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl)
                                                                                      have q29 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q28)
                                                                                      have q30 := Tropic.spot_intro q5 q14 8 (Scale.v G) 13 rfl rfl
                                                                                      have q34 := fun (q32 : Tropic.Good q5 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                                                                                      have q43 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q14 _ (@Tropic.Lin.rscale q5 q14 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) q6 _
                                                                                        (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q14 _ _
                                                                                        (@Tropic.spot_intro q5 q14 10 _ 13 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro q5 q14 9 _ 13 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                                                      have q44 := Tropic.spot_intro q5 q14 10 (Tropic.Op.sub q5 2 (Scale.v G)) 13 rfl rfl
                                                                                      have q45 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v G))) (Tropic.Op.leSub q5 2 (Scale.v G)) (Scale.two_le G)
                                                                                      have q48 := fun (q42 : ¬Tropic.Promo q5 true q6 (Scale.v G)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))
                                                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q30 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q44 q45) :);
                                                                                        (Tropic.Lin.finish q5 q14 true q6 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 1)) 2)))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 1 (@Tropic.checked q5 q14 _ 13 rfl rfl) (Tropic.Step.pos_one q5) :)
                                                                                      have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                                                                      have q50 := Tropic.Step.cmp_link _ q9 _ _ q49 (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                                      have q51 := Tropic.Mag.weak _ _ _ _ _ _ q30 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) h q50 (Tropic.Mag.rootMark q5 (Scale.v H))
                                                                                      have q63 := fun (q1 : ¬AlmostEq (Scale.v G) (ieval g i) q2) => have q26 := (fun (q25 : ¬Tropic.Cmp q5 (Scale.v G) q6 q10) => q1 (@Iff.mpr _ _
                                                                                        (@Iff.refl _) q25) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q56 := (fun
                                                                                        (q23 : Tropic.Cmp q5 q9 q10 (ieval g i - Scale.R.val (f i))) => have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q5 q14 2 q10 13 rfl rfl) _ _ q15 q23 q27 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q40 := (fun (q31 : Tropic.Cmp q5 q9 q12 q6) =>
                                                                                        have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q31 q34
                                                                                        (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _
                                                                                        (Tropic.Mag.plus _ _ _ _ q29 _ q35) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q10 13 rfl rfl) (Classical.byContradiction q26)
                                                                                        (Tropic.Step.cmp_z _ _ _ _ q7) q36 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q24
                                                                                        (Tropic.Step.cmp_link _ _ _ _ q23 q27) _ (Tropic.Mag.plus _ _ _ _ q37 _ q38) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :);
                                                                                        have q41 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ _ q30 (Tropic.Step.cost_ub _ _ q40) q34 (Tropic.Mag.twoMark q5
                                                                                        (Scale.v H)) :); have q52 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q41 _ q51) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                                        (Tropic.spot_intro q5 q14 7 q12 13 rfl rfl) _ q52 (@Tropic.checked q5 q14 _ 13 rfl rfl) :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 q10 13 rfl rfl) (Classical.byContradiction q26)
                                                                                        (Tropic.Step.cmp_z _ _ _ _ q7) q53 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q24
                                                                                        (Tropic.Step.cmp_link _ _ _ _ q23 q27) _ (Tropic.Mag.plus _ _ _ _ q54 _ q38) (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :);
                                                                                        have q60 := (fun (q8 : ¬Tropic.Cmp q5 q9 q10 (Scale.R.val (f i) - q2)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                        (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q56) (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q19 q8) :);
                                                                                        have q58 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q22) _ q57 :); (Tropic.Lin.finish q5 q14 false q10 false (Tropic.Pack.spot
                                                                                        (Nat.pow 13 2)) (@Tropic.spot_intro q5 _ 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 0)))) q58 0
                                                                                        (@Tropic.checked q5 q14 _ 13 rfl rfl) q27 :) :); have q61 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q60) q27 :);
                                                                                        have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q7 q61 _
                                                                                        (@Tropic.Mag.plus q5 q14 _ _ (@Tropic.Mag.weak q5 q14 _ _ q6 _ (Tropic.spot_intro q5 q14 1 q6 13 rfl rfl) q10 _
                                                                                        (Tropic.spot_intro q5 q14 2 q10 13 rfl rfl) (Classical.byContradiction q26) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q5 _)) _
                                                                                        (@Tropic.Mag.weak q5 q14 _ q9 q10 _ (Tropic.spot_intro q5 q14 2 q10 13 rfl rfl) _ _ q19 (Classical.byContradiction q60) q27 (@Tropic.Mag.twoMark q5 _)))
                                                                                        (@Tropic.checked q5 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                                                      exact Classical.byContradiction q63))

/-- Artificial penalty mimicking submodular toll on an inventory. -/
structure Guard {J : NSA.Obj.{0}} {tile : J → V.Sector} (f : v.Forest tile) where
  charge : V.Sector → G.R
  leg : Legal (fun i => charge (f.y i))
  nn {x} (h : x ∈ Set.range f.y) : 0 ≤ charge x
  peak (i) : charge (f.y i) ≤ 1
  root (j) : charge (tile j) = 0
  tight {x} (h : x ∈ Set.range f.y) (small : charge x < 1) : v.Tight x
  compare {x y} (a : x ∈ Set.range f.y) (b : y ∈ Set.range f.y)
    (c : x ⊓ y ∈ Set.range f.y) (d : x ⊔ y ∈ Set.range f.y)
    (sa : charge x < 1) (sb : charge y < 1) :
    charge (x ⊓ y) + charge (x ⊔ y) ≤ charge x + charge y

variable {v} {J : NSA.Obj.{0}} {tile : J → V.Sector}

set_option maxHeartbeats 4000000 in
theorem guard [Testable J] [Nonempty J] (f : v.Forest tile)
    (gap : G < H) (leg : Legal tile) (t : ∀ j, v.Tight (tile j)) :
    Nonempty (Guard v f) := by
  have := f.leg
  have : Nonempty f.I := ⟨(f.root Classical.ofNonempty).choose⟩
  obtain ⟨i,hi⟩ := Legal.exists_min (f := fun i => v.slack (f.y i)) (by (rename_i p4_1 p4_2; exact fun I => plot_fun fun J_1 r x a => (Plot.app (v.legal_slack J_1) (Plot.app (p4_2 J_1) a :) :)))
  obtain ⟨j,hj⟩ := Legal.exists_max (f := fun j => v.slack (tile j)) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (v.legal_slack J_1) (Plot.app (leg J_1) a))
  let u := max (H.res H.v⁻¹) (max (v.slack (tile j)) (-v.slack (f.y i)))
  let η := u.sqrt
  have p : 0 < η ∧ G.Tiny η.val ∧ v.slack (tile j) ≤ η^2 ∧ -(η^2) ≤ v.slack (f.y i) := by
    have h : 0 < u ∧ G.Tiny u.val ∧ v.slack (tile j) ≤ u ∧ -u ≤ v.slack (f.y i) := by
      unfold u
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := (Scale.v H)⁻¹
       let q3 := v.slack (tile j)
       let q4 := v.slack (f.y i)
       let q5 := max q3 (-q4)
       let q6 := max (Scale.res H q2) q5
       let q7 := Scale.R.val q6
       let q8 := -q6
       have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
       let q12 := Tropic.Step.one q11
       let q13 := Scale.R.val (Scale.res H q2)
       let q14 := q2 - q13
       let q15 := max q13 (Scale.R.val q5)
       let q16 := Tropic.Op.sub q11 q15 q13
       let q17 := -q7
       let q18 := Tropic.Step.zero q11
       let q19 := Scale.R.val q3
       let q20 := max q19 (Scale.R.val (-q4))
       let q21 := Tropic.Op.sub q11 q19 q15
       let q22 := Scale.R.val q4
       let q23 := Tropic.Op.sub q11 q17 q22
       let q24 := @min (NSA.Obj.El (fixed ℝ)) _ q22 (@Scale.R.val H 0)
       let q25 := Tropic.Op.sub q11 q18 q24
       let q26 := Tropic.Op.sub q11 q22 q24
       have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q28 : (Tropic.Basis q11) := { base := 19, env := Tropic.fork q11 11 (Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q14) (Tropic.fork q11 1 (fun h => q12) fun h => Tropic.Step.cost q11 (Scale.v H)))
                                           (Tropic.fork q11 3 (fun h => Scale.v H) (Tropic.fork q11 4 (fun h => q2) fun h => q13))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q16) (Tropic.fork q11 7 (fun h => q15) fun h => q17))
                                           (Tropic.fork q11 9 (fun h => q18) (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 q20 q19) fun h => q19)))) (Tropic.fork q11 17 (Tropic.fork q11 14 (Tropic.fork q11 12 (fun h => q20)
         (Tropic.fork q11 13 (fun h => Tropic.Op.sub q11 q15 q20) fun h => q21)) (Tropic.fork q11 15 (fun h => -q22) (Tropic.fork q11 16 (fun h => q22) fun h => Tropic.Op.sub q11 q20 (-q22)))) (Tropic.fork q11 20 (Tropic.fork q11 18
         (fun h => q23) (Tropic.fork q11 19 (fun h => q25) fun h => q24)) (Tropic.fork q11 21 (fun h => q26) (Tropic.fork q11 22 (fun h => 2) fun h => Tropic.Op.sub q11 2 (Scale.v H))))) }
       have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl)
       have q30 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v H) _ q29) 2
       have q31 := Tropic.spot_intro q11 q28 3 (Scale.v H) 19 rfl rfl
       have q32 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q12 q24) (@Iff.refl _) (@Band.sl_nn H κ₂ E G V v.toBand (f.y i))
       have q33 := Tropic.Mag.strong _ _ (Scale.v H) _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) gap) (Tropic.Step.cmp_z _ _ _ _ q32)
       have q34 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) (Scale.v H) q12) (Iff.refl (¬Grow (Scale.v G) (Scale.v H) 1)) gap
       have q35 := Tropic.Mag.ofInv _ _ _ _ q31 _ _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q34)
       have q36 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q35)
       have q37 := Tropic.Mag.plus _ _ _ _ q30 _ (Tropic.Mag.plus _ _ _ _ q33 _ q36)
       have q38 := Tropic.checked q11 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2)
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
         (Nat.pow 19 4))))))) 19 rfl rfl
       have q40 := fun (q9 : ¬Tropic.Cmp q11 (Scale.v H) q2 q12) => have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) q9
         (Tropic.Step.cmp_z _ _ _ _ q32) _ q37 q38 :); (Tropic.Mag.finish _ _ q39 :)
       have q41 := Tropic.Op.impApp _ _ (@Scale.res_approx H q2) (Classical.byContradiction q40)
       have q42 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v H) q12 q14) (@Iff.refl _) q41
       let q46 := Tropic.Step.two q11
       have q49 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q23 _ (@Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q17 _
         (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) (@Tropic.Op.subRow q11 q17 q22)))
       have q53 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q17 _ (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q18 _
         (@Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.negRow q11 q15)))
       have q54 := Tropic.Lin.ofGood _ _ false q15 true _ _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) rfl
       have q58 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q16 _ (@Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q13)))
       have q60 := Tropic.Lin.ofGood _ _ true q13 false _ _ (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) (Tropic.Op.maxX q11 q13 q20)
       have q67 := fun (q65 : Tropic.Good q11 false false q2) => Tropic.Step.cmp_z _ _ _ _ q34 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 _ q2 rfl _ _) q65)
       have q73 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q18 _
         (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.negRow q11 q22))) _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q20 _
         (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) (@Tropic.Op.subRow q11 q20 _))
       have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl)
         (@Tropic.Op.subRow q11 q15 q20)) _ (@Tropic.Lin.rzPlus q11 q28 _ (@Tropic.Lin.radd q11 q28 q17 _ (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q18 _
         (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.negRow q11 q15)) _ (@Tropic.Lin.radd q11 q28 q23 _ (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q17 _
         (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) (@Tropic.Op.subRow q11 q17 q22)))
       have q75 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q73 _ q74)
       have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 10 _ 19 rfl rfl) q19 _ (@Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl)
         (@Tropic.Op.subRow q11 q20 q19)) _ (@Tropic.Lin.rzPlus q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q20)) _ (@Tropic.Lin.radd q11 q28 q21 _ (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q19 _
         (@Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) (@Tropic.Op.subRow q11 q19 q15)))
       have q80 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q29) 2
       have q83 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q20))) _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q21 _ (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q19 _ (@Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) (@Tropic.Op.subRow q11 q19 q15)))
       have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 10 _ 19 rfl rfl) q19 _ (@Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) q20 _
         (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) (@Tropic.Op.subRow q11 q20 q19))) _ q83
       have q85 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q11 q28 10 _ 19 rfl rfl) (@Tropic.Op.maxX q11 q19 _)
       have q86 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) (Tropic.Op.maxY q11 q13 q20)
       have q87 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) q85 (Tropic.Pack.spot (Nat.pow 19 13)) q86
       have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q84) _ q87
       have q90 := fun (q82 : ¬Tropic.Good q11 true true q21) => Tropic.Lin.finish q11 q28 true q21 true (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 13)))) q88 0
         (@Tropic.checked q11 q28 _ 19 rfl rfl) q82
       have q91 := @Iff.mpr (q19 ≤ q7) (Tropic.Good q11 true true q21) (Tropic.Op.leSub q11 q19 q15) (Classical.byContradiction q90)
       have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q18 _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl)
         (@Tropic.Op.negRow q11 q22)) _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q20 _
         (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) (@Tropic.Op.subRow q11 q20 _)))
       have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q17 _ (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q18 _
         (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.negRow q11 q15))) _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q23 _ (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q22 _
         (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q17 _ (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) (@Tropic.Op.subRow q11 q17 q22)))
       have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q20 _ (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q20))) _ q94
       have q96 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q93 _ q95)
       have q97 := Tropic.Lin.ofGood _ _ true q23 false _ _ (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) (@Tropic.Op.maxY q11 q19 _)
       have q98 := Tropic.Lin.ofGood _ _ true q23 false _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) (Tropic.Op.maxY q11 q13 q20)
       have q99 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 17)) q97 (Tropic.Pack.spot (Nat.pow 19 13)) q98
       have q101 := fun (q92 : ¬Tropic.Good q11 true true q23) => Tropic.Lin.finish q11 q28 true q23 true (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot
         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 8)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q99) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q92
       have q102 := @Iff.mpr (Scale.R.val q8 ≤ q22) (Tropic.Good q11 true true q23) (Tropic.Op.leSub q11 q17 q22) (Classical.byContradiction q101)
       have q103 := And.intro (Iff.mpr (@RTrop.le H q3 q6) q91) (Iff.mpr (@RTrop.le H q8 q4) q102)
       have q110 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q14 _ (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q2 _
         (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) (@Tropic.Op.subRow q11 q2 q13)))
       have q117 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ q29)
       have q118 := Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.plus q11 q28 _ _ (@Tropic.Mag.marked q11 q28 _ _ _ (@Tropic.spot_intro q11 q28 2 _ 19 rfl rfl) (@Tropic.Mag.rootMark q11 _)) _ (@Tropic.Mag.weak q11 q28 _ q46 _ _ q31 _ _
         (@Tropic.spot_intro q11 q28 2 _ 19 rfl rfl) (@Tropic.Step.cost_lb q11 _) (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.twoMark q11 _)))
       have q142 := Tropic.Lin.ofZero _ _ false q15 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q21 _ (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q19 _
         (@Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) (@Tropic.Op.subRow q11 q19 q15)))
       have q144 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v G) q12 q19) (@Iff.refl _) (And.right (And.right (t j)))
       have q174 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q20 _
         (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) (@Tropic.Op.subRow q11 q20 _))) _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q20 _
         (@Tropic.spot_intro q11 q28 12 q20 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q20)))
       have q175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 15 _ 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q18 _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl)
         (@Tropic.Op.negRow q11 q22)) _ q174
       have q176 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q18)
       have q177 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) q176
       have q178 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q175) (Tropic.Pack.spot (Nat.pow 19 9)) q177
       have q180 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) (Tropic.Op.maxY q11 q13 q20)
       have q182 := Tropic.Lin.ofGood _ _ true q22 false _ _ (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) (@Tropic.Op.maxY q11 q19 _)
       have q185 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q28 21 q26 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) (Tropic.Op.subRow q11 q22 q24)
       have q186 := Tropic.Lin.rzPlus _ _ _ q185 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q25 _ (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) q24 _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q18 _
         (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.subRow q11 q18 q24)))
       have q187 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
       have q188 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) q187
       have q189 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q186) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q188
       have q192 := Tropic.Lin.ofZero _ _ false q24 _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q25 _ (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) q24 _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q18 _
         (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) (@Tropic.Op.subRow q11 q18 q24)))
       have q193 := Tropic.Lin.ofGood _ _ false q24 true _ _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) rfl
       have q225 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q28 _ q15 _ q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q54
       have q241 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q28 _ (@Tropic.Lin.radd q11 q28 q16 _ (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q13))) _ q94
       have q242 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q11 q28 9 q18 19 rfl rfl) q187
       have q243 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q241) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q242
       have q290 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q11 q28 _ (@Tropic.Lin.rscale q11 q28 _ _ (@Tropic.spot_intro q11 q28 22 _ 19 rfl rfl) q12 _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) 1 2
         (@Tropic.Op.castRow q11 2)) _ (@Tropic.Lin.radd q11 q28 _ _ (@Tropic.spot_intro q11 q28 23 _ 19 rfl rfl) _ _ q31 _ _ (@Tropic.spot_intro q11 q28 22 _ 19 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
       have q292 := Tropic.spot_intro q11 q28 23 (Tropic.Op.sub q11 2 (Scale.v H)) 19 rfl rfl
       have q293 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 2 (Scale.v H))) (Tropic.Op.leSub q11 2 (Scale.v H)) (Scale.two_le H)
       have q296 := fun (q289 : Tropic.Good q11 true true q2) => have q291 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q31 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 _ q2 rfl _ _) q289) :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 3))) q291 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q292 q293) :);
         (Tropic.Lin.finish q11 q28 true q12 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 22)) 1)
            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 23)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 19 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 23))))) (Tropic.Lin.plus _ _ _ _ _ q290 _ q294) 1 (@Tropic.checked q11 q28 _ 19 rfl rfl)
            (Tropic.Step.pos_one q11) :)
       have q300 := Tropic.spot_intro q11 q28 2 (Tropic.Step.cost q11 (Scale.v H)) 19 rfl rfl
       have q301 := Tropic.Mag.marked _ _ _ _ _ q300 (Tropic.Mag.rootMark q11 (Scale.v H))
       have q302 := Tropic.Mag.weak _ _ _ q46 _ _ q31 _ _ q300 (Tropic.Step.cost_lb q11 (Scale.v H)) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q11 (Scale.v H))
       have q304 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ q35
       have q307 := Tropic.checked q11 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
       have q309 := fun (q1 : ¬(0 < q6 ∧ Scale.Tiny G q7 ∧ q3 ≤ q6 ∧ q8 ≤ q4)) => have q284 := (fun (q44 : Tropic.Promo q11 true q2 q13) => have q63 := (fun (q57 : ¬Tropic.Promo q11 true q13 q15) =>
         have q59 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q57 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q59 (Tropic.Pack.spot
         (Nat.pow 19 6)) q60 :); (Tropic.Lin.finish q11 q28 true q13 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 6))))
         (Tropic.Lin.plus _ _ _ _ _ q58 _ q61) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q44) :) :); have q64 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q63) :);
         have q68 := (Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q44) q67 :); have q70 := (fun (q52 : ¬Tropic.Cmp q11 q46 q15 q17) => have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) q52 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q54 (Tropic.Pack.spot (Nat.pow 19 8)) q55 :); (Tropic.Lin.finish q11 q28 false q15 true
         (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 0
         (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :); have q105 := (Iff.mpr
         (@RTrop.lt H 0 q6) (@Iff.mpr _ _ (@Tropic.Op.ltNot q11 q18 q15) (@Tropic.Step.promo_sign q11 q13 q15 _ (Classical.byContradiction q63))) :); have q106 := (fun (q81 : ¬Tropic.Cmp q11 (Scale.v G) q12 q15) => have q104 := (@And.intro
         (Scale.Tiny G q7) _ (@Iff.mpr _ _ (@Iff.refl _) q81) q103 :); (q1 (And.intro q105 q104) :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl)
         (Classical.byContradiction q106) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q11 (Scale.v G)) :); have q121 := (fun (q108 : ¬Tropic.Cmp q11 q46 q13 q2) => have q111 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) q108 :); have q115 := (fun (q109 : ¬Tropic.Cmp q11 q46 q13 q14) => have q112 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) q109 :);
         have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q111 (Tropic.Pack.spot (Nat.pow 19 0)) q112 :); (Tropic.Lin.finish q11 q28 false q13 true (Tropic.Pack.spot (Nat.pow 19 5))
         (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q110 _ q113) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q68 :) :);
         have q116 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115) q68 :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v H) _ q35) _ (@Tropic.Mag.plus q11 q28 _ _
         (@Tropic.Mag.strong q11 q28 _ q46 q2 _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q108 q67) _ (@Tropic.Mag.weak q11 q28 _ q46 q13 _
         (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q14 _ (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) (Classical.byContradiction q115) q68 (@Tropic.Mag.twoMark q11 _))) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) q42 q116 _ (Tropic.Mag.plus _ _ _ _ q118 _ q119) (@Tropic.checked q11 q28 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :);
         have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) (Classical.byContradiction q121) q68 (Tropic.Mag.twoMark q11 (Scale.v G)) :); have q127 := (fun
         (q79 : Tropic.Cmp q11 q46 q15 q13) => have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q79 (Tropic.Step.cmp_link _ q46 _ _ q64 q68)
         (Tropic.Mag.twoMark q11 (Scale.v G)) :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q28 _ _ (Tropic.Mag.negUnit _ _ _ q35)) _ (Tropic.Mag.plus _ _ _ _ q122 _ q123) :); have q125 := (Tropic.Mag.plus _ _ _ _
         (Tropic.Mag.plus _ _ _ _ q80 _ q107) _ q124 :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) _ _ q31 q34 (Tropic.Step.cmp_z _ _ _ _ q32) _ q125
         (@Tropic.checked q11 q28 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :) :); have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q127 :); have q132 := (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q63) :); have q134 := (fun (q78 : Tropic.Good q11 false false q16) => have q129 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) (Tropic.Step.of_zero _ _ true q78) :);
         have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q11 q28 _ q15 _ (@Tropic.Lin.radd q11 q28 q16 _ (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl)
         (@Tropic.Op.subRow q11 q15 q13))) _ q130 :); (Tropic.Lin.finish q11 q28 true q15 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 6))))) q131 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q132 :) :); have q135 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q15 q20) true (Tropic.Op.maxComp q11 q13 q20 q134) :);
         have q136 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q135 :); have q147 := (fun (q143 : Tropic.Cmp q11 q46 q15 q19) => have q145 := (Tropic.Step.cmp_link _ _ _ _ q143
         (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :); have q146 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) q144 q145 _
         (@Tropic.Mag.plus q11 q28 _ _ q107 _ (@Tropic.Mag.weak q11 q28 _ q46 q15 _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q19 _ (Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) q143 (Tropic.Step.cmp_link _ q46 _ _ q64 q68)
         (Tropic.Mag.twoMark q11 (Scale.v G)))) (@Tropic.checked q11 q28 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q146 :) :); have q148 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q28 11 q19 19 rfl rfl) q147 :);
         have q152 := (fun (q141 : ¬Tropic.Cmp q11 q46 q15 q21) => have q149 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) q141 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 11))) q148 (Tropic.Pack.spot (Nat.pow 19 14)) q149 :); (Tropic.Lin.finish q11 q28 false q15 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Lin.plus _ _ _ _ _ q142 _ q150) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :) :); have q155 := (fun
         (q140 : Tropic.Good q11 true false q21) => have q153 := (Tropic.Step.sign_zero _ _ q140 (Classical.byContradiction q90) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152)
         (Tropic.Step.cmp_link _ q46 _ _ q64 q68) q153 :) :); have q157 := (fun (q76 : ¬Tropic.Cmp q11 q46 q21 (Tropic.Op.sub q11 q20 q19)) => have q137 := (Tropic.Lin.ofSmall _ _ true _ true _ _
         (@Tropic.spot_intro q11 q28 10 _ 19 rfl rfl) q76 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q136 :);
         have q139 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q77) _ q138 :); (Tropic.Lin.finish q11 q28 true q21 false (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.spot_intro q11 q28 14 q21 19 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot
         (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) q139 0
         (@Tropic.checked q11 q28 _ 19 rfl rfl) q155 :) :); have q158 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q152) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :); have q159 := (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q157) q158 :); have q160 := (Tropic.Step.of_zero _ (Tropic.Op.sub q11 q20 (-q22)) true (Tropic.Op.maxComp q11 q19 (-q22) q159) :); have q161 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
         (@Tropic.spot_intro q11 q28 17 _ 19 rfl rfl) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))
         (@Tropic.Lin.ofGood q11 q28 _ q23 _ _ _ (@Tropic.spot_intro q11 q28 13 _ 19 rfl rfl) q135) :); have q164 := (fun (q72 : ¬Tropic.Good q11 true false q23) => Tropic.Lin.finish q11 q28 true q23 false (Tropic.Pack.spot (Nat.pow 19 18))
         (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 16)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))))
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot
         (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))))
         (Tropic.Lin.plus _ _ _ _ _ q75 _ q162) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q72 :); have q165 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q164) (Classical.byContradiction q101) :); have q166 := (fun
         (q51 : Tropic.Cmp q11 q46 q17 q23) => Tropic.Step.cmp_link _ _ _ _ q51 q71 q165 :); have q167 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q166 :); have q170 := (fun
         (q48 : ¬Tropic.Cmp q11 q46 q17 q22) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q48 :); have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q50
         (Tropic.Pack.spot (Nat.pow 19 18)) q167 :); (Tropic.Lin.finish q11 q28 false q17 false (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q11 q28 8 q17 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot
         (Nat.pow 19 18)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q168) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q71 :) :); have q171 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) q71 :); have q222 := (fun
         (q220 : Tropic.Cmp q11 q46 q15 q23) => Tropic.Step.cmp_link _ _ _ _ q220 (Tropic.Step.cmp_link _ q46 _ _ q64 q68) q165 :); have q223 := (Tropic.Lin.ofSmall _ _ false _ false _ _
         (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q222 :); have q227 := (fun (q218 : ¬Tropic.Cmp q11 q46 q15 q22) => have q219 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q218 :);
         have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q219 (Tropic.Pack.spot (Nat.pow 19 18)) q223 :); (Tropic.Lin.finish q11 q28 false q15 true (Tropic.Pack.spot (Nat.pow 19 7))
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 18)))) (Tropic.Lin.plus _ _ _ _ _ q225 _ q224) 0
         (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) :) :); have q228 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl)
         (Classical.byContradiction q227) (Tropic.Step.cmp_link _ q46 _ _ q64 q68) (Tropic.Mag.twoMark q11 (Scale.v G)) :); have q231 := (fun (q47 : Tropic.Cmp q11 q46 q22 q24) => have q197 := (fun
         (q191 : ¬Tropic.Good q11 false false q26) => have q194 := (Tropic.Lin.ofGood _ _ false q24 false _ _ (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) (Tropic.Op.minComp q11 q22 q18 q191) :); have q195 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q193 (Tropic.Pack.spot (Nat.pow 19 19)) q194 :); (Tropic.Lin.finish q11 q28 false q24 true (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl)
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q195) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q47 q171) :) :);
         have q198 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q197) :); have q199 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q11 q28 21 q26 19 rfl rfl) q198 :); have q206 := (fun
         (q201 : Tropic.Good q11 true true q25) => have q202 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.minY q11 q22 q18) q201 :); have q203 := (Tropic.Lin.ofGood _ _ false q24 false _ _
         (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) q202 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q193 (Tropic.Pack.spot (Nat.pow 19 19)) q203 :);
         (Tropic.Lin.finish q11 q28 false q24 true (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19))
         (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 19))))
         (Tropic.Lin.plus _ _ _ _ _ q192 _ q204) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q47 q171) :) :); have q208 := (fun (q184 : ¬Tropic.Promo q11 false q25 q22) =>
         have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q184 :); have q200 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q190 (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 21))) q199 :); (Tropic.Lin.finish q11 q28 true q25 true (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21))))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q200) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q206 :) :); have q209 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q208) :);
         have q211 := (fun (q173 : Tropic.Good q11 true true q15) => have q179 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) q173 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 7))) q179 (Tropic.Pack.spot (Nat.pow 19 13)) q180 :); have q183 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 17)) q182 _ q181 :); (Tropic.Lin.finish q11 q28 true q22 false
         (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot
         (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 15)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 7))))))) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.spot (Nat.pow 19 13)))))
         (Tropic.Lin.plus _ _ _ _ _ q178 _ q183) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q209 :) :); have q212 := (@Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) q7) (¬Tropic.Good q11 true true q15)
         (Tropic.Op.ltNot q11 q18 q15) q211 :); have q215 := (fun (q172 : ¬Tropic.Cmp q11 (Scale.v G) q12 q15) => have q213 := (@And.intro (Scale.Tiny G q7) _ (@Iff.mpr _ _ (@Iff.refl _) q172) q103 :); (q1 (And.intro (Iff.mpr
         (@RTrop.lt H 0 q6) q212) q213) :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Classical.byContradiction q215)
         (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q11 (Scale.v G)) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q47 q171
         (Tropic.Mag.twoMark q11 (Scale.v G)) :); have q229 := (Tropic.Mag.plus _ _ _ _ q216 _ (Tropic.Mag.plus _ _ _ _ q217 _ q228) :); have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) _ _
         (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) q32 (Tropic.Step.cmp_link _ _ _ _ q47 q171) _ q229 (@Tropic.checked q11 q28 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q230 :) :); have q232 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q231 :); have q237 := (fun (q45 : ¬Tropic.Cmp q11 q46 q22 q26) => have q233 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q28 21 q26 19 rfl rfl) q45 :);
         have q234 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) q232 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 21))) q233 :); have q235 := (Tropic.Lin.plus _ _ _ _ _
         (@Tropic.Lin.ofZero q11 q28 _ q22 _ (@Tropic.Lin.radd q11 q28 q26 _ (@Tropic.spot_intro q11 q28 21 q26 19 rfl rfl) q24 _ (@Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q22 _ (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl)
         (@Tropic.Op.subRow q11 q22 q24))) _ q234 :); (Tropic.Lin.finish q11 q28 false q22 true (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 21))))) q235 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q171 :) :); have q247 := (fun (q245 : ¬Tropic.Good q11 true false q13) => Tropic.Step.promo_sign _ _ _ _ q44 (Tropic.Step.sign_cover _ _ q245) :);
         have q249 := (fun (q244 : Tropic.Promo q11 false q16 q13) => Tropic.Step.promo_sign _ _ _ _ q244 (Classical.byContradiction q247) :); have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q249 :); have q254 := (fun (q252 : Tropic.Promo q11 false q16 q23) => Tropic.Step.cmp_link _ q46 _ _ (Tropic.Step.promo_cmp _ _ _ _ q252) q134 q165 :);
         have q255 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q28 18 q23 19 rfl rfl) q254 :); have q263 := (fun (q258 : Tropic.Good q11 true true q16) => have q259 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
         (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) q258 :); have q260 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q259 :);
         have q261 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q28 _ q15 _ (@Tropic.Lin.radd q11 q28 q16 _ (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) q13 _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q15 _
         (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (@Tropic.Op.subRow q11 q15 q13))) _ q260 :); (Tropic.Lin.finish q11 q28 true q15 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q11 q28 7 q15 19 rfl rfl) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) q261 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q132 :) :); have q265 := (fun (q240 : ¬Tropic.Promo q11 false q16 q22) => have q251 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q240 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 16)) q251 (Tropic.Pack.spot (Nat.pow 19 18)) q255 :); have q257 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.spot (Nat.pow 19 5)) q250 _ q256 :); (Tropic.Lin.finish q11 q28 true q16 true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q11 q28 6 q16 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18))
         (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 18))))) (Tropic.Lin.plus _ _ _ _ _ q243 _ q257) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q263 :) :); have q266 := (Tropic.Step.promo_sign _ _ _ _
         (Classical.byContradiction q265) :); have q268 := (fun (q239 : Tropic.Promo q11 true q26 q22) => Tropic.Step.promo_sign _ _ _ _ q239 (Tropic.Step.sign_cover _ _ q266) :); have q269 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
         (Tropic.spot_intro q11 q28 16 q22 19 rfl rfl) q268 :); have q271 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q237) q171 :); have q272 := (Tropic.Lin.ofGood _ _ false q24 false _ _
         (Tropic.spot_intro q11 q28 19 q25 19 rfl rfl) (Tropic.Op.minComp q11 q22 q18 q271) :); have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q193 (Tropic.Pack.spot (Nat.pow 19 19)) q272 :);
         have q275 := (fun (q270 : ¬Tropic.Good q11 false false q24) => Tropic.Lin.finish q11 q28 false q24 true (Tropic.Pack.spot (Nat.pow 19 20)) (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 19)) (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 19)))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q273) 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q270 :); have q276 := (Tropic.Step.of_zero q11 q24 false (Classical.byContradiction q275) :);
         have q277 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q11 q28 20 q24 19 rfl rfl) q276 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q269 (Tropic.Pack.spot
         (Nat.pow 19 20)) q277 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q28 _ q26 _ (@Tropic.Lin.rzNeg q11 q28 _ q185)) _ q278 :); have q281 := (fun (q238 : ¬Tropic.Good q11 true true q26) =>
         Tropic.Lin.finish q11 q28 true q26 true (Tropic.Pack.spot (Nat.pow 19 21)) (Tropic.spot_intro q11 q28 21 q26 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 21))
         (Tropic.Pack.spot (Nat.pow 19 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.spot (Nat.pow 19 20)))) q279 0
         (@Tropic.checked q11 q28 _ 19 rfl rfl) q238 :); have q282 := (Tropic.Step.sign_zero _ q26 (Tropic.Op.minX q11 q22 q18) (Classical.byContradiction q281) :); (Tropic.Step.cmp_link _ _ _ _
         (Classical.byContradiction q237) q171 q282 :) :); have q285 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q284 :); have q298 := (fun (q43 : ¬Tropic.Promo q11 true q2 q14) =>
         have q286 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) q43 :); have q287 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q285 (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 19 0))) q286 :); have q288 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q28 _ q2 _ (@Tropic.Lin.radd q11 q28 q14 _ (@Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) q13 _
         (@Tropic.spot_intro q11 q28 5 q13 19 rfl rfl) q2 _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) (@Tropic.Op.subRow q11 q2 q13))) _ q287 :); (Tropic.Lin.finish q11 q28 true q2 true (Tropic.Pack.spot (Nat.pow 19 4))
         (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))))) q288 0 (@Tropic.checked q11 q28 _ 19 rfl rfl) q296 :) :); have q299 := (Tropic.Step.promo_cmp _ _ _ _
         (Classical.byContradiction q298) :); have q303 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q11 q28 4 q2 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) q299 q67 (Tropic.Mag.twoMark q11 (Scale.v H)) :);
         have q305 := (Tropic.Mag.plus _ _ _ _ q302 _ (Tropic.Mag.plus _ _ _ _ q304 _ q303) :); have q306 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q117 _ q301) _ q305 :); have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q11 q28 0 q14 19 rfl rfl) _ _ (Tropic.spot_intro q11 q28 1 q12 19 rfl rfl) q42 (Tropic.Step.cmp_link _ q46 _ _ q299 q67) _ q306 q307 :); (Tropic.Mag.finish _ _ q308 :)
       exact Classical.byContradiction q309)
    have s : 0 ≤ η ∧ η ^ 2 = max u 0 := u.sqrt_props
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := v.slack (tile j)
     let q3 := η ^ 2
     let q4 := v.slack (f.y i)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     have q7 := Tropic.Op.subRow q6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) (Scale.R.val u)
     let q8 := Tropic.Step.zero q6
     let q9 := Scale.R.val η ^ 2
     let q10 := Tropic.Step.one q6
     let q11 := Scale.R.val q2
     let q12 := Tropic.Op.sub q6 q11 q9
     let q13 := Scale.R.val q4
     let q14 := Tropic.Op.sub q6 (-Scale.R.val q3) q13
     let q15 := @Tropic.Basis.mk q6 (nat_lit 23) (@Tropic.fork q6 (nat_lit 7) (@Tropic.fork q6 (nat_lit 3) (@Tropic.fork q6 (nat_lit 1) (@Tropic.fork q6 (nat_lit 0) (fun (x42 : ℕ) => @Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _
       (Scale.R.val u) (@Scale.R.val H 0)) (Scale.R.val u)) (fun h => Scale.R.val u)) (@Tropic.fork q6 (nat_lit 2) (fun (x42 : ℕ) => @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) (fun (x42 : ℕ) => @Tropic.Op.sub q6 (@max
       (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) q8))) (@Tropic.fork q6 (nat_lit 5) (@Tropic.fork q6 (nat_lit 4) (fun h => q8) (fun (x42 : ℕ) => @Tropic.Op.sub q6 q9 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u)
       (@Scale.R.val H 0)))) (Tropic.fork q6 6 (fun h => q9) fun h => q10))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Scale.R.val η) fun h => q12) (Tropic.fork q6 10 (fun h => q11) fun h => Tropic.Op.sub q6 q11
       (Scale.R.val u))) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => -Scale.R.val q3) fun h => q14) (Tropic.fork q6 14 (fun h => q13) (Tropic.fork q6 15 (fun h => -Scale.R.val u) fun h => Tropic.Op.sub q6 (-Scale.R.val u) q13)))))
     have q16 := Tropic.spot_intro q6 q15 0 (@Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) (Scale.R.val u)) 23 rfl rfl
     have q17 := Tropic.spot_intro q6 q15 1 (Scale.R.val u) 23 rfl rfl
     have q18 := Tropic.spot_intro q6 q15 2 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) 23 rfl rfl
     have q19 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q7)
     have q20 := Tropic.Op.subRow q6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) q8
     have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q15 3 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q8 23 rfl rfl) _ _ q18 q20
     have q22 := Tropic.Lin.ofZero _ _ true (Scale.R.val u) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q21)
     have q23 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q8)
     have q24 := Tropic.Lin.ofGood _ _ _ (Scale.R.val u) _ _ _ (Tropic.spot_intro q6 q15 4 q8 23 rfl rfl) q23
     have q25 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q24
     let q27 := Tropic.Step.two q6
     have q28 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q6 q15 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q7) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 23 rfl rfl) _ _ q18 q9 _
       (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 _)))
     have q32 := fun (q30 : Tropic.Good q6 false false (Scale.R.val u)) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (Scale.R.val u)) (¬Tropic.Good q6 true true (Scale.R.val u)) (Tropic.Op.ltNot q6 q8 (Scale.R.val u))
       (Iff.mp (@RTrop.lt H 0 u) (@And.left _ _ h)) (Tropic.Step.of_zero q6 (Scale.R.val u) true q30)
     have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q15 7 q10 23 rfl rfl)
     have q34 := Tropic.spot_intro q6 q15 8 (Scale.R.val η) 23 rfl rfl
     have q38 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 5 _ 23 rfl rfl) _ _ q18 q9 _ (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 _)))
     have q41 := Tropic.Op.eqSub q6 q9 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0))
     have q42 := @Iff.mp (Scale.R.val q3 = Scale.R.val (max u 0)) (@Tropic.Good q6 false false (@Tropic.Op.sub q6 q9 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)))) q41 (@Iff.mp _ _ (@RTrop.eq H q3 _)
       (@And.right _ _ s))
     have q43 := Tropic.Lin.ofGood _ _ _ (Scale.R.val u) _ _ _ (@Tropic.spot_intro q6 q15 5 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q42)
     have q44 := Tropic.Lin.ofGood _ _ true (Scale.R.val u) false _ _ q16 (Tropic.Op.maxX q6 (Scale.R.val u) q8)
     have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q44 (Tropic.Pack.spot (Nat.pow 23 5)) q43
     have q47 := fun (q37 : ¬Tropic.Cmp q6 q27 (Scale.R.val u) q9) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) q37 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true
       (Scale.R.val u) _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q39 :); (Tropic.Lin.finish q6 q15 true (Scale.R.val u) true (Tropic.Pack.spot (Nat.pow 23 1)) q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                                                                                              (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q45) 0
                                                                                              (@Tropic.checked q6 q15 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q8 (Scale.R.val u)) (Iff.mp (@RTrop.lt H 0 u) (@And.left _ _ h))) :)
     have q48 := Tropic.Step.pow_zero_link q6 (Scale.R.val η) q9 1 rfl
     have q49 := @Iff.mp _ (Tropic.Good q6 true false (Scale.R.val η)) (@RTrop.le H 0 η) (And.left s)
     have q52 := fun (q36 : Tropic.Good q6 true true (Scale.R.val η)) => have q50 := (@Iff.mpr (Tropic.Good q6 false false q9) (Tropic.Good q6 false false (Scale.R.val η)) q48 (Tropic.Step.sign_zero _ _ q49 q36) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32 q50 :)
     have q53 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) (Scale.R.val η)) (¬Tropic.Good q6 true true (Scale.R.val η)) (Tropic.Op.ltNot q6 q8 (Scale.R.val η)) q52
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q12 _ (Tropic.spot_intro q6 q15 9 q12 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) q11 _
       (@Tropic.spot_intro q6 q15 10 q11 23 rfl rfl) (@Tropic.Op.subRow q6 q11 q9))) _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 11 _ 23 rfl rfl) _ _ q17 q11 _ (@Tropic.spot_intro q6 q15 10 q11 23 rfl rfl)
       (@Tropic.Op.subRow q6 q11 _))
     have q56 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q38)
     have q57 := Iff.mp (@RTrop.le H q2 u) (@And.left _ _ (@And.right _ _ (@And.right _ _ h)))
     have q58 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q11 (Scale.R.val u))) (Tropic.Op.leSub q6 q11 (Scale.R.val u)) q57
     have q59 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q15 11 _ 23 rfl rfl) q58
     have q60 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q59
     have q61 := Tropic.Lin.ofGood _ _ true q12 false _ _ q16 (Tropic.Op.maxX q6 (Scale.R.val u) q8)
     have q62 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q15 5 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q42)
     have q63 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q61 (Tropic.Pack.spot (Nat.pow 23 5)) q62
     have q65 := fun (q54 : ¬Tropic.Good q6 true true q12) => Tropic.Lin.finish q6 q15 true q12 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q6 q15 9 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
       (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q63) 0
       (@Tropic.checked q6 q15 _ 23 rfl rfl) q54
     have q66 := @Iff.mpr (q11 ≤ Scale.R.val q3) (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 q11 q9) (Classical.byContradiction q65)
     have q68 := Tropic.spot_intro q6 q15 15 (-Scale.R.val u) 23 rfl rfl
     have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ q17 _ _ (Tropic.spot_intro q6 q15 4 q8 23 rfl rfl) (Tropic.Op.negRow q6 (Scale.R.val u))
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) q13 _ (@Tropic.spot_intro q6 q15 14 q13 23 rfl rfl) _ _
       (@Tropic.spot_intro q6 q15 12 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q13))) _ q69
     have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 12 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q15 4 q8 23 rfl rfl)
       (@Tropic.Op.negRow q6 q9))) _ q70
     have q72 := Tropic.Lin.rzPlus _ _ _ q71 _ (@Tropic.Lin.rzPlus q6 q15 _ (@Tropic.Lin.radd q6 q15 _ _ (@Tropic.spot_intro q6 q15 16 _ 23 rfl rfl) q13 _ (@Tropic.spot_intro q6 q15 14 q13 23 rfl rfl) _ _ q68
       (@Tropic.Op.subRow q6 _ q13)) _ q38)
     have q73 := Iff.mp (@RTrop.le H (-u) q4) (@And.right _ _ (@And.right _ _ (@And.right _ _ h)))
     have q74 := @Iff.mp (Scale.R.val (-u) ≤ q13) (Tropic.Good q6 true true (Tropic.Op.sub q6 (-Scale.R.val u) q13)) (Tropic.Op.leSub q6 (-Scale.R.val u) q13) q73
     have q75 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q15 16 _ 23 rfl rfl) q74
     have q76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q72) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) q75
     have q77 := Tropic.Lin.ofGood _ _ true q14 false _ _ q16 (Tropic.Op.maxX q6 (Scale.R.val u) q8)
     have q78 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q15 5 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ false q42)
     have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q77 (Tropic.Pack.spot (Nat.pow 23 5)) q78
     have q81 := fun (q67 : ¬Tropic.Good q6 true true q14) => Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q15 13 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15))
       (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q67
     have q82 := @Iff.mpr (Scale.R.val (-q3) ≤ q13) (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 (-Scale.R.val q3) q13) (Classical.byContradiction q81)
     have q83 := And.intro (Iff.mpr (@RTrop.le H q2 q3) q66) (Iff.mpr (@RTrop.le H (-q3) q4) q82)
     have q87 := Tropic.Step.cmp_link q6 (Scale.v H) (Scale.R.val u) q10 (@Scale.R.mod H u) q32
     have q89 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q33
     have q93 := fun (q91 : Tropic.Good q6 false false (Scale.R.val η)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32 (@Iff.mpr _ _ q48 q91)
     have q94 := Tropic.Mag.ofPow _ _ _ _ q34 _ _ (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) _ rfl q93
     have q95 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q94)
     have q96 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32
     have q102 := Tropic.spot_intro q6 q15 5 (@Tropic.Op.sub q6 q9 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0))) 23 rfl rfl
     have q103 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q102 (Tropic.Step.of_zero _ _ true q42)
     have q108 := fun (q105 : Tropic.Good q6 true true q9) => have q106 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even q6 (Scale.R.val η) q9 1 rfl) q105 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q32 q106 :)
     have q116 := fun (q1 : ¬(0 < η ∧ Scale.Tiny G (Scale.R.val η) ∧ q2 ≤ q3 ∧ -q3 ≤ q4)) => have q86 := (fun (q35 : ¬Tropic.Cmp q6 (Scale.v G) q10 (Scale.R.val η)) => have q84 := (@And.intro (Scale.Tiny G (Scale.R.val η)) _ (@Iff.mpr _ _
       (@Iff.refl _) q35) q83 :); (q1 (And.intro (Iff.mpr (@RTrop.lt H 0 η) q53) q84) :) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 7 q10 23 rfl rfl) _ _ q34 (Classical.byContradiction q86) q87
       (Tropic.Mag.rootMark q6 (Scale.v G)) :); have q90 := (Tropic.Mag.times _ _ _ _ q88 2 :); have q100 := (fun (q29 : Tropic.Cmp q6 q27 q9 (Scale.R.val u)) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl) _ _ q17 q29 q96 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q89 _ q90) _ (Tropic.Mag.plus _ _ _ _ q95 _ q97) :);
       have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q15 7 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ h))) q32 _ q98 (@Tropic.checked q6 q15 _ 23 rfl rfl) :);
       (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q100) :); have q110 := (fun (q26 : @Not
       (@Tropic.Cmp q6 q27 q9 (@Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) (Scale.R.val u)))) => have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q26) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q103 :); (Tropic.Lin.finish q6 q15 true q9 true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q15 6 q9 23 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) q108 :) :); have q111 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q110) q96 :); have q112 := (Tropic.Step.of_zero _ (@Tropic.Op.sub q6 (@max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val H 0)) q8) true (Tropic.Op.maxComp q6 (Scale.R.val u) q8 q111) :);
       have q113 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val u) _ _ _ (@Tropic.spot_intro q6 q15 3 _ 23 rfl rfl) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q44 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 23 3))) q113 :); (Tropic.Lin.finish q6 q15 true (Scale.R.val u) true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q114) 0 (@Tropic.checked q6 q15 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q8
       (Scale.R.val u)) (Iff.mp (@RTrop.lt H 0 u) (@And.left _ _ h))) :)
     exact Classical.byContradiction q116)
  obtain ⟨pos,tiny,u₁,u₂⟩ := p
  let cut x := min (v.slack x / η) 1
  let c x := G.res (cut x).val
  have lo {x} (hx : x ∈ Set.range f.y) : -η ≤ cut x ∧ cut x ≤ 1 := by
    obtain ⟨k,rfl⟩ := hx
    refine ⟨le_min ((le_div_iff₀ pos).mpr ?_) (by linarith only [pos]), min_le_right ..⟩
    rw [neg_mul,← sq]
    exact u₂.trans (hi k)
  have spec {x} (hx : x ∈ Set.range f.y) :
      G.Mod (cut x).val ∧ (cut x).val =ₐ[G.v] (c x).val ∧ 0 ≤ c x ∧ c x ≤ 1 := by
    unfold c; (set_option backward.isDefEq.respectTransparency false in
               let q2 := Scale.R.val (cut x)
               let q3 := Scale.res G q2
               let q4 := Scale.R.val q3
               have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
               let q8 := Tropic.Step.one q7
               have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 (Scale.R.val η)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val η))) tiny
               let q11 := q2 - q4
               let q12 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4
               let q13 := Tropic.Op.sub q7 q4 q8
               let q14 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q8) (Tropic.fork q7 2 (fun h => q12) (Tropic.fork q7 3 (fun h => q4) fun h => q2)))
                                                  (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => Tropic.Op.sub q7 q2 q8) (Tropic.fork q7 6 (fun h => -Scale.R.val η) fun h => Scale.R.val η)) (Tropic.fork q7 8 (fun h => Tropic.Step.zero q7)
                 (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 (-Scale.R.val η) q2) fun h => q13))) }
               have q15 := Tropic.spot_intro q7 q14 6 (-Scale.R.val η) 13 rfl rfl
               have q16 := Tropic.spot_intro q7 q14 7 (Scale.R.val η) 13 rfl rfl
               have q17 := Tropic.spot_intro q7 q14 8 (Tropic.Step.zero q7) 13 rfl rfl
               have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Tropic.Op.negRow q7 (Scale.R.val η))
               have q19 := Tropic.spot_intro q7 q14 9 (Tropic.Op.sub q7 (-Scale.R.val η) q2) 13 rfl rfl
               have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) _ _ q15 (Tropic.Op.subRow q7 (-Scale.R.val η) q2)
               have q21 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
               have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
               have q23 := Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.spot (Nat.pow 13 8)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q17 q22)
               have q24 := Iff.mp (@RTrop.le H (-η) (cut x)) (And.left (lo hx))
               have q25 := @Iff.mp (Scale.R.val (-η) ≤ q2) (Tropic.Good q7 true true (Tropic.Op.sub q7 (-Scale.R.val η) q2)) (Tropic.Op.leSub q7 (-Scale.R.val η) q2) q24
               let q30 := Tropic.Step.two q7
               have q34 := Tropic.spot_intro q7 q14 5 (Tropic.Op.sub q7 q2 q8) 13 rfl rfl
               have q35 := Iff.mp (@RTrop.le H (cut x) 1) (And.right (lo hx))
               have q36 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q2 (@Scale.R.val H 1)) (Tropic.Good q7 true true (Tropic.Op.sub q7 q2 q8)) (Tropic.Op.leSub q7 q2 q8) q35
               have q50 := fun (q5 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) => have q32 := (fun (q29 : Tropic.Cmp q7 q30 q2 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q14 _ _ q8 _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q2 _
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) q5 (Tropic.Step.cmp_z _ _ _ _ q9) _ (@Tropic.Mag.weak q7 q14 _ q30 q2 _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q29
                 (@Tropic.Step.cmp_z q7 _ q2 q8 q5) (@Tropic.Mag.twoMark q7 _)) (@Tropic.checked q7 q14 _ 13 rfl rfl)) :); have q33 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q32 :);
                 have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q34 q36) :);
                 have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q2 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 5 _ 13 rfl rfl) q8 _ (@Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q2 _
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q8))) _ q37 :); have q40 := (fun (q28 : ¬Tropic.Good q7 true true q2) => Tropic.Lin.finish q7 q14 true q2 true (Tropic.Pack.spot (Nat.pow 13 4))
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q38 0 (@Tropic.checked q7 q14 _ 13 rfl rfl) q28 :); have q42 := (fun
                 (q27 : Tropic.Good q7 true false q2) => have q41 := (Tropic.Step.sign_zero _ _ q27 (Classical.byContradiction q40) :); (Tropic.Step.cmp_z _ _ _ _ q5 q41 :) :); have q44 := (fun (q10 : ¬Tropic.Promo q7 true q2
                 (Scale.R.val η)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q16 q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))
                 (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q25) :); (Tropic.Lin.finish q7 q14 true q2 false (Tropic.Pack.spot (Nat.pow 13 4)) (@Tropic.spot_intro q7 _ 4 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q7 q14 _ 13 rfl rfl) q42 :) :); have q45 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q44) :);
                 have q46 := (Tropic.Step.cmp_link _ q30 _ _ q45 (Tropic.Step.cmp_z _ _ _ _ q5) :); have q47 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q16 _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q9 q46 :);
                 have q48 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) _ _ q16 q45 (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (@Tropic.spot_intro q7 _ 1 q8 13 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 q2 13 rfl rfl) q5 (Tropic.Step.cmp_z _ _ _ _ q9) _ (Tropic.Mag.plus _ _ _ _ q47 _ q48) (@Tropic.checked q7 q14 _ 13 rfl rfl) :);
                 (Tropic.Mag.finish _ _ q49 :)
               have q51 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q50)
               have q52 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) q51
               have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q13 _ (Tropic.spot_intro q7 q14 10 q13 13 rfl rfl) q8 _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q4 _
                 (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) (@Tropic.Op.subRow q7 q4 q8))) _ (@Tropic.Lin.radd q7 q14 _ _ q34 q8 _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl)
                 (@Tropic.Op.subRow q7 q2 q8))
               have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q11 _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) q2 _
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q4))) _ q62
               have q73 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) q4 (@Scale.R.val G 1)))
               have q83 := fun (q60 : ¬Tropic.Good q7 true true q13) => have q68 := (fun (q61 : ¬Tropic.Promo q7 false q13 q11) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q61 :);
                 have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofGood q7 q14 _ q13 _ _ _ q34 q36) :); have q66 := (Tropic.Lin.plus _ _ _ _ _
                 (Tropic.Lin.ofZero _ _ true q13 _ q63) _ q65 :); (Tropic.Lin.finish q7 q14 true q13 true (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.spot_intro q7 q14 10 q13 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                 (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q66 0
                 (@Tropic.checked q7 q14 _ 13 rfl rfl) q60 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q71 := (fun (q70 : Tropic.Good q7 false false q13) => q60
                 (Tropic.Step.of_zero _ _ true q70) :); have q76 := (fun (q74 : @Eq (NSA.Obj.El (fixed ℝ)) q4 (@Scale.R.val G 1)) => have q75 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q4 q8) q74) :); (q60 q75 :) :);
                 have q77 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 1) (Iff.mpr q73 q76) :); have q79 := (fun (q72 : ¬Tropic.Cmp q7 (Scale.v G) q8 q13) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v G) 1 (@HSub.hSub
                 (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q4 (@Scale.R.val G 1))))) (@Iff.refl _) q77 (@Iff.mpr _ _ (@Iff.refl _) q72) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 10 q13 13 rfl rfl) (Classical.byContradiction q79) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                 have q81 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q14 10 q13 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q69 q71 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                 have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q52 (Tropic.Step.cmp_link _ q30 _ _ q69 q71) _ (Tropic.Mag.plus _ _ _ _ q80 _ q81)
                 (@Tropic.checked q7 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :)
               have q84 := @Iff.mpr (@LE.le (NSA.Obj.El (fixed ℝ)) _ q4 (@Scale.R.val G 1)) (Tropic.Good q7 true true q13) (Tropic.Op.leSub q7 q4 q8) (Classical.byContradiction q83)
               have q91 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q4))
               have q105 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 q12 _ (Tropic.spot_intro q7 q14 2 q12 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) _ _ q17
                 (@Tropic.Op.subRow q7 _ q4)))
               have q126 := Tropic.checked q7 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
               have q128 := fun (q1 : ¬(Scale.Mod G q2 ∧ AlmostEq (Scale.v G) q2 q4 ∧ 0 ≤ q3 ∧ q3 ≤ 1)) => have q88 := (fun (q59 : Tropic.Good q7 false false q4) => have q85 := (@Iff.mpr _ (Tropic.Good q7 true false q4) (@RTrop.le G 0 q3)
                 (Tropic.Step.of_zero q7 q4 false q59) :); have q86 := (And.intro q51 (And.intro q85 (Iff.mpr (@RTrop.le G q3 1) q84)) :); have q87 := (@And.intro (Scale.Mod G q2) _ (Classical.byContradiction q50) q86 :); (q1 q87 :) :);
                 have q97 := (fun (q92 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q4) => have q93 := (Tropic.Step.of_zero q7 q4 false (@Iff.mp _ _ (@Tropic.Op.eqZero q7 q4) q92) :); have q94 := (@Iff.mpr _
                 (Tropic.Good q7 true false q4) (@RTrop.le G 0 q3) q93 :); have q95 := (And.intro q51 (And.intro q94 (Iff.mpr (@RTrop.le G q3 1) q84)) :); have q96 := (@And.intro (Scale.Mod G q2) _ (Classical.byContradiction q50) q95 :);
                 (q1 q96 :) :); have q98 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q3) (Iff.mpr q91 q97) :); have q100 := (fun (q90 : ¬Tropic.Cmp q7 (Scale.v G) q8 q12) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q12) (@Iff.refl _) q98
                 (@Iff.mpr _ _ (@Iff.refl _) q90) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q12 13 rfl rfl) (Classical.byContradiction q100)
                 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q108 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) (Tropic.Step.cmp_z _ _ _ _ q9) :); have q110 := (fun
                 (q104 : ¬Tropic.Cmp q7 q30 q12 q4) => have q106 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) q104 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q17 rfl) (Tropic.Pack.spot (Nat.pow 13 3)) q106 :); (Tropic.Lin.finish q7 q14 false q12 true (Tropic.Pack.spot (Nat.pow 13 2))
                 (Tropic.spot_intro q7 q14 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 13 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q107) 0 (@Tropic.checked q7 q14 _ 13 rfl rfl) q108 :) :);
                 have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q14 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) (Classical.byContradiction q110) q108 (Tropic.Mag.twoMark q7 (Scale.v G)) :);
                 have q114 := (fun (q54 : Tropic.Promo q7 false q4 q2) => have q57 := (fun (q55 : ¬Tropic.Promo q7 true q2 (Scale.R.val η)) => Tropic.Lin.finish q7 q14 true q2 false (Tropic.Pack.spot (Nat.pow 13 4))
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.spot
                 (Nat.pow 13 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (@Tropic.Lin.plus q7 q14 _ q2 _ q23 _ (@Tropic.Lin.plus q7 q14 _ q2 _
                 (@Tropic.Lin.ofNotPromo q7 q14 q2 _ _ _ q16 q55) _ (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q25))) 0 (@Tropic.checked q7 q14 _ 13 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q54) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _
                 (Classical.byContradiction q57) :); have q89 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q54) q88 :); have q102 := (Tropic.Mag.weak _ _ _ q30 _ _
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) _ _ q16 q58 q89 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q103 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) _ _
                 (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q54) q88 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q112 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q101 _ q102) _
                 (Tropic.Mag.plus _ _ _ _ q103 _ q111) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q9 (Tropic.Step.cmp_link _ q30 _ _ q58 q89) _ q112
                 (@Tropic.checked q7 q14 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q113 :) :); have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) q114 :); have q121 := (fun
                 (q119 : Tropic.Good q7 true false q4) => have q120 := (@And.intro (Scale.Mod G q2) _ (Classical.byContradiction q50) (@And.intro _ _ q51 (@And.intro _ _ (@Iff.mpr _ _ (@RTrop.le G 0 q3) q119) (Iff.mpr
                 (@RTrop.le G q3 1) q84))) :); (q1 q120 :) :); have q123 := (fun (q53 : ¬Tropic.Promo q7 true q4 q11) => have q116 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q53 :);
                 have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q4 _
                 (@Tropic.Lin.radd q7 q14 q11 _ (@Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q4 _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) q2 _ (Tropic.spot_intro q7 q14 4 q2 13 rfl rfl) (@Tropic.Op.subRow q7 q2 q4))) _ q117 :);
                 (Tropic.Lin.finish q7 q14 true q4 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                 (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q118 0
                 (@Tropic.checked q7 q14 _ 13 rfl rfl) q121 :) :); have q124 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q123) :); have q125 := (Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.plus q7 q14 _ _
                 (@Tropic.Mag.weak q7 q14 _ q30 q4 _ (Tropic.spot_intro q7 q14 3 q4 13 rfl rfl) q11 _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) q124 q88 (Tropic.Mag.twoMark q7 (Scale.v G))) _ q111) :);
                 have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q14 0 q11 13 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q8 13 rfl rfl) q52 (Tropic.Step.cmp_link _ q30 _ _ q124 q88) _ q125 q126 :);
                 (Tropic.Mag.finish _ _ q127 :)
               exact Classical.byContradiction q128)
  have unclipped {x} (hx : x ∈ Set.range f.y) (s : c x < 1) :
      cut x = v.slack x / η := by
    have e : cut x < 1 := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Tropic.Step.one q3
                              let q5 := Scale.R.val (c x)
                              let q6 := Scale.R.val (cut x) - q5
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 q6) (@Iff.refl _) (And.left (And.right (spec hx)))
                              let q9 := Tropic.Op.sub q3 q4 q5
                              let q10 := Tropic.Op.sub q3 q5 q4
                              let q11 := Tropic.Op.sub q3 (Scale.R.val (cut x)) q4
                              let q12 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q6) fun h => q4) (Tropic.fork q3 2 (fun h => q10) fun h => q11)) (Tropic.fork q3 5
                                (Tropic.fork q3 4 (fun h => Scale.R.val (cut x)) fun h => q9) (Tropic.fork q3 6 (fun h => q5) fun h => Tropic.Op.sub q3 q4 (Scale.R.val (cut x)))) }
                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 5 q9 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 6 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) (Tropic.Op.subRow q3 q4 q5)
                              have q14 := Tropic.spot_intro q3 q12 4 (Scale.R.val (cut x)) 13 rfl rfl
                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 6 q5 13 rfl rfl) _ _ q14 (Tropic.Op.subRow q3 (Scale.R.val (cut x)) q5)
                              have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
                              have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 1 q4 13 rfl rfl) _ _
                                (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ q4))) _ q16
                              have q19 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.radd q3 q12 _ _ (@Tropic.spot_intro q3 q12 7 _ 13 rfl rfl) _ _ q14 q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl)
                                (@Tropic.Op.subRow q3 q4 _)) _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 3 q11 13 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) _ _ q14 (@Tropic.Op.subRow q3 _ q4)))
                              let q33 := @Scale.R.val G 1
                              have q35 := fun (q32 : Tropic.Good q3 true true q9) => @Iff.mp (q5 < q33) _ (Tropic.Op.ltNot q3 q5 q4) (Iff.mp (@RTrop.lt G (c x) 1) s) (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 q5) q32)
                              have q42 := fun (q39 : Tropic.Good q3 false false q9) => have q40 := (@Iff.mpr _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q4 q5) (Tropic.Step.of_zero _ _ true q39) :);
                                (@Iff.mp (q5 < q33) _ (Tropic.Op.ltNot q3 q5 q4) (Iff.mp (@RTrop.lt G (c x) 1) s) q40 :)
                              let q43 := Tropic.Step.two q3
                              have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q10 _ (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl) q4 _
                                (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q5 _ (Tropic.spot_intro q3 q12 6 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q4)))
                              have q51 := fun (q46 : ¬Tropic.Cmp q3 q43 q9 q10) => have q48 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ _
                                (Tropic.Lin.ofZero _ _ true q9 _ q47) (Tropic.Pack.spot (Nat.pow 13 2)) q48 :);
                                (Tropic.Lin.finish q3 q12 true q9 true (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q3 q12 5 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))))) (Tropic.Pack.spot (Nat.pow 13 2))) q49 0 (@Tropic.checked q3 q12 _ 13 rfl rfl) q35 :)
                              have q53 := fun (q45 : q5 = q33) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q42 (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q5 q4) q45)
                              have q54 := Tropic.Op.impApp _ _ (@Scale.R.gap G (c x) 1) (Iff.mpr (Iff.refl (¬q5 = q33)) q53)
                              have q56 := fun (q44 : ¬Tropic.Cmp q3 (Scale.v G) q4 q10) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q5 - q33)) (@Iff.refl _) q54 (@Iff.mpr _ _ (@Iff.refl _) q44)
                              have q57 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (Scale.R.val (cut x) - Scale.R.val (Scale.res G (Scale.R.val (cut x))))) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) (@And.left _ _
                                (spec hx)))
                              have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl) (Classical.byContradiction q56) (Tropic.Step.cmp_z _ _ _ _ q57)
                                (Tropic.Mag.rootMark q3 (Scale.v G))
                              have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q12 _ (@Tropic.Lin.radd q3 q12 q11 _ (Tropic.spot_intro q3 q12 3 q11 13 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) _ _ q14
                                (@Tropic.Op.subRow q3 _ q4))) _ (@Tropic.Lin.rzPlus q3 q12 _ (@Tropic.Lin.radd q3 q12 q10 _ (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl) q4 _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q5 _
                                (Tropic.spot_intro q3 q12 6 q5 13 rfl rfl) (@Tropic.Op.subRow q3 q5 q4)) _ q15)
                              have q66 := Iff.mp (@RTrop.le G (c x) 1) (And.right (And.right (And.right (spec hx))))
                              have q67 := @Iff.mp (q5 ≤ q33) (Tropic.Good q3 true true q10) (Tropic.Op.leSub q3 q5 q4) q66
                              have q69 := fun (q65 : Tropic.Good q3 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q42 (Tropic.Step.sign_zero _ _ q65 q67)
                              have q72 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q42
                              have q74 := Tropic.checked q3 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
                              have q76 := fun (q1 : ¬cut x < 1) => have q22 := (fun (q20 : ¬Tropic.Op.le q3 q4 (Scale.R.val (cut x))) => have q21 := (Iff.mpr (@RTrop.lt H (cut x) 1) (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ q4) q20) :);
                                (q1 q21 :) :); have q23 := (@Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Scale.R.val (cut x)))) (Tropic.Op.leSub q3 q4 (Scale.R.val (cut x))) (Classical.byContradiction q22) :);
                                have q24 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q3 q12 7 _ 13 rfl rfl) q23 :); have q25 := (Tropic.Lin.plus _ _ _ _ _ q19 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q24 :);
                                have q27 := (fun (q18 : ¬Tropic.Good q3 true false q11) => Tropic.Lin.finish q3 q12 true q11 false (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q3 q12 3 q11 13 rfl rfl) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) q25 0
                                (@Tropic.checked q3 q12 _ 13 rfl rfl) q18 :); have q28 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q3 q12 3 q11 13 rfl rfl) (Classical.byContradiction q27) :); have q37 := (fun
                                (q8 : ¬Tropic.Promo q3 true q9 q6) => have q29 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) q8 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                (Nat.pow 13 3)) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17) _ q30 :); (Tropic.Lin.finish q3 q12 true q9 true
                                (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro q3 _ 5 q9 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3))
                                (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q31 0
                                (@Tropic.checked q3 q12 _ 13 rfl rfl) q35 :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :); have q61 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                (Tropic.spot_intro q3 q12 3 q11 13 rfl rfl) (Classical.byContradiction q27) :); have q71 := (fun (q59 : ¬Tropic.Cmp q3 q43 q10 q6) => have q62 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) q59 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q62 :);
                                have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q60) _ q63 :); (Tropic.Lin.finish q3 q12 true q10 false (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q64 0 (@Tropic.checked q3 q12 _ 13 rfl rfl) q69 :) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q3 q12 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) (Classical.byContradiction q71) q72 (Tropic.Mag.twoMark q3 (Scale.v G)) :);
                                have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q12 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q12 1 q4 13 rfl rfl) q7 (Tropic.Step.cmp_link _ q43 _ _ q38 q42) _
                                (Tropic.Mag.plus _ _ _ _ q58 _ q73) q74 :); (Tropic.Mag.finish _ _ q75 :)
                              exact Classical.byContradiction q76)
    unfold cut at *
    exact min_eq_left (by grind)
  have r (i) := Set.mem_range_self (f := f.y) i
  refine ⟨⟨c,lowerLeg gap.le (f := fun i => cut (f.y i))
    (by unfold cut; (rename_i p4_1 p4_2; exact fun I => plot_fun fun J_1 r x a => (Plot.app (Plot.app (Scale.legal_min J_1) (Plot.app (Scale.legal_div_const η J_1) (Plot.app (v.legal_slack J_1) (Plot.app (p4_2 J_1) a :) :) :) :)
                                                                                     (legal_auto 1 J_1) :))) (fun i => (spec (r i)).1),
    fun hx => (spec hx).2.2.1,fun i => (spec (r i)).2.2.2, ?_,?_,?_⟩⟩
  · intro k
    obtain ⟨l,_,e⟩ := f.root k
    have a : tile k ∈ Set.range f.y := ⟨_,e⟩
    have b : cut (tile k) ≤ η :=
      (min_le_left ..).trans ((div_le_iff₀ pos).mpr (by rw [← sq]; exact (hj k).trans u₁))
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Step.one q3
     let q5 := Scale.R.val (cut (tile k))
     let q6 := Scale.R.val (c (tile k))
     have q7 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (q5 - q6)) (@Iff.refl _) (And.left (And.right (spec a)))
     let q9 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q6 (@Scale.R.val G 0)
     let q10 : (Tropic.Basis q3) := { base := 11, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5 - q6) fun h => q4) (Tropic.fork q3 2 (fun h => q9) fun h => q6)) (Tropic.fork q3 5 (Tropic.fork q3 4 (fun h => q5)
       fun h => Tropic.Op.sub q3 q5 (Scale.R.val η)) (Tropic.fork q3 6 (fun h => Scale.R.val η) fun h => Tropic.Step.zero q3)) }
     have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q10 0 (q5 - q6) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl) (Tropic.Op.subRow q3 q5 q6)
     have q12 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q11)
     have q14 := Tropic.spot_intro q3 q10 6 (Scale.R.val η) 11 rfl rfl
     have q16 := Tropic.spot_intro q3 q10 5 (Tropic.Op.sub q3 q5 (Scale.R.val η)) 11 rfl rfl
     have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q5 (Scale.R.val η))) (Tropic.Op.leSub q3 q5 (Scale.R.val η)) (Iff.mp (@RTrop.le H (cut (tile k)) η) b)
     let q25 := Tropic.Step.two q3
     have q30 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v G) q4 (Scale.R.val η)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val η))) tiny
     have q35 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q3 q10 _ (@Tropic.Lin.radd q3 q10 q9 _ (Tropic.spot_intro q3 q10 2 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q3 q10 7 _ 11 rfl rfl) q6 _
       (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl) (@Tropic.Op.subRow q3 q6 _)))
     have q36 := Tropic.spot_intro q3 q10 7 (Tropic.Step.zero q3) 11 rfl rfl
     have q50 := @Iff.mp _ (Tropic.Good q3 true false q6) (@RTrop.le G 0 (c (tile k))) (And.left (@And.right _ _ (And.right (spec a))))
     have q57 := Tropic.checked q3 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
     have q59 := fun (q1 : ¬c (tile k) = 0) => have q24 := (fun (q23 : Tropic.Good q3 false false q6) => q1 (@Iff.mpr _ _ (@RTrop.eq G _ _) q23) :); have q29 := (fun (q27 : ¬Tropic.Cmp q3 (Scale.v G) q4 q9) => @Iff.mp _ (¬¬Grow
       (Scale.v G) 1 q9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap G _ _) (@Iff.mpr _ _ (@Iff.refl _) q24)) (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 2 q9 11 rfl rfl) (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q3 (Scale.v G)) :);
       have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z _ _ _ _ q30) :); have q41 := (fun (q34 : ¬Tropic.Cmp q3 q25 q9 q6) => have q37 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q36 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q37 :);
       (Tropic.Lin.finish q3 q10 false q9 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q3 q10 2 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
       (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q39 :) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q10 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl)
       (Classical.byContradiction q41) q39 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q45 := (fun (q13 : Tropic.Promo q3 true q6 q5) => have q21 := (fun (q15 : ¬Tropic.Promo q3 true q5 (Scale.R.val η)) =>
       have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q16 q17) :);
       have q19 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q10 _ q5 _ (@Tropic.Lin.radd q3 q10 _ _ (@Tropic.spot_intro q3 q10 5 _ 11 rfl rfl) _ _ q14 q5 _ (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl)
       (@Tropic.Op.subRow q3 q5 _))) _ q18 :); (Tropic.Lin.finish q3 q10 true q5 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 5))))) q19 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q13) :) :); have q22 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21) :); have q26 := (Tropic.Step.cmp_link _ q25 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q13) q24 :); have q32 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q13) q24
       (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q33 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl) _ _ q14 q22 q26 (Tropic.Mag.twoMark q3 (Scale.v G)) :); have q43 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q31 _ q32) _ (Tropic.Mag.plus _ _ _ _ q33 _ q42) :); have q44 := (Tropic.Mag.forceOut _ _ _ _ _ _ q14 _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) tiny)
       (Tropic.Step.cmp_link _ q25 _ _ q22 q26) _ q43 (@Tropic.checked q3 q10 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q44 :) :); have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 4 q5 11 rfl rfl) q45 :);
       have q52 := (fun (q49 : Tropic.Good q3 true true q6) => have q51 := (@Iff.mpr _ (Tropic.Good q3 false false q6) (@RTrop.eq G (c (tile k)) 0) (Tropic.Step.sign_zero _ _ q50 q49) :); (q1 q51 :) :); have q54 := (fun
       (q8 : ¬Tropic.Promo q3 false q6 (q5 - q6)) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 (q5 - q6) 11 rfl rfl) q8 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 11 4))) q46 (Tropic.Pack.spot (Nat.pow 11 0)) q47 :); (Tropic.Lin.finish q3 q10 true q6 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro q3 _ 3 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.spot
       (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q48) 0 (@Tropic.checked q3 q10 _ 11 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :); have q56 := (Tropic.Mag.plus _ _ _ _ q31 _
       (@Tropic.Mag.plus q3 q10 _ _ (@Tropic.Mag.weak q3 q10 _ q25 q6 _ (Tropic.spot_intro q3 q10 3 q6 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 0 (q5 - q6) 11 rfl rfl) q55 q24 (Tropic.Mag.twoMark q3 (Scale.v G))) _ q42) :);
       have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q10 0 (q5 - q6) 11 rfl rfl) _ _ (Tropic.spot_intro q3 q10 1 q4 11 rfl rfl) q7 (Tropic.Step.cmp_link _ q25 _ _ q55 q24) _ q56 q57 :); (Tropic.Mag.finish _ _ q58 :)
     exact Classical.byContradiction q59)
  · rintro _ ⟨i,rfl⟩ s
    have h := f.safe i
    refine ⟨h.1,h.2,?_⟩
    have e : v.slack (f.y i) = cut (f.y i) * η :=
      (eq_div_iff pos.ne').mp (unclipped (r i) s) |>.symm
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := Scale.R.val (v.slack (f.y i))
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Scale.R.val (cut (f.y i))
     let q6 := q5 * Scale.R.val η
     have q7 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) 0 (Tropic.Op.sub q4 q2 q6) 13 rfl rfl
     have q8 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) 1 q6 13 rfl rfl
     have q9 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) 2 q2 13 rfl rfl
     have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q4 q2 q6)
     have q11 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q10)
     have q16 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (Scale.R.val η)) (Iff.refl (¬Grow (Scale.v G) 1 (Scale.R.val η))) tiny
     have q20 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) 4 (Tropic.Step.one q4) 13 rfl rfl
     have q21 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q20)
     have q23 := Tropic.Mag.ofUnit q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q21
     have q31 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) 3 (Scale.R.val η) 13 rfl rfl
     have q32 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
       (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have q35 := @Iff.mp (q2 = Scale.R.val (cut (f.y i) * η)) (Tropic.Good q4 false false (Tropic.Op.sub q4 q2 q6)) (Tropic.Op.eqSub q4 q2 q6) (@Iff.mp _ _ (@RTrop.eq H _ _) e)
     have q37 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Op.sub q4 q2 q6) (Tropic.fork q4 1 (fun h => q6) fun h => q2)) (Tropic.fork q4 3 (fun h => Scale.R.val η) (Tropic.fork q4 4
       (fun h => Tropic.Step.one q4) fun h => q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 1))) 13 rfl rfl
     have q39 := fun (q1 : ¬Scale.Tiny G q2) => have q15 := (fun (q14 : ¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) q2) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q17 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15)
       (Tropic.Step.cmp_z _ _ _ _ q16) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ q9 (Classical.byContradiction q15) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q34 := (fun (q12 : Tropic.Cmp q4
       (Tropic.Step.two q4) q2 q6) => have q19 := (fun (q13 : Tropic.Good q4 false false (Scale.R.val η)) => have q18 := (Tropic.Step.prod_right q4 q5 (Scale.R.val η) q6 rfl q13 :); (Tropic.Step.cmp_link _ _ _ _ q12 q17 q18 :) :);
       have q26 := (fun (q24 : Tropic.Good q4 false false q5) => have q25 := (Tropic.Step.prod_left q4 q5 (Scale.R.val η) q6 rfl q24 :); (Tropic.Step.cmp_link _ _ _ _ q12 q17 q25 :) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q4 _ 5 q5 13 rfl rfl) _ _ q20 (And.left (spec (r i))) q26 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q28 := (Tropic.Mag.plus _ _ _ _ q27 _ (@Tropic.Mag.weak q4 _ _ _ q2 _ q9 q6 _ q8 q12 q17
       (@Tropic.Mag.twoMark q4 _)) :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofMul q4 _ q5 _ (@Tropic.spot_intro q4 _ 5 q5 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 13 rfl rfl) q6 _ q8 rfl
       (@Tropic.Step.cmp_link q4 _ q2 q6 q12 q17))) _ q28 :); have q30 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q22) _ q29 :); have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q20 q16 q19 _ q30 q32 :);
       (Tropic.Mag.finish _ _ q33 :) :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q8 q34) (Tropic.Pack.spot (Nat.pow 13 0))
       (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q7 q35) :); (Tropic.Lin.finish _ _ _ _ false _ q9 _ (Tropic.Lin.plus _ _ _ _ _ q11 _ q36) 0 q37 q17 :)
     exact Classical.byContradiction q39)
  · intro x y hx hy hm hp sx sy
    have e : cut (x ⊓ y) + cut (x ⊔ y) ≤ cut x + cut y := by
      rw [unclipped hx sx,unclipped hy sy,← add_div]
      refine (add_le_add (min_le_left ..) (min_le_left ..)).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right (v.sl_inf_sup ..) pos.le
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := c (x ⊓ y) + c (x ⊔ y)
     let q3 := c x + c y
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     have q6 := Tropic.Op.subRow q5 (Scale.R.val (cut y)) (Scale.R.val (Scale.res G (Scale.R.val (cut y))))
     let q7 := Scale.R.val (cut y) - Scale.R.val (Scale.res G (Scale.R.val (cut y)))
     let q8 := Tropic.Op.sub q5 (Scale.R.val (c (x ⊓ y)) + Scale.R.val (c (x ⊔ y))) (Scale.R.val (c x) + Scale.R.val (c y))
     let q9 := Scale.R.val (cut (x ⊔ y))
     let q10 := q9 - Scale.R.val (Scale.res G q9)
     let q11 := Scale.R.val (cut x) - Scale.R.val (Scale.res G (Scale.R.val (cut x)))
     let q12 := Tropic.Step.one q5
     let q13 : (Tropic.Basis q5) := { base := 49, env := Tropic.fork q5 13 (Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Scale.R.val (cut y) - Scale.R.val (c y)) (Tropic.fork q5 1 (fun h => Scale.R.val (c y)) fun h =>
                                        Scale.R.val (cut y))) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q7) fun h => Scale.R.val (Scale.res G (Scale.R.val (cut y)))) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 (Scale.R.val (c y))
                                        (Scale.R.val (Scale.res G (Scale.R.val (cut y))))) fun h => Scale.R.val (c (x ⊓ y))))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h => Scale.R.val (c (x ⊔ y))) (Tropic.fork q5 8 (fun h => Scale.R.val (c
                                        (x ⊓ y)) + Scale.R.val (c (x ⊔ y))) fun h => Scale.R.val (c x))) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Scale.R.val (c x) + Scale.R.val (c y)) fun h => q8) (Tropic.fork q5 12 (fun h =>
                                        Scale.R.val (cut (x ⊓ y))) fun h => q9)))) (Tropic.fork q5 20 (Tropic.fork q5 16 (Tropic.fork q5 14 (fun h => Scale.R.val (cut (x ⊓ y)) + q9) (Tropic.fork q5 15 (fun h => Scale.R.val (cut x)) fun h =>
       Scale.R.val (cut x) + Scale.R.val (cut y))) (Tropic.fork q5 18 (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 (Scale.R.val (cut (x ⊓ y)) + q9) (Scale.R.val (cut x) + Scale.R.val (cut y))) fun h => Scale.R.val (cut
       (x ⊓ y)) - Scale.R.val (c (x ⊓ y))) (Tropic.fork q5 19 (fun h => q10) fun h => Scale.R.val (Scale.res G q9)))) (Tropic.fork q5 23 (Tropic.fork q5 21 (fun h => Tropic.Op.sub q5 (Scale.R.val (c (x ⊔ y))) (Scale.R.val (Scale.res G q9)))
       (Tropic.fork q5 22 (fun h => q11) fun h => Scale.R.val (Scale.res G (Scale.R.val (cut x))))) (Tropic.fork q5 25 (Tropic.fork q5 24 (fun h => Tropic.Op.sub q5 (Scale.R.val (c x)) (Scale.R.val (Scale.res G (Scale.R.val (cut x)))))
       fun h => q12) (Tropic.fork q5 26 (fun h => q9 - Scale.R.val (c (x ⊔ y))) fun h => Scale.R.val (cut x) - Scale.R.val (c x))))) }
     have q14 := Tropic.spot_intro q5 q13 4 (Scale.R.val (Scale.res G (Scale.R.val (cut y)))) 49 rfl rfl
     have q15 := Tropic.spot_intro q5 q13 2 (Scale.R.val (cut y)) 49 rfl rfl
     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 3 q7 49 rfl rfl) _ _ q14 _ _ q15 q6
     have q17 := Tropic.spot_intro q5 q13 1 (Scale.R.val (c y)) 49 rfl rfl
     have q18 := Tropic.Op.subRow q5 (Scale.R.val (c y)) (Scale.R.val (Scale.res G (Scale.R.val (cut y))))
     have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q13 5 _ 49 rfl rfl) _ _ q14 _ _ q17 q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q19
     have q21 := Tropic.spot_intro q5 q13 0 (Scale.R.val (cut y) - Scale.R.val (c y)) 49 rfl rfl
     have q22 := Tropic.Op.subRow q5 (Scale.R.val (cut y)) (Scale.R.val (c y))
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q17 _ _ q15 q22) _ q20
     have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 (Scale.R.val (cut y) - Scale.R.val (c y))) (@Iff.refl _) (And.left (And.right (spec hy)))
     have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 9 _ 49 rfl rfl) _ _ q17 _ _ (@Tropic.spot_intro q5 q13 10 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q13 _
       (@Tropic.Lin.radd q5 q13 q8 _ (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 10 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 49 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 6 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 8 _ 49 rfl rfl) rfl) _ q27
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 12 _ 49 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 13 q9 49 rfl rfl) _ _
       (@Tropic.spot_intro q5 q13 14 _ 49 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 15 _ 49 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q13 16 _ 49 rfl rfl) rfl) _
       (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 17 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 16 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 14 _ 49 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 q10 _ (@Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 20 _ 49 rfl rfl) q9 _
       (@Tropic.spot_intro q5 q13 13 q9 49 rfl rfl) (@Tropic.Op.subRow q5 q9 _))) _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 21 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 20 _ 49 rfl rfl) _ _
       (@Tropic.spot_intro q5 q13 7 _ 49 rfl rfl) (@Tropic.Op.subRow q5 _ _))
     have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 18 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 6 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 12 _ 49 rfl rfl)
       (@Tropic.Op.subRow q5 _ _))) _ q30
     have q32 := Tropic.spot_intro q5 q13 23 (Scale.R.val (Scale.res G (Scale.R.val (cut x)))) 49 rfl rfl
     have q33 := Tropic.spot_intro q5 q13 15 (Scale.R.val (cut x)) 49 rfl rfl
     have q34 := Tropic.Op.subRow q5 (Scale.R.val (cut x)) (Scale.R.val (Scale.res G (Scale.R.val (cut x))))
     have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 22 q11 49 rfl rfl) _ _ q32 _ _ q33 q34
     have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 24 _ 49 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q5 q13 9 _ 49 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q5 q13 _ q16 _ (@Tropic.Lin.rzNeg q5 q13 _ q19))
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q37)
     have q39 := Tropic.spot_intro q5 q13 17 (Tropic.Op.sub q5 (Scale.R.val (cut (x ⊓ y)) + q9) (Scale.R.val (cut x) + Scale.R.val (cut y))) 49 rfl rfl
     have q40 := @Iff.mp (Scale.R.val (cut (x ⊓ y) + cut (x ⊔ y)) ≤ Scale.R.val (cut x + cut y)) (Tropic.Good q5 true true (Tropic.Op.sub q5 (Scale.R.val (cut (x ⊓ y)) + q9) (Scale.R.val (cut x) + Scale.R.val (cut y))))
       (@Tropic.Op.leSub q5 _ _) (@Iff.mp _ _ (@RTrop.le H _ _) e)
     have q41 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q39 q40)
     have q43 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 (Scale.R.val (cut (x ⊓ y)) - Scale.R.val (c (x ⊓ y)))) (@Iff.refl _) (And.left (And.right (spec hm)))
     let q45 := Scale.R.val q2
     let q48 := Tropic.Step.two q5
     have q58 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 (q9 - Scale.R.val (c (x ⊔ y)))) (@Iff.refl _) (And.left (And.right (spec hp)))
     have q65 := Tropic.spot_intro q5 q13 20 (Scale.R.val (Scale.res G q9)) 49 rfl rfl
     have q66 := Tropic.Op.subRow q5 q9 (Scale.R.val (Scale.res G q9))
     have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) _ _ q65 _ _ (Tropic.spot_intro q5 q13 13 q9 49 rfl rfl) q66
     have q68 := Tropic.Lin.rzPlus _ _ _ q67 _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 21 _ 49 rfl rfl) _ _ q65 _ _ (@Tropic.spot_intro q5 q13 7 _ 49 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
     have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q13 _ (@Tropic.Lin.radd q5 q13 _ _ (@Tropic.spot_intro q5 q13 26 _ 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 7 _ 49 rfl rfl) q9 _ (@Tropic.spot_intro q5 q13 13 q9 49 rfl rfl)
       (@Tropic.Op.subRow q5 q9 _))) _ q68
     have q76 := Tropic.spot_intro q5 q13 21 (Tropic.Op.sub q5 (Scale.R.val (c (x ⊔ y))) (Scale.R.val (Scale.res G q9))) 49 rfl rfl
     have q77 := Tropic.Op.eqSub q5 (Scale.R.val (c (x ⊔ y))) (Scale.R.val (Scale.res G q9))
     have q78 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (c (x ⊔ y))) (Scale.R.val (Scale.res G q9)))) q77 rfl
     have q79 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q76 (Tropic.Step.of_zero _ _ false q78)
     have q87 := Tropic.spot_intro q5 q13 27 (Scale.R.val (cut x) - Scale.R.val (c x)) 49 rfl rfl
     have q88 := Tropic.spot_intro q5 q13 9 (Scale.R.val (c x)) 49 rfl rfl
     have q89 := Tropic.Op.subRow q5 (Scale.R.val (cut x)) (Scale.R.val (c x))
     have q90 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q87 _ _ q88 _ _ q33 q89) _ (@Tropic.Lin.rzPlus q5 q13 _ (@Tropic.Lin.rzNeg q5 q13 _ q35) _ (@Tropic.Lin.radd q5 q13 _ _
       (@Tropic.spot_intro q5 q13 24 _ 49 rfl rfl) _ _ q32 _ _ q88 (@Tropic.Op.subRow q5 _ _)))
     have q92 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q12 (Scale.R.val (cut x) - Scale.R.val (c x))) (@Iff.refl _) (And.left (And.right (spec hx)))
     have q97 := Tropic.spot_intro q5 q13 24 (Tropic.Op.sub q5 (Scale.R.val (c x)) (Scale.R.val (Scale.res G (Scale.R.val (cut x))))) 49 rfl rfl
     have q98 := Tropic.Op.eqSub q5 (Scale.R.val (c x)) (Scale.R.val (Scale.res G (Scale.R.val (cut x))))
     have q99 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (c x)) (Scale.R.val (Scale.res G (Scale.R.val (cut x)))))) q98 rfl
     have q100 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q97 (Tropic.Step.of_zero _ _ true q99)
     have q106 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q76 (Tropic.Step.of_zero _ _ true q78)
     have q109 := Tropic.spot_intro q5 q13 5 (Tropic.Op.sub q5 (Scale.R.val (c y)) (Scale.R.val (Scale.res G (Scale.R.val (cut y))))) 49 rfl rfl
     have q110 := Tropic.Op.eqSub q5 (Scale.R.val (c y)) (Scale.R.val (Scale.res G (Scale.R.val (cut y))))
     have q111 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.R.val (c y)) (Scale.R.val (Scale.res G (Scale.R.val (cut y)))))) q110 rfl
     have q112 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q109 (Tropic.Step.of_zero _ _ false q111)
     have q114 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q97 (Tropic.Step.of_zero _ _ false q99)
     have q126 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q109 (Tropic.Step.of_zero _ _ true q111)
     have q131 := fun (q1 : ¬q2 ≤ q3) => have q47 := (fun (q44 : Tropic.Good q5 false false q8) => have q46 := (@Iff.mpr (q45 ≤ Scale.R.val q3) (Tropic.Good q5 true true q8) (@Tropic.Op.leSub q5 _ _) (Tropic.Step.of_zero _ _ true q44) :);
       (q1 (Iff.mpr (@RTrop.le G q2 q3) q46) :) :); have q54 := (fun (q51 : q45 = Scale.R.val q3) => have q52 := (@Iff.mp (q45 = Scale.R.val q3) (Tropic.Good q5 false false q8) (@Tropic.Op.eqSub q5 _ _) q51 :); have q53 := (@Iff.mpr
       (q45 ≤ Scale.R.val q3) (Tropic.Good q5 true true q8) (@Tropic.Op.leSub q5 _ _) (Tropic.Step.of_zero _ _ true q52) :); (q1 (Iff.mpr (@RTrop.le G q2 q3) q53) :) :); have q55 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q2 q3) (Iff.mpr
       (@Iff.refl _) q54) :); have q57 := (fun (q50 : ¬Tropic.Cmp q5 (Scale.v G) q12 q8) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q45 - Scale.R.val q3)) (@Iff.refl _) q55 (@Iff.mpr _ _ (@Iff.refl _) q50) :);
       have q59 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q13 25 q12 49 rfl rfl) _ _ (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) (Classical.byContradiction q57) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.rootMark q5
       (Scale.v G)) :); have q62 := (fun (q42 : Tropic.Promo q5 false q8 (Scale.R.val (cut (x ⊓ y)) - Scale.R.val (c (x ⊓ y)))) => have q49 := (Tropic.Step.cmp_link _ q48 _ _ (@Tropic.Step.promo_cmp q5 q8 _ _ q42) q47 :);
       have q60 := (Tropic.Mag.plus _ _ _ _ q59 _ (@Tropic.Mag.weak q5 q13 _ q48 q8 _ (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 18 _ 49 rfl rfl) (@Tropic.Step.promo_cmp q5 q8 _ _ q42) q47
       (@Tropic.Mag.twoMark q5 _)) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 18 _ 49 rfl rfl) _ _ (Tropic.spot_intro q5 q13 25 q12 49 rfl rfl) q43 q49 _ q60 (@Tropic.checked q5 q13 _ 49 rfl rfl) :);
       (Tropic.Mag.finish _ _ q61 :) :); have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q13 18 _ 49 rfl rfl) q62 :); have q83 := (fun (q64 : Tropic.Promo q5 false q8 q10) => have q71 := (Tropic.Mag.weak _ _ _ q48 _ _
       (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) _ _ (Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) q47 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q74 := (fun (q70 : Tropic.Promo q5 false q10
       (q9 - Scale.R.val (c (x ⊔ y)))) => have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.weak q5 q13 _ q48 q10 _ (Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) _ _ (@Tropic.spot_intro q5 q13 26 _ 49 rfl rfl)
       (@Tropic.Step.promo_cmp q5 q10 _ _ q70) (@Tropic.Step.cmp_link q5 q48 q8 q10 (Tropic.Step.promo_cmp _ _ _ _ q64) q47) (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q5 q13 26 _ 49 rfl rfl) _ _ (Tropic.spot_intro q5 q13 25 q12 49 rfl rfl) q58 (@Tropic.Step.cmp_link q5 q48 q10 _ (@Tropic.Step.promo_cmp q5 q10 _ _ q70) (@Tropic.Step.cmp_link q5 q48 q8 q10
       (@Tropic.Step.promo_cmp q5 q8 q10 _ q64) q47)) _ (Tropic.Mag.plus _ _ _ _ q59 _ q72) (@Tropic.checked q5 q13 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (@Tropic.spot_intro q5 q13 26 _ 49 rfl rfl) q74 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 26)) q75 (Tropic.Pack.spot (Nat.pow 49 21)) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q69) _ q80 :); (Tropic.Lin.finish q5 q13 true q10 false (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.spot (Nat.pow 49 20)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 26)) (Tropic.Pack.spot (Nat.pow 49 21)))) q81 0 (@Tropic.checked q5 q13 _ 49 rfl rfl)
       (Tropic.Step.promo_sign _ _ _ _ q64) :) :); have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 19 q10 49 rfl rfl) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 18)) q63
       (Tropic.Pack.spot (Nat.pow 49 19)) q84 :); have q104 := (fun (q86 : Tropic.Promo q5 true q8 q11) => have q93 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q86) q47 :); have q96 := (fun
       (q91 : Tropic.Promo q5 true q11 (Scale.R.val (cut x) - Scale.R.val (c x))) => have q94 := (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q91) q93 :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ q87 _ _
       (Tropic.spot_intro q5 q13 25 q12 49 rfl rfl) q92 q94 _ (@Tropic.Mag.plus q5 q13 _ _ q59 _ (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q48 q8 _ (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) q11 _
       (Tropic.spot_intro q5 q13 22 q11 49 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q86) q47 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q13 _ q48 q11 _ (Tropic.spot_intro q5 q13 22 q11 49 rfl rfl) _ _ q87
       (Tropic.Step.promo_cmp _ _ _ _ q91) q93 (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q13 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 27))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q87 q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))) q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q90) _ q101 :);
       (Tropic.Lin.finish q5 q13 true q11 true (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.spot_intro q5 q13 22 q11 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 27))
       (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 23)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))))) q102 0 (@Tropic.checked q5 q13 _ 49 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q86) :) :);
       have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 22 q11 49 rfl rfl) q104 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) q106 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 22))) q105 :); have q119 := (fun (q117 : Tropic.Good q5 true true q8) => q1 (@Iff.mpr _ _ (@RTrop.le G q2 q3) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) q117)) :); have q121 := (fun
       (q26 : ¬Tropic.Promo q5 true q8 q7) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q13 3 q7 49 rfl rfl) q26 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) q108
       (Tropic.Pack.spot (Nat.pow 49 5)) q112 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 24)) q114 _ q113 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q41 _ q85) _
       (Tropic.Lin.plus _ _ _ _ _ q107 _ q115) :); (Tropic.Lin.finish q5 q13 true q8 true (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 12))
       (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 2))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21))
       (Tropic.Pack.spot (Nat.pow 49 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot
       (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.spot (Nat.pow 49 23))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 49 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 17)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 49 18)) (Tropic.Pack.spot (Nat.pow 49 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))) (Tropic.Pack.spot (Nat.pow 49 5)))))) q116 0 (@Tropic.checked q5 q13 _ 49 rfl rfl) q119 :) :);
       have q122 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121) :); have q125 := (fun (q24 : Tropic.Promo q5 true q7 (Scale.R.val (cut y) - Scale.R.val (c y))) => have q123 := (Tropic.Step.cmp_link _ q48 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_link _ q48 _ _ q122 q47) :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q13 25 q12 49 rfl rfl) q25 q123 _ (@Tropic.Mag.plus q5 q13 _ _ q59 _
       (@Tropic.Mag.plus q5 q13 _ _ (@Tropic.Mag.weak q5 q13 _ q48 q8 _ (Tropic.spot_intro q5 q13 11 q8 49 rfl rfl) q7 _ (Tropic.spot_intro q5 q13 3 q7 49 rfl rfl) q122 q47 (Tropic.Mag.twoMark q5 (Scale.v G))) _
       (@Tropic.Mag.weak q5 q13 _ q48 q7 _ (Tropic.spot_intro q5 q13 3 q7 49 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q24) (Tropic.Step.cmp_link _ q48 _ _ q122 q47) (Tropic.Mag.twoMark q5 (Scale.v G)))))
       (@Tropic.checked q5 q13 _ 49 rfl rfl) :); (Tropic.Mag.finish _ _ q124 :) :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q125) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 49 5))) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q23) _ q127 :); have q129 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q121) :);
       (Tropic.Lin.finish q5 q13 true q7 true (Tropic.Pack.spot (Nat.pow 49 3)) (@Tropic.spot_intro _ _ 3 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0))
          (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1))))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))))) q128 0 (@Tropic.checked q5 q13 _ 49 rfl rfl) q129 :)
     exact Classical.byContradiction q131)

end OAI.NumberTheory.RankCircuits.XTR.Vertical
