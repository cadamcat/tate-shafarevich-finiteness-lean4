-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Chart

/-!
# Points in a chart

Quotient by normalized tiny d₁, implemented as lower sets.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Chart
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open Obj
variable (V : C.Chart g) {X Y : V.carrier.Flag}

private def lower (X : V.carrier.Flag) : Set V.carrier.Flag := {Z | V.Tiny (Z.over X)}

/-- Points of a flag cone. -/
def Point :=
  {s : Set V.carrier.Flag // ∃ X, X.Fits g ∧ lower V X = s}

@[no_expose] instance : PartialOrder V.Point := by unfold Point; infer_instance

def showFlag (X : V.carrier.Flag) (hx : X.Fits g) : V.Point :=
  ⟨_,X,hx,rfl⟩

theorem show_surj (p : V.Point) : ∃ X hx, V.showFlag X hx = p :=
  let ⟨X,hx,e⟩ := p.2
  ⟨X,hx,Subtype.ext e⟩

variable {hx : X.Fits g} {hy : Y.Fits g}

theorem show_le : V.showFlag X hx ≤ V.showFlag Y hy ↔ V.Tiny (X.over Y) := by
  change lower V X ⊆ lower V Y ↔ _
  constructor
  · exact fun h => h (show X ∈ lower V X from show V.Tiny _ by (set_option backward.isDefEq.respectTransparency false in
                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                let q5 := Tropic.Step.one q4
                                                                let q6 := Scale.R.val V.unit
                                                                let q7 := Scale.R.val (Flag.over X X) / q6
                                                                let q9 := Tropic.Op.inv q4 q6
                                                                have q13 := fun (q8 : Tropic.Good q4 false false q6) => have q10 := (Iff.mpr (Tropic.Step.inv_good q4 q6 q9 rfl false false) q8 :); have q11 := (Iff.mp
                                                                  (Tropic.Step.inv_good q4 q6 q9 rfl true true) (Tropic.Step.of_zero _ _ true q10) :);
                                                                  (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q6) (¬Tropic.Good q4 true true q6) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q6) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                                     (@pos G κ C g V)) q11 :)
                                                                have q14 := Tropic.Step.cmp_link q4 (Scale.v G) q6 q5 (@Scale.R.mod G V.unit) q13
                                                                have q15 := Tropic.Op.divRow q4 (Scale.R.val (Flag.over X X)) q6
                                                                have q16 := Tropic.Step.prod_left q4 (Scale.R.val (Flag.over X X)) q9 q7 q15 (@Iff.mp _ _ (@RTrop.eq G _ _) (@Flag.over_self G κ C _ X))
                                                                have q17 := fun (q2 : Tropic.Cmp q4 (Scale.v g) q5 q7) => Tropic.Step.cmp_link _ _ _ _ q2 q14 q16
                                                                have q18 := Iff.refl (¬Grow (Scale.v g) 1 (Scale.R.val (rel V (Flag.over X X))))
                                                                have q19 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v g) q5 q7) q18 q17
                                                                exact Classical.byContradiction (fun (q1 : ¬Tiny V (Flag.over X X)) => q1 q19)))
  · intro h Z e; change V.Tiny (Z.over X) at e
    change V.Tiny (Z.over Y)
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Scale.R.val V.unit
     have q5 := Tropic.Op.divRow q3 (Scale.R.val (Flag.over X Y)) q4
     let q7 := Scale.R.val (Flag.over Z Y)
     let q8 := Tropic.Step.one q3
     let q9 := Tropic.Op.inv q3 q4
     let q10 := q7 / q4
     have q11 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 6 (Scale.R.val
       (Flag.over Z X)) 13 rfl rfl
     have q12 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 5 (Scale.R.val
       (Flag.over X Y)) 13 rfl rfl
     have q13 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 7 (Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) 13 rfl rfl
     have q14 := @Eq.refl (Hy ℝ) (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))
     have q15 := Tropic.Op.subRow q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))
     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 8 _ 13 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q3 _ 2 q7 13 rfl rfl) q15
     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ q16
     have q19 := Tropic.Op.divRow q3 (Scale.R.val (Flag.over Z X)) q4
     have q27 := fun (q23 : Tropic.Good q3 false false q4) => have q24 := (Iff.mpr (Tropic.Step.inv_good q3 q4 q9 rfl false false) q23 :); have q25 := (Iff.mp (Tropic.Step.inv_good q3 q4 q9 rfl true true)
       (Tropic.Step.of_zero _ _ true q24) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (Iff.mp (@RTrop.lt G 0 V.unit)
                                                 (@pos G κ C g V)) q25 :)
     have q28 := Tropic.Step.cmp_link q3 (Scale.v G) q4 q8 (@Scale.R.mod G V.unit) q27
     let q32 := Tropic.Step.two q3
     have q36 := fun (q34 : Tropic.Good q3 false false q9) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (Iff.mp (@RTrop.lt G 0 V.unit)
       (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q3 q4 q9 rfl true true) (@Tropic.Step.of_zero q3 q9 _ q34))
     have q39 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 2 q7 13 rfl rfl
     have q40 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 3 q9 13 rfl rfl
     have q41 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 4 q10 13 rfl rfl
     have q48 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 9 (Scale.R.val
       (Flag.over Z X) / q4) 13 rfl rfl
     have q49 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 1 q8 13 rfl rfl
     have q50 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q8 (Scale.R.val (Flag.over Z X) / q4)) (@Iff.refl _) e
     have q51 := Tropic.checked q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9) fun h =>
                                        q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val (Flag.over Z X) + Scale.R.val
       (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
     have q55 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 8 (Tropic.Op.sub q3 q7
       (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) 13 rfl rfl
     have q56 := Tropic.Op.leSub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))
     have q57 := @Iff.mp (q7 ≤ Scale.R.val (Flag.over Z X + Flag.over X Y)) (Tropic.Good q3 true true (Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y)))) q56 (@Iff.mp _ _ (@RTrop.le G _ _)
       (@Flag.over_triangle G κ C _ Z X Y))
     have q60 := @Iff.mp _ (Tropic.Good q3 true false q7) (@RTrop.le G 0 (Flag.over Z Y)) (@Flag.over_nonneg G κ C V.carrier Z Y)
     have q71 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9)
                                           fun h => q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val
       (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) 0 (Scale.R.val
       (Flag.over X Y) / q4) 13 rfl rfl
     have q72 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v g) q8 (Scale.R.val (Flag.over X Y) / q4)) (@Iff.refl _) h
     have q73 := Tropic.checked q3 ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9) fun h =>
                                        q10))) (Tropic.fork q3 6 (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val (Flag.over Z X) + Scale.R.val
       (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7 (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))))) 13 rfl rfl
     have q75 := fun (q1 : ¬Tiny V (Flag.over Z Y)) => have q22 := (fun (q21 : ¬Tropic.Cmp q3 (Scale.v g) q8 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q31 := (fun (q20 : Tropic.Good q3 false false q7) =>
       have q29 := (Tropic.Step.prod_left q3 q7 q9 q10 (Tropic.Op.divRow q3 q7 q4) q20 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q28 q29 :) :); have q38 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q22) q28 :); have q42 := (Tropic.Mag.ofMul _ _ _ _ q39 _ _ q40 _ _ q41 (Tropic.Op.divRow q3 q7 q4) q38 :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q3 _ 1 q8 13 rfl rfl) _ _ q41
       (Classical.byContradiction q22) q28 (Tropic.Mag.rootMark q3 (Scale.v g)) :); have q44 := (Tropic.Mag.ofUnit q3
       ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9) fun h => q10))) (Tropic.fork q3 6
       (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7
       (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) (Scale.v g) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) q42 :); have q53 := (fun (q18 : Tropic.Promo q3 true q7 (Scale.R.val (Flag.over Z X))) => have q33 := (Tropic.Step.cmp_link _ q32 _ _ (Tropic.Step.promo_cmp _ _ _ _ q18) q31 :);
       have q37 := (Tropic.Step.prod_nz _ (Scale.R.val (Flag.over Z X)) _ (Scale.R.val (Flag.over Z X) / q4) q19 q33 q36 :); have q45 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q3 _ _
       (@Tropic.Mag.ofMul q3 _ _ _ q11 q9 _ q40 _ _ (@Tropic.spot_intro q3 _ 9 _ 13 rfl rfl) q19 q37)) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q3 _ _ q32 q7 _ q39 _ _ q11 (Tropic.Step.promo_cmp _ _ _ _ q18) q31
       (@Tropic.Mag.twoMark q3 _)) :); have q47 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q46 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q49 q50 q37 _ q47 q51 :); (Tropic.Mag.finish _ _ q52 :) :);
       have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q11 q53) :); have q63 := (fun (q59 : Tropic.Good q3 true true q7) =>
       have q61 := (Tropic.Step.prod_left q3 q7 q9 q10 (Tropic.Op.divRow q3 q7 q4) (Tropic.Step.sign_zero _ _ q60 q59) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q28 q61 :) :); have q65 := (fun
       (q6 : ¬Tropic.Promo q3 true q7 (Scale.R.val (Flag.over X Y))) => have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofNotPromo q3 _ q7 _ _ _ q12 q6) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q55 q57) :); (Tropic.Lin.finish q3
       ({ base := 13, env := Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Scale.R.val (Flag.over X Y) / q4) fun h => q8) (Tropic.fork q3 2 (fun h => q7) (Tropic.fork q3 3 (fun h => q9) fun h => q10))) (Tropic.fork q3 6
       (Tropic.fork q3 5 (fun h => Scale.R.val (Flag.over X Y)) fun h => Scale.R.val (Flag.over Z X)) (Tropic.fork q3 7 (fun h => Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y)) (Tropic.fork q3 8 (fun h => Tropic.Op.sub q3 q7
       (Scale.R.val (Flag.over Z X) + Scale.R.val (Flag.over X Y))) fun h => Scale.R.val (Flag.over Z X) / q4))) }) true q7 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q3 _ 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 13 8)) (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 8))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q58) 0 (@Tropic.checked q3 _ _ 13 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65) :);
       have q67 := (Tropic.Step.prod_nz q3 (Scale.R.val (Flag.over X Y)) q9 (Scale.R.val (Flag.over X Y) / q4) q5 (Tropic.Step.cmp_link _ q32 _ _ q66 q31) q36 :); have q68 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q3 _ _
       (@Tropic.Mag.ofMul q3 _ _ _ q12 q9 _ q40 _ _ (@Tropic.spot_intro q3 _ 0 _ 13 rfl rfl) q5 q67)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.weak q3 _ _ q32 q7 _ q39 _ _ q12 q66 q31 (@Tropic.Mag.twoMark q3 _)) :);
       have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q69 :); have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ q71 _ _ q49 q72 q67 _ q70 q73 :); (Tropic.Mag.finish _ _ q74 :)
     exact Classical.byContradiction q75)

theorem show_eq : V.showFlag X hx = V.showFlag Y hy ↔ V.Tiny (X.d₁ Y) := by
  rw [le_antisymm_iff,V.show_le,V.show_le,Flag.d₁]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Flag.over X Y + Flag.over Y X
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val (Flag.over Y X)
   let q8 := Scale.R.val V.unit
   let q10 := Tropic.Step.two q6
   let q11 := Scale.R.val (Flag.over X Y)
   let q12 := q11 + q7
   let q16 := Tropic.Step.one q6
   let q17 := Scale.R.val q2 / q8
   let q21 := Tropic.Op.inv q6 q8
   have q25 := fun (q20 : Tropic.Good q6 false false q8) => have q22 := (Iff.mpr (Tropic.Step.inv_good q6 q8 q21 rfl false false) q20 :); have q23 := (Iff.mp (Tropic.Step.inv_good q6 q8 q21 rfl true true)
     (Tropic.Step.of_zero _ _ true q22) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q8) (Iff.mp (@RTrop.lt G 0 V.unit)
                                               (@pos G κ C g V)) q23 :)
   have q26 := Tropic.Step.cmp_link q6 (Scale.v G) q8 q16 (@Scale.R.mod G V.unit) q25
   have q32 := fun (q30 : Tropic.Good q6 false false q21) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q8) (Iff.mp (@RTrop.lt G 0 V.unit)
     (@pos G κ C g V)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q8 q21 rfl true true) (@Tropic.Step.of_zero q6 q21 _ q30))
   let q33 := q11 / q8
   let q35 := q7 / q8
   let q36 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q17) fun h => q16) (Tropic.fork q6 2 (fun h => q7) fun h => q21)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q35)
     fun h => q12) (Tropic.fork q6 6 (fun h => q33) fun h => q11)) }
   have q42 := Tropic.checked q6 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot
     (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
   have q61 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q11 _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q12 _
     (@Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) rfl))
   have q62 := @Iff.mp _ (Tropic.Good q6 true false q11) (@RTrop.le G 0 (Flag.over X Y)) (@Flag.over_nonneg G κ C V.carrier X Y)
   have q63 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q62
   have q70 := @Iff.mp _ (Tropic.Good q6 true false q7) (@RTrop.le G 0 (Flag.over Y X)) (@Flag.over_nonneg G κ C V.carrier Y X)
   have q71 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q70
   have q91 := Iff.refl (¬Grow (Scale.v g) 1 (Scale.R.val (rel V (Flag.over X Y))))
   have q140 := fun (q1 : ¬(Tiny V (Flag.over X Y) ∧ Tiny V (Flag.over Y X) ↔ Tiny V q2)) => have q57 := (fun (q4 : Tiny V (Flag.over X Y) ∧ Tiny V (Flag.over Y X)) => have q19 := (fun (q15 : ¬Tropic.Cmp q6 (Scale.v g) q16 q17) => q1
     (@Tropic.Op.iffPos _ _ q4 (@Iff.mpr _ _ (@Iff.refl _) q15)) :); have q29 := (fun (q14 : Tropic.Good q6 false false q12) => have q27 := (Tropic.Step.prod_left q6 q12 q21 q17 (Tropic.Op.divRow q6 q12 q8) q14 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q26 q27 :) :); have q41 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q16 q33) (@Iff.refl _) (And.left q4) :); have q44 := (fun (q13 : Tropic.Cmp q6 q10 q12 q11) =>
     have q34 := (Tropic.Step.prod_nz q6 q11 q21 q33 (Tropic.Op.divRow q6 q11 q8) (Tropic.Step.cmp_link _ _ _ _ q13 q29) q32 :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl) (Tropic.Op.divRow q6 q11 q8) q34 :); have q38 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (Tropic.Mag.negUnit _ _ _ q37) :);
     have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.ofMul q6 q36 q12 _ (@Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q17 _
     (@Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Tropic.Op.divRow q6 q12 q8) (@Tropic.Step.cmp_link q6 _ q16 q17 (Classical.byContradiction q19) q26))) :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q6 q36 _ _
     (@Tropic.Mag.weak q6 q36 _ _ q16 _ (@Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q17 _ (@Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Classical.byContradiction q19) q26 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q36 _ q10 q12 _
     (@Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q11 _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q13 q29 (@Tropic.Mag.twoMark q6 _))) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q41 q34 _ q40 q42 :); (Tropic.Mag.finish _ _ q43 :) :); have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q44 :); have q50 := (fun
     (q9 : ¬Tropic.Cmp q6 q10 q12 q7) => have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q9 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) q45
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q12 _ (@Tropic.Lin.radd q6 _ q11 _ (@Tropic.spot_intro q6 _ 7 q11 13 rfl rfl) q7 _
     (@Tropic.spot_intro q6 _ 2 q7 13 rfl rfl) q12 _ (@Tropic.spot_intro q6 _ 5 q12 13 rfl rfl) rfl)) _ q47 :); (Tropic.Lin.finish q6 q36 false q12 true (Tropic.Pack.spot (Nat.pow 13 5)) (@Tropic.spot_intro q6 _ 5 q12 13 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) q48 0 (@Tropic.checked q6 q36 _ 13 rfl rfl) q29 :) :); have q51 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q29 :);
     have q52 := (Tropic.Step.prod_nz _ q7 _ q35 (Tropic.Op.divRow q6 q7 q8) q51 q32 :); have q53 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ (@Tropic.Mag.negUnit q6 q36 _ (@Tropic.Mag.ofMul q6 q36 q7 _
     (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q35 _ (@Tropic.spot_intro q6 q36 4 q35 13 rfl rfl) (Tropic.Op.divRow q6 q7 q8) q52)) :); have q54 := (Tropic.Mag.plus _ _ _ _ q53 _
     (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.ofMul q6 q36 q12 _ (@Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q17 _ (@Tropic.spot_intro q6 q36 0 q17 13 rfl rfl)
     (Tropic.Op.divRow q6 q12 q8) (@Tropic.Step.cmp_link q6 _ q16 q17 (Classical.byContradiction q19) q26))) :); have q55 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.plus q6 q36 _ _ (@Tropic.Mag.weak q6 q36 _ _ q16 _
     (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q17 _ (@Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Classical.byContradiction q19) q26 (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 q36 _ q10 q12 _
     (@Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) (Classical.byContradiction q50) q29 (@Tropic.Mag.twoMark q6 _))) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ q4)) q52 _ q55 (@Tropic.checked q6 q36 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :); have q58 := (fun
     (q3 : ¬¬Grow (Scale.v g) 1 (Scale.R.val (rel V q2))) => q1 (Tropic.Op.iffNeg _ (Tiny V q2) q57 q3) :); have q59 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q16 q17) (@Iff.refl _) (Classical.byContradiction q58) :); have q90 := (fun
     (q68 : Tropic.Cmp q6 (Scale.v g) q16 q33) => have q77 := (fun (q75 : Tropic.Good q6 true true q11) => have q76 := (Tropic.Step.prod_left q6 q11 q21 q33 (Tropic.Op.divRow q6 q11 q8) (Tropic.Step.sign_zero _ _ q62 q75) :);
     (Tropic.Step.cmp_link _ _ _ _ q68 q26 q76 :) :); have q79 := (fun (q69 : ¬Tropic.Promo q6 true q11 q12) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q69 :);
     have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 2)) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q72 :); have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q36 _ q11 _
     (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q11 _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q12 _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) rfl))) _ q73 :);
     (Tropic.Lin.finish q6 q36 true q11 true (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
     (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q74 0
     (@Tropic.checked q6 q36 _ 13 rfl rfl) q77 :) :); have q80 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79) :); have q83 := (fun (q81 : Tropic.Good q6 false false q11) =>
     have q82 := (Tropic.Step.prod_left q6 q11 q21 q33 (Tropic.Op.divRow q6 q11 q8) q81 :); (Tropic.Step.cmp_link _ _ _ _ q68 q26 q82 :) :); have q84 := (Tropic.Step.prod_nz q6 q12 q21 q17 (Tropic.Op.divRow q6 q12 q8)
     (Tropic.Step.cmp_link _ q10 _ _ q80 q83) q32 :); have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl) q68 q26 (Tropic.Mag.rootMark q6 (Scale.v g)) :);
     have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.ofMul q6 q36 q11 _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q33 _
     (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl) (Tropic.Op.divRow q6 q11 q8) (@Tropic.Step.cmp_link q6 _ q16 q33 q68 q26))) _ q85 :); have q87 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q80 q83 (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.negUnit q6 q36 _ (@Tropic.Mag.ofMul q6 q36 q12 _
     (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Tropic.Op.divRow q6 q12 q8) q84))) _ q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q59 q84 _ (Tropic.Mag.plus _ _ _ _ q86 _ q88) (@Tropic.checked q6 q36 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :);
     have q92 := (@Iff.mpr _ (¬Tropic.Cmp q6 (Scale.v g) q16 q33) q91 q90 :); have q123 := (fun (q67 : ¬Tropic.Cmp q6 (Scale.v g) q16 q35) => have q93 := (@And.intro (Tiny V (Flag.over X Y)) (Tiny V (Flag.over Y X)) q92 (@Iff.mpr _ _
     (@Iff.refl _) q67) :); have q94 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v g) q16 q35) (@Iff.refl _) (And.right q93) :); have q100 := (fun (q98 : ¬Tropic.Cmp q6 (Scale.v g) q16 q17) => q1 (@Tropic.Op.iffPos _ _ q93 (@Iff.mpr _ _
     (@Iff.refl _) q98)) :); have q103 := (fun (q97 : Tropic.Good q6 false false q12) => have q101 := (Tropic.Step.prod_left q6 q12 q21 q17 (Tropic.Op.divRow q6 q12 q8) q97 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q100) q26 q101 :) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) q26 :); have q107 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) _ _
     (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Tropic.Op.divRow q6 q12 q8) q106 :); have q108 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _ q107 :); have q111 := (fun
     (q96 : Tropic.Cmp q6 q10 q12 q11) => have q104 := (Tropic.Step.prod_nz q6 q11 q21 q33 (Tropic.Op.divRow q6 q11 q8) (Tropic.Step.cmp_link _ _ _ _ q96 q103) q32 :); have q105 := (Tropic.Mag.ofUnit _ _ (Scale.v g) _
     (@Tropic.Mag.negUnit q6 q36 _ (@Tropic.Mag.ofMul q6 q36 q11 _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q33 _ (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl)
     (Tropic.Op.divRow q6 q11 q8) q104)) :); have q109 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q105 _ q108) _ (@Tropic.Mag.plus q6 q36 _ _ (@Tropic.Mag.weak q6 q36 _ _ q16 _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q17 _
     (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl) (Classical.byContradiction q100) q26 (Tropic.Mag.rootMark q6 (Scale.v g))) _ (@Tropic.Mag.weak q6 q36 _ q10 q12 _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q11 _
     (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q96 q103 (Tropic.Mag.twoMark q6 (Scale.v g)))) :); have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 6 q33 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl)
     (@Iff.mp _ _ q91 (@And.left _ _ q93)) q104 _ q109 q42 :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q111 :); have q117 := (fun
     (q95 : ¬Tropic.Cmp q6 q10 q12 q7) => have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q95 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 7))) q112 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q36 _ q12 _ (@Tropic.Lin.radd q6 q36 q11 _
     (Tropic.spot_intro q6 q36 7 q11 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q12 _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) rfl)) _ q114 :); (Tropic.Lin.finish q6 q36 false q12 true (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) q115 0 (@Tropic.checked q6 q36 _ 13 rfl rfl) q103 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q117) q103 :); have q119 := (Tropic.Step.prod_nz _ q7 _ q35 (Tropic.Op.divRow q6 q7 q8) q118 q32 :); have q120 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.negUnit q6 q36 _
     (@Tropic.Mag.ofMul q6 q36 q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q35 _ (Tropic.spot_intro q6 q36 4 q35 13 rfl rfl) (Tropic.Op.divRow q6 q7 q8) q119))) _ q108 :);
     have q121 := (Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.plus q6 q36 _ _ (@Tropic.Mag.weak q6 q36 _ _ q16 _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl)
     (Classical.byContradiction q100) q26 (Tropic.Mag.rootMark q6 (Scale.v g))) _ (@Tropic.Mag.weak q6 q36 _ q10 q12 _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl)
     (Classical.byContradiction q117) q103 (Tropic.Mag.twoMark q6 (Scale.v g)))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 4 q35 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) q94 q119 _ q121
     (@Tropic.checked q6 q36 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q122 :) :); have q126 := (fun (q66 : Tropic.Good q6 true true q7) => have q124 := (Tropic.Step.prod_left q6 q7 q21 q35 (Tropic.Op.divRow q6 q7 q8)
     (Tropic.Step.sign_zero _ _ q70 q66) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q26 q124 :) :); have q128 := (fun (q60 : ¬Tropic.Promo q6 true q7 q12) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q60 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 7)) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q64 :); (Tropic.Lin.finish q6 q36 true q7 true
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q65) 0 (@Tropic.checked q6 q36 _ 13 rfl rfl) q126 :) :);
     have q129 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q128) :); have q133 := (fun (q130 : Tropic.Good q6 false false q7) => have q131 := (Tropic.Step.prod_left q6 q7 q21 q35 (Tropic.Op.divRow q6 q7 q8) q130 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q123) q26 q131 :) :); have q134 := (Tropic.Step.prod_nz q6 q12 q21 q17 (Tropic.Op.divRow q6 q12 q8) (Tropic.Step.cmp_link _ q10 _ _ q129 q133) q32 :);
     have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 4 q35 13 rfl rfl) (Classical.byContradiction q123) q26 (Tropic.Mag.rootMark q6 (Scale.v g)) :);
     have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 _ _ (@Tropic.Mag.ofMul q6 q36 q7 _ (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q35 _
     (Tropic.spot_intro q6 q36 4 q35 13 rfl rfl) (Tropic.Op.divRow q6 q7 q8) (@Tropic.Step.cmp_link q6 _ q16 q35 (Classical.byContradiction q123) q26))) _ q135 :); have q137 := (Tropic.Mag.weak _ _ _ q10 _ _
     (Tropic.spot_intro q6 q36 2 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q129 q133 (Tropic.Mag.twoMark q6 (Scale.v g)) :); have q138 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q36 _ _
     (@Tropic.Mag.negUnit q6 q36 _ (@Tropic.Mag.ofMul q6 q36 q12 _ (Tropic.spot_intro q6 q36 5 q12 13 rfl rfl) q21 _ (Tropic.spot_intro q6 q36 3 q21 13 rfl rfl) q17 _ (Tropic.spot_intro q6 q36 0 q17 13 rfl rfl)
     (Tropic.Op.divRow q6 q12 q8) q134))) _ q137 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) q59 q134 _ (Tropic.Mag.plus _ _ _ _ q136 _ q138)
     (@Tropic.checked q6 q36 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :)
   exact Classical.byContradiction q140)

theorem show_mono (h : X ≤ Y) : V.showFlag X hx ≤ V.showFlag Y hy := by
  rw [V.show_le,Flag.over_of_le h]; (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     let q4 := Scale.R.val V.unit
                                     have q5 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) _ _ (Tropic.Op.divRow q3 (Tropic.Step.zero q3) q4)
                                       (Tropic.Op.zeroRow q3)
                                     have q6 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 3) (@Tropic.fork q3 (nat_lit 0) (fun (x15 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                       (@Scale.R.val G 0) q4) (fun h => Tropic.Op.inv q3 q4))) 0 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) 3 rfl rfl
                                     have q7 := Tropic.spot_intro q3 (@Tropic.Basis.mk q3 (nat_lit 3) (@Tropic.fork q3 (nat_lit 0) (fun (x15 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                       (@Scale.R.val G 0) q4) (fun h => Tropic.Op.inv q3 q4))) 1 (Tropic.Op.inv q3 q4) 3 rfl rfl
                                     have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q6 _ _ q7 _ _ q5)
                                     have q9 := Tropic.Lin.ofZero _ _ false (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) _ q8
                                     let q11 := Tropic.Step.one q3
                                     have q14 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl true true
                                     have q15 := Tropic.Step.inv_good q3 q4 (Tropic.Op.inv q3 q4) rfl false false
                                     have q18 := fun (q13 : Tropic.Good q3 false false q4) => have q16 := (Iff.mp q14 (Tropic.Step.of_zero _ _ true (Iff.mpr q15 q13)) :);
                                       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q4) (¬Tropic.Good q3 true true q4) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q4) (Iff.mp (@RTrop.lt G 0 V.unit) (@pos G κ C g V)) q16 :)
                                     have q19 := Tropic.Step.cmp_link q3 (Scale.v G) q4 q11 (@Scale.R.mod G V.unit) q18
                                     have q22 := fun (q1 : ¬Tiny V 0) => have q12 := (fun (q10 : @Not (@Tropic.Cmp q3 (Scale.v g) q11 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                                       (@Scale.R.val G 0) q4))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q10) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q12) q19 :);
                                       (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 3 rfl rfl) _ q9 0 (@Tropic.checked q3 _ _ 3 rfl rfl) q20 :)
                                     exact Classical.byContradiction q22)

instance : Law V.Point (Flag.space C).witness :=
  Law.present (fun X p => ∃ hx, V.showFlag X hx = p)

instance : AllLegal V.Point :=
  ⟨fun p => let ⟨X,hx,e⟩ := V.show_surj p; legal_present (legal_all X) ⟨hx,e⟩⟩

theorem legal_showFlag : Legal (@showFlag G g κ C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Chart C g), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Obj.Flag (x i).carrier), Plot x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Flag.Fits (x_1 i) g), Plot x_2 → Plot fun i => showFlag (x i) (x_1 i)
    (x_2 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j))
    (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun I v hv x hx f hf => (?_ : Plot fun i => showFlag (v i) (x i) (f i))
  exact (plot_present _ _).mpr ⟨_,hx,fun i => ⟨f i,rfl⟩⟩

theorem exists_showFlag {I : NSA.Obj} [Testable I] {v : I → C.Chart g}
    {p : ∀ i, (v i).Point} (h : Legal p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Legal x ∧ ∃ hx : ∀ i, (x i).Fits g,
      p = fun i => (v i).showFlag (x i) (hx i) := by
  obtain ⟨x,l,e⟩ := (legal_family_present_iff _ p).mp h
  choose hx k using e
  exact ⟨x,l,hx,(funext k).symm⟩

end OAI.NumberTheory.RankCircuits.HX.Chart
