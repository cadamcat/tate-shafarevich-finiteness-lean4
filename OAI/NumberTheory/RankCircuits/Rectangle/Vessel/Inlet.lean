-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Fill
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Tide

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

lemma floodArc {s : Slot} {L : z.soil p} {Y : z.Stage} {f : z.Vy x p ⟶ₕ Y.obj}
    (hx : z.Width x)
    (model : Model Y (z.stroke 6 ◃ L) (z.stroke 2 ◃ L))
    (sign : Paints (z.stageY p x) Y f (z.stroke 6 ◃ L) 1)
    (earth : z.earth ≤ L)
    (gen : L ≤ z.stroke 4 ◃ L ⊔ z.earth)
    (off : ∀ c : z.Cell p, ¬ c.Lit s → ∀ u : z.yarn c, u ∈ₗ z.stroke 6 ◃ L)
    (extra : ∀ y j, z.Width y → z.Digits p j y → z.G.res x < z.G.res y →
      ∃ h, 0 < h ∧ ∃ d, z.Plays d h ∧ z.ballast j ◃ L ≤ z.gust d ◃ L) :
    (f.comp (z.lunar p x s.a s.b)).Surjective := by
  have hp := model.hp
  have top : z.stock ≤ z.stroke 2 ◃ L := sup_le model.high (Wind.mono _ earth)
  have cov : z.stroke 6 ◃ L ⊔ z.stock = z.stroke 2 ◃ L := by
    refine le_antisymm (sup_le model.le top) ((Wind.mono _ gen).trans ?_)
    rw [Wind.sup,stroke_two_four]
    exact sup_le_sup le_rfl le_sup_right
  have den : z.tailstock ≤ z.stroke 6 ◃ L := by
    refine sup_le model.low ?_
    rw [stroke_two_four]; exact Wind.mono _ earth
  apply z.tide hp hx
  intro y hy lt
  have mk : CanDraw _ _ _ _ _ _ 1 :=
    ⟨z.master_fitsY hp hy.strip,model,Rod.sends_one.mpr den,Rod.sends_one.mpr top⟩
  refine ⟨mk.draw,?_,?_⟩
  · have l : x ≤ₐ[z.G.v] y := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _
                                  let q2 := z.toSettings
                                  let q3 := q2.G
                                  let q4 := Scale.v q3
                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                  let q8 := Tropic.Step.one q7
                                  let q9 := q2.bar
                                  have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q9 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  let q11 := Scale.v q2.r
                                  have q12 := Tropic.Step.cmp_link q7 q11 q9 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                  have q13 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (d z.toParams)) q11) (Scale.v q2.h)) q4)
                                  have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                  let q15 := Scale.R.val (Scale.res q3 y)
                                  let q16 := y - q15
                                  let q17 := max (x - y) 0
                                  let q18 := Tropic.Op.sub q7 q17 (Tropic.Step.zero q7)
                                  let q19 := Scale.R.val (Scale.res q3 x)
                                  let q20 := x - q19
                                  let q21 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q16) fun h => q8) (Tropic.fork q7 2 (fun h => q17) fun h => q18))
                                                                     (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q9) fun h => Scale.v q2.h) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 (Scale.v q2.h)) (Tropic.fork q7 7 (fun h => q4)
                                                                     fun h => Tropic.Step.cost q7 q4)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => y) fun h => x - y) (Tropic.fork q7 11 (fun h => x) fun h =>
                                    Tropic.Op.sub q7 q17 (x - y))) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q15 q19) (Tropic.fork q7 15 (fun h => q19) (Tropic.fork q7 16 (fun h => q15)
                                    fun h => q20)))) }
                                  have q22 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 q9 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                    (Tropic.Mag.rightMark _ _ _ _ q14)
                                  have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q12 _ q22
                                    (@Tropic.checked q7 q21 _ 25 rfl rfl)
                                  have q24 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                  have q25 := @Iff.mp _ (¬Tropic.Cmp q7 q11 (Scale.v q2.h) q8) (@Iff.refl _) (And.left (And.right q24))
                                  have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl))) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.marked q7 q21 _ _ _
                                    (@Tropic.spot_intro q7 q21 6 _ 25 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ (@Tropic.Mag.weak q7 q21 _ _ _ _ (@Tropic.spot_intro q7 q21 5 _ 25 rfl rfl) _ _
                                    (@Tropic.spot_intro q7 q21 6 _ 25 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q11 _ q8 q25) (@Tropic.Mag.twoMark q7 _)))
                                  have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 5 _ 25 rfl rfl) q25 q12 _ q26 (@Tropic.checked q7 q21 _ 25 rfl rfl)
                                  let q28 := Tropic.Step.two q7
                                  have q29 := Tropic.spot_intro q7 q21 8 (Tropic.Step.cost q7 q4) 25 rfl rfl
                                  have q30 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.h) q4 q8) (@Iff.refl _) (@And.right _ _ (And.right q24))
                                  have q31 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v (d z.toParams)) q11) (Scale.v q2.h)) q4)
                                  have q32 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q7 q21 7 q4 25 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q30) q31
                                  have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ q4 _ (@Tropic.spot_intro q7 q21 8 _ 25 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q4 q13)) _ q32
                                  have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl))) _ q33
                                  have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q4 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q24))) q12 _ q34
                                    (@Tropic.checked q7 q21 _ 25 rfl rfl)
                                  have q36 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q27) q35
                                  have q38 := fun (q5 : ¬Tropic.Cmp q7 q4 y q8) => have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q7 q21 _ q4 q8 _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) y _
                                    (@Tropic.spot_intro q7 q21 9 y 25 rfl rfl) q5 q12 _ (@Tropic.Mag.weak q7 q21 _ _ y _ (@Tropic.spot_intro q7 q21 9 y 25 rfl rfl) q8 _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) (@And.right _ _ hy)
                                    (@Tropic.Step.cmp_z q7 q4 y q8 q5) (@Tropic.Mag.leftMark q7 _ _ q11 q14)) (@Tropic.checked q7 q21 _ 25 rfl rfl)) :); (Tropic.Mag.finish _ _ q37 :)
                                  have q39 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 y) (Classical.byContradiction q38)
                                  have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q4 q8 q16) (@Iff.refl _) q39
                                  have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 10 _ 25 rfl rfl) q17 _
                                    (@Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (@Tropic.Op.subRow q7 q17 _)) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _
                                    (@Tropic.spot_intro q7 q21 13 _ 25 rfl rfl) q17 _ (@Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (@Tropic.Op.subRow q7 q17 _)))
                                  have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 10 _ 25 rfl rfl) y _ (@Tropic.spot_intro q7 q21 9 y 25 rfl rfl) x _
                                    (@Tropic.spot_intro q7 q21 11 x 25 rfl rfl) (@Tropic.Op.subRow q7 x y))) _ q42
                                  have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 15 q19 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 11 x 25 rfl rfl) (Tropic.Op.subRow q7 x q19)
                                  have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q16 _ (@Tropic.spot_intro q7 q21 0 q16 25 rfl rfl) q15 _ (@Tropic.spot_intro q7 q21 16 q15 25 rfl rfl) y _
                                    (@Tropic.spot_intro q7 q21 9 y 25 rfl rfl) (@Tropic.Op.subRow q7 y q15)))
                                  have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 14 _ 25 rfl rfl) q19 _ (@Tropic.spot_intro q7 q21 15 q19 25 rfl rfl) q15 _
                                    (@Tropic.spot_intro q7 q21 16 q15 25 rfl rfl) (@Tropic.Op.subRow q7 q15 q19))) _ q45
                                  have q47 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q46)
                                  have q48 := Tropic.spot_intro q7 q21 13 (Tropic.Step.zero q7) 25 rfl rfl
                                  have q49 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
                                  have q65 := fun (q63 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q15 q19)) => Iff.mp (Tropic.Op.ltNot q7 q19 q15) (@Iff.mp _ _ (@RTrop.lt q3 _ _) lt) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q15 q19)
                                    (@Tropic.Step.sign_cover q7 _ q63))
                                  have q66 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q21 14 _ 25 rfl rfl) (Classical.byContradiction q65)
                                  have q71 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q7 q21 9 y 25 rfl rfl) (@And.left _ _ hy)
                                  have q74 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q18 _ q43) (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q48 q49)
                                  have q101 := Tropic.Lin.ofZero _ _ false q17 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _ q48 q17 _
                                    (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (@Tropic.Op.subRow q7 q17 _)))
                                  have q102 := Tropic.Lin.ofGood _ _ false q17 false _ _ q48 rfl
                                  have q120 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) 25 rfl rfl
                                  have q122 := fun (q1 : ¬AlmostLE q4 x y) => have q56 := (fun (q55 : ¬Tropic.Cmp q7 q4 q8 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q55) :); have q57 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q56) q12 :); have q59 := (fun (q50 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q17 (x - y))) => have q51 := (Tropic.Op.maxComp q7 (x - y) (Tropic.Step.zero q7) q50 :);
                                    have q52 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
                                    (Tropic.Lin.ofGood _ _ false q17 true _ _ q48 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q17 _
                                    (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _ q48 q17 _ (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (@Tropic.Op.subRow q7 q17 _))) _ q53 :);
                                    (Tropic.Lin.finish q7 q21 false q17 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 25 3))))) q54 0 (@Tropic.checked q7 q21 _ 25 rfl rfl) q57 :) :); have q60 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q59) :);
                                    have q61 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q7 q21 12 _ 25 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 13))
                                    (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q48 q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q61 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q71 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 25 12))) q61 :); have q81 := (fun (q75 : Tropic.Good q7 true true q18) => have q76 := (Tropic.Step.sign_zero _ q18 (Tropic.Op.maxY q7 (x - y) (Tropic.Step.zero q7)) q75 :);
                                    have q77 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))
                                    (Tropic.Lin.ofGood _ _ false q17 true _ _ q48 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q17 _
                                    (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _ q48 q17 _ (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (@Tropic.Op.subRow q7 q17 _))) _ q78 :);
                                    (Tropic.Lin.finish q7 q21 false q17 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 25 3))))) q79 0 (@Tropic.checked q7 q21 _ 25 rfl rfl) q57 :) :); have q83 := (fun (q69 : ¬Tropic.Cmp q7 q28 q18 x) => have q70 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                    (Tropic.spot_intro q7 q21 11 x 25 rfl rfl) q69 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q70 _ q72 :); (Tropic.Lin.finish q7 q21 true q18 true
                                    (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12))
                                    (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot
                                    (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) (Tropic.Lin.plus _ _ _ _ _ q74 _ q73) 0 (@Tropic.checked q7 q21 _ 25 rfl rfl) q81 :) :); have q89 := (fun
                                    (q84 : Tropic.Good q7 false false q18) => have q85 := (Tropic.Lin.ofGood _ _ false q17 true _ _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofGood _ _ false q17 true _ _ q48 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q7 q21 _ q17 _ (@Tropic.Lin.radd q7 q21 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _ q48 q17 _ (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl)
                                    (@Tropic.Op.subRow q7 q17 _))) _ q86 :); (Tropic.Lin.finish q7 q21 false q17 true (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) q87 0 (@Tropic.checked q7 q21 _ 25 rfl rfl) q57 :) :); have q90 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q83) q89 :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 11 x 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) (@And.right _ _ hx) q90
                                    (@Tropic.Mag.leftMark q7 _ _ q11 q14) :); have q94 := (fun (q68 : ¬Tropic.Cmp q7 q4 x q8) => have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) _ _
                                    (Tropic.spot_intro q7 q21 11 x 25 rfl rfl) q68 q12 _ q91 (@Tropic.checked q7 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q92) :) :); have q95 := (Tropic.Op.impApp _ _
                                    (@Scale.res_approx q3 x) (Classical.byContradiction q94) :); have q96 := (@Iff.mp _ (¬Tropic.Cmp q7 q4 q8 q20) (@Iff.refl _) q95 :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (Classical.byContradiction q56) q12 (Tropic.Mag.rootMark q7 q4) :); have q106 := (fun
                                    (q100 : ¬Tropic.Cmp q7 q28 q17 q18) => have q103 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) q100 :); have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                    (Nat.pow 25 13)) q102 (Tropic.Pack.spot (Nat.pow 25 3)) q103 :); (Tropic.Lin.finish q7 q21 false q17 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) 0 (@Tropic.checked q7 q21 _ 25 rfl rfl) q57 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q21 2 q17 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) (Classical.byContradiction q106) q57 (Tropic.Mag.twoMark q7 q4) :); have q110 := (fun
                                    (q67 : Tropic.Promo q7 true q18 q20) => have q97 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q67) q89 :); have q99 := (Tropic.Mag.weak _ _ _ q28 _ _
                                    (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q20 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q67) q89 (Tropic.Mag.twoMark q7 q4) :);
                                    have q108 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q99 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 25 rfl rfl) _ _
                                    (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) q96 q97 _ q108 (@Tropic.checked q7 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q21 17 q20 25 rfl rfl) q110 :); have q117 := (fun (q41 : ¬Tropic.Promo q7 false q18 q16) => have q112 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (Tropic.spot_intro q7 q21 0 q16 25 rfl rfl) q41 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q111 (Tropic.Pack.spot (Nat.pow 25 0)) q112 :);
                                    have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 14)) q66 _ q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q47 _ q62) _ q114 :);
                                    (Tropic.Lin.finish q7 q21 true q18 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) (Tropic.Pack.spot (Nat.pow 25 0))))) q115 0
                                    (@Tropic.checked q7 q21 _ 25 rfl rfl) q81 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117) :); have q119 := (Tropic.Mag.plus _ _ _ _ q98 _ (@Tropic.Mag.plus q7 q21 q4 _
                                    (@Tropic.Mag.weak q7 q21 q4 q28 q18 _ (Tropic.spot_intro q7 q21 3 q18 25 rfl rfl) q16 _ (Tropic.spot_intro q7 q21 0 q16 25 rfl rfl) q118 q89 (Tropic.Mag.twoMark q7 q4)) _ q107) :);
                                    have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q16 25 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q8 25 rfl rfl) q40 (Tropic.Step.cmp_link _ q28 _ _ q118 q89) _ q119 q120 :);
                                    (Tropic.Mag.finish _ _ q121 :)
                                  exact Classical.byContradiction q122)
    exact (mk.paints.comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l))) mk.low).eq_same sign model.fits
      (by rw [one_mul,nib_one])
  let j := z.step p y
  have m : z.Digits p j y := z.step_digits hp hy.strip
  obtain ⟨h,pos,d,u,k⟩ := extra y j hy m lt
  have low : z.rim j ≤ z.stroke 6 ◃ L ⊔ z.gust d ◃ z.stroke 2 ◃ L := by
    refine sup_le (model.low.trans le_sup_left) ?_
    rw [wall,Wind.sup,stroke_two_four,Wind.swap (z.gust d)]
    exact sup_le ((Wind.mono _ ((Wind.mono _ earth).trans k)).trans le_sup_right)
      ((Wind.mono _ earth).trans le_sup_left)
  refine flood (z.model_stageY m) model pos u low cov ?_
  have act := (mk.paints.mono le_sup_left).comp (z.sign_lunar m s.a s.b) (Rod.sends_one.mpr low)
  rw [one_mul] at act
  refine act.congr mk.source ?_
  intro c v _
  by_cases hc : c ∈ z.fog s.a s.b
  · rw [Rod.sub_hit,Rod.one_hit,bow,z.prune_on hc,sub_self]; simp
  · exact (off c (Cell.fog_lit.not.mp hc) _).mono le_sup_left

end Boat
end OAI.NumberTheory.RankCircuits.Square
