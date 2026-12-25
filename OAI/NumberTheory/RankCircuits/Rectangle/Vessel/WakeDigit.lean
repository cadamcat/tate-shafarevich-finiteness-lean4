-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Grid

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

variable {s : Slot} {d : z.Pulse p} {t : z.G.R}

/-- Digit test via slot. -/
abbrev levelSlot (s : Slot) (p x) (j : ℕˢ) (t : z.G.R) : (z.stageY p x).Sub :=
  (z.launch s p x).preimage ((z.rowPower s p .canon j).range ⊔
    (z.hull s p .canon).obj.rollIm t)

/-- Corresponding test via arc. -/
abbrev levelArc (s : Slot) (p x) (y : ℝˢ) (t : z.G.R) : (z.stageY p x).Sub :=
  ((z.lunar p y s.a s.b).comp (z.snip p x y)).preimage ((z.stageY p y).obj.rollIm t)

lemma marks_levelArc (s : Slot) (hx : z.Strip x) (hy : z.Digits p j y)
    (u : z.Plays d t) :
    Marks (z.stageY p x) (z.levelArc s p x y t)
      ((z.bow s.a s.b).pull (z.raise (z.grid j d z.earth))) := by
  have f := (z.sign_lunar hy s.a s.b).bow_comp (z.sign_snip hx hy)
  rw [mul_one] at f
  rw [←rim_grid]
  exact f.preimage ((z.model_stageY hy).wind u) le_sup_left

variable (hs : z.Live s) (hx : z.Strip x)
include hs hx

lemma marks_levelSlot (hp : z.Has p) (j) (u : z.Plays d t) :
    Marks (z.stageY p x) (z.levelSlot s p x j t)
      (z.stroke 2 ◃ z.grid j d (z.plain s)) := by
  have r := z.marks_hull_roll hp hs z.valid_canon u
  have l := z.marks_power hp hs z.valid_canon j
  rw [wake_eq] at r l
  have m := z.model_hull hp hs z.valid_canon
  have k := (z.plot_launch hp hs hx).paints.preimage
    (m.sup l le_sup_left (sup_le m.le (z.ballast_le_nat ..)) r le_sup_left
      (sup_le m.le (z.gust_le ..))) (le_sup_left.trans le_sup_left)
  rw [Rod.one_pull,←wake_eq,←wake_eq,wake,wake,←Wind.sup] at k
  rwa [←sup_assoc, sup_eq_left.mpr le_sup_left,sup_assoc] at k

lemma level_le (hy : z.Digits p j y) (u : z.Plays d t) :
    z.levelArc s p x y t ≤ z.levelSlot s p x j t :=
  (z.marks_levelArc s hx hy u).le (z.marks_levelSlot hs hx hy.hp j u)
    (z.pull_grid (z.sea_plain hy.hp hs) j d)

variable {h : ℝˢ}

lemma level_eq (hy : z.Digits p j y) (mh : z.G.Mod h)
    (l : y + h*s.b ≤ₐ[z.G.v] s.t*p.log) :
    z.levelSlot s p x j (z.G.res h) = z.levelArc s p x y (z.G.res h) := by
  rcases le_or_gt (z.G.res h) 0 with n|pos
  · simp [levelSlot,levelArc,rollIm_nonpos' _ n]
  obtain ⟨d,u,k⟩ := z.pulse_low (p := p) hs mh pos (x := z.ask p s - z.fare p j)
    (by (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         let q2 := z.toParams
         let q3 := q2.toSettings
         let q4 := Scale.v q3.G
         let q5 := ask q2 p s
         let q6 := fare q2 p (hnatCast j)
         let q7 := q5 - q6
         have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
         let q11 := h * Slot.b s - q7
         let q12 := max q11 0
         let q13 := Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)
         let q14 := Tropic.Step.one q10
         let q15 : (Tropic.Basis q10) := { base := 35, env := Tropic.fork q10 8 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h_1 => max (y + h * Slot.b s - Slot.t s * HPrime.log p) 0) fun h => q14) (Tropic.fork q10 2
                                             (fun h => q12) fun h => q13)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q7) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q3.n) (Tropic.fork q10 6 (fun h => q5)
                                             (Tropic.fork q10 7 (fun h => q11) fun h_1 => h * Slot.b s)))) (Tropic.fork q10 12 (Tropic.fork q10 10 (Tropic.fork q10 9 (fun h => Tropic.Op.sub q10 q12 q11) fun h => Tropic.Step.zero q10)
           (Tropic.fork q10 11 (fun h => q6 - y) fun h => y)) (Tropic.fork q10 14 (Tropic.fork q10 13 (fun h => q5 - Slot.t s * HPrime.log p) fun h => Slot.t s * HPrime.log p) (Tropic.fork q10 15 (fun h_1 => y + h * Slot.b s)
           (Tropic.fork q10 16 (fun h_1 => y + h * Slot.b s - Slot.t s * HPrime.log p) fun h_1 => Tropic.Op.sub q10 (max (y + h * Slot.b s - Slot.t s * HPrime.log p) 0) (y + h * Slot.b s - Slot.t s * HPrime.log p))))) }
         have q16 := Tropic.spot_intro q10 q15 5 (hintCast (hnatCast j) * HPrime.log p / hnatCast q3.n) 35 rfl rfl
         have q17 := Tropic.Op.subRow q10 q5 (hintCast (hnatCast j) * HPrime.log p / hnatCast q3.n)
         have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 4 q7 35 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro q10 q15 6 q5 35 rfl rfl) q17
         have q19 := Tropic.spot_intro q10 q15 8 (h * Slot.b s) 35 rfl rfl
         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 7 q11 35 rfl rfl) _ _ (Tropic.spot_intro q10 q15 4 q7 35 rfl rfl) _ _ q19 (Tropic.Op.subRow q10 (h * Slot.b s) q7)
         have q21 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzNeg _ _ _ q20)
         have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 9 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q10 q15 7 q11 35 rfl rfl) q12 _ (@Tropic.spot_intro q10 q15 2 q12 35 rfl rfl)
           (@Tropic.Op.subRow q10 q12 q11)) _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 q13 _ (@Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 10 _ 35 rfl rfl) q12 _
           (@Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 11 _ 35 rfl rfl) y _ (@Tropic.spot_intro q10 q15 12 y 35 rfl rfl) _ _ q16 (@Tropic.Op.subRow q10 _ y)) _ (@Tropic.Lin.rzNeg q10 q15 _
           (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 13 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 14 _ 35 rfl rfl) q5 _ (Tropic.spot_intro q10 q15 6 q5 35 rfl rfl) (@Tropic.Op.subRow q10 q5 _)))
         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 16 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 14 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 15 _ 35 rfl rfl)
           (@Tropic.Op.subRow q10 _ _)) _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 17 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 16 _ 35 rfl rfl) _ _
           (@Tropic.spot_intro q10 q15 0 _ 35 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
         have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 y _ (@Tropic.spot_intro q10 q15 12 y 35 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro q10 q15 15 _ 35 rfl rfl) rfl)) _ q24
         have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
         have q27 := Tropic.spot_intro q10 q15 10 (Tropic.Step.zero q10) 35 rfl rfl
         have q28 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
         have q29 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q27 (Tropic.Step.of_zero _ _ false q28)
         have q37 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v (d q2)) q3.bar q14) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
         have q38 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q3.bar q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
         let q53 := Tropic.Step.two q10
         have q74 := Tropic.Lin.ofGood _ _ true q13 false _ _ (@Tropic.spot_intro q10 q15 17 _ 35 rfl rfl) (@Tropic.Op.maxX q10 _ _)
         have q88 := Tropic.spot_intro q10 q15 0 (max (y + h * Slot.b s - Slot.t s * HPrime.log p) 0) 35 rfl rfl
         have q89 := @Iff.mp _ (¬Tropic.Cmp q10 q4 q14 (max (y + h * Slot.b s - Slot.t s * HPrime.log p) 0)) (@Iff.refl _) l
         have q90 := Tropic.checked q10 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) 35 rfl rfl
         have q92 := fun (q1 : ¬AlmostLE q4 (h * Slot.b s) q7) => have q36 := (fun (q35 : ¬Tropic.Cmp q10 q4 q14 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q35) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction q36) q38 :); have q41 := (fun (q30 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q12 q11)) => have q31 := (Tropic.Op.maxComp q10 q11 (Tropic.Step.zero q10) q30 :);
           have q32 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) q31 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
           (Tropic.Lin.ofGood _ _ false q12 true _ _ q27 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q15 _ q12 _ (@Tropic.Lin.radd q10 q15 q13 _
           (@Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ q27 q12 _ (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (@Tropic.Op.subRow q10 q12 _))) _ q33 :); (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 35 2))
           (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q34 0 (@Tropic.checked q10 q15 _ 35 rfl rfl) q39 :) :); have q42 := (Tropic.Step.of_zero _ _ true
           (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q10 q15 9 _ 35 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q29 (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 35 9))) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q26) _ q44 :); have q52 := (fun (q47 : Tropic.Good q10 false false q13) =>
           have q48 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
           (Tropic.Lin.ofGood _ _ false q12 true _ _ q27 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q15 _ q12 _ (@Tropic.Lin.radd q10 q15 q13 _
           (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ q27 q12 _ (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (@Tropic.Op.subRow q10 q12 _))) _ q49 :); (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 35 2))
           (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q50 0 (@Tropic.checked q10 q15 _ 35 rfl rfl) q39 :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q10 q15 1 q14 35 rfl rfl) _ _ (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (Classical.byContradiction q36) q38 (Tropic.Mag.rootMark q10 q4) :); have q61 := (fun (q56 : ¬Tropic.Cmp q10 q53 q12 q13) =>
           have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
           (Tropic.Lin.ofGood _ _ false q12 true _ _ q27 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q15 _ q12 _ (@Tropic.Lin.radd q10 q15 q13 _
           (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ q27 q12 _ (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (@Tropic.Op.subRow q10 q12 _))) _ q58 :); (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 35 2))
           (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q59 0 (@Tropic.checked q10 q15 _ 35 rfl rfl) q39 :) :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) _ _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) (Classical.byContradiction q61) q39 (Tropic.Mag.twoMark q10 q4) :); have q65 := (fun (q46 : Tropic.Promo q10 true q13 (q6 - y)) =>
           have q54 := (Tropic.Step.cmp_link _ q53 _ _ (@Tropic.Step.promo_cmp q10 q13 _ _ q46) q52 :); have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q15 q4 q53 q13 _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _
           (@Tropic.spot_intro q10 q15 11 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q10 q13 _ _ q46) q52 (@Tropic.Mag.twoMark q10 q4)) _ q62 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 11 _ 35 rfl rfl) _ _
           (Tropic.spot_intro q10 q15 1 q14 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Digits.approx q2 p j y hy)) q54 _ (Tropic.Mag.plus _ _ _ _ q55 _ q63) (@Tropic.checked q10 q15 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :);
           have q66 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 11 _ 35 rfl rfl) q65 :); have q70 := (fun (q67 : Tropic.Promo q10 false q13 (q5 - Slot.t s * HPrime.log p)) => have q68 := (Tropic.Mag.plus _ _ _ _ q55 _
           (@Tropic.Mag.plus q10 q15 q4 _ (@Tropic.Mag.weak q10 q15 q4 q53 q13 _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 13 _ 35 rfl rfl) (@Tropic.Step.promo_cmp q10 q13 _ _ q67) q52
           (Tropic.Mag.twoMark q10 q4)) _ q62) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 13 _ 35 rfl rfl) _ _ (Tropic.spot_intro q10 q15 1 q14 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx q2 p
           (@Digits.hp q2 p j y hy) s)) (@Tropic.Step.cmp_link q10 q53 q13 _ (@Tropic.Step.promo_cmp q10 q13 _ _ q67) q52) _ q68 (@Tropic.checked q10 q15 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :);
           have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 13 _ 35 rfl rfl) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 11))) q66 (Tropic.Pack.spot
           (Nat.pow 35 13)) q71 :); have q83 := (fun (q77 : Tropic.Good q10 true true q13) => have q78 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q10 q11 (Tropic.Step.zero q10)) q77 :);
           have q79 := (Tropic.Lin.ofGood _ _ false q12 true _ _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10)))
           (Tropic.Lin.ofGood _ _ false q12 true _ _ q27 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q15 _ q12 _ (@Tropic.Lin.radd q10 q15 q13 _
           (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ q27 q12 _ (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (@Tropic.Op.subRow q10 q12 _))) _ q80 :); (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 35 2))
           (Tropic.spot_intro q10 q15 2 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) q81 0 (@Tropic.checked q10 q15 _ 35 rfl rfl) q39 :) :); have q85 := (fun
           (q8 : ¬Tropic.Promo q10 true q13 (max (y + h * Slot.b s - Slot.t s * HPrime.log p) 0)) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q15 0 _ 35 rfl rfl) q8 :); have q75 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) q73 (Tropic.Pack.spot (Nat.pow 35 17)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ q45 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) :); (Tropic.Lin.finish q10 q15 true q13 true
           (Tropic.Pack.spot (Nat.pow 35 3)) (@Tropic.spot_intro q10 _ 3 q13 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 4)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 7))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 35 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 11)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16))
           (Tropic.Pack.spot (Nat.pow 35 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.spot (Nat.pow 35 17))))) q76 0
           (@Tropic.checked q10 q15 _ 35 rfl rfl) q83 :) :); have q86 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.plus q10 q15 q4 _
           (@Tropic.Mag.weak q10 q15 q4 q53 q13 _ (Tropic.spot_intro q10 q15 3 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q10 q15 0 _ 35 rfl rfl) q86 q52 (Tropic.Mag.twoMark q10 q4)) _ q62) :);
           have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q88 _ _ (Tropic.spot_intro q10 q15 1 q14 35 rfl rfl) q89 (Tropic.Step.cmp_link _ q53 _ _ q86 q52) _ q87 q90 :); (Tropic.Mag.finish _ _ q91 :)
         exact Classical.byContradiction q92))
  refine le_antisymm ?_ (z.level_le hs hx hy u)
  rw [← inf_top_eq (z.levelSlot ..)]
  exact ((z.marks_levelSlot hs hx hy.hp j u).inf (z.master_fitsY hy.hp hx).marks_top).le
    (z.marks_levelArc s hx hy u) (z.stock_grid (z.sea_plain hy.hp hs) j d (fun c g => le_sub_iff_add_le'.mp (k c g)))

lemma level_slot (hp : z.Has p) (hy : z.Strip y) (mh : z.G.Mod h)
    (l : s.t*p.log + h*s.b ≤ₐ[z.G.v] y) :
    z.levelArc s p x y (z.G.res h) ≤
      (z.launch s p x).preimage ((z.hull s p .canon).obj.rollIm (z.G.res h)) := by
  rcases le_or_gt (z.G.res h) 0 with n|pos
  · simp [rollIm_nonpos' _ n]
  have u := z.plays_of_beats (z.beats_pulse (show 0 ≤ h by (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1 _
                                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                            let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                            let q5 := z.toSettings
                                                            let q6 := q5.G
                                                            let q7 := Scale.R.val (Scale.res q6 h)
                                                            let q8 := h - q7
                                                            let q9 := Tropic.Step.one q4
                                                            let q10 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q6 0) q7
                                                            let q11 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q8) (Tropic.fork q4 1 (fun h => q9) fun h => q10)) (Tropic.fork q4 3 (fun h => q7)
                                                              (Tropic.fork q4 4 (fun h_1 => h) fun h => Tropic.Step.zero q4)) }
                                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q11 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 4 h 9 rfl rfl)
                                                              (Tropic.Op.subRow q4 h q7)
                                                            have q13 := Tropic.Lin.ofZero _ _ true h _ (Tropic.Lin.rzNeg _ _ _ q12)
                                                            have q16 := fun (q14 : ¬Tropic.Good q4 true false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q6 0) q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4
                                                              (Tropic.Step.zero q4) q7) (@Iff.mp _ _ (@RTrop.lt q6 _ _) pos) (Tropic.Step.sign_cover _ _ q14)
                                                            have q17 := Tropic.Lin.ofGood _ _ _ h _ _ _ (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) (Classical.byContradiction q16)
                                                            let q25 := Tropic.Step.two q4
                                                            let q27 := Scale.v q6
                                                            have q31 := fun (q28 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q6 0) q7) => have q29 := (Tropic.Step.of_zero q4 q7 true (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q7) q28) :);
                                                              (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q6 0) q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@Iff.mp _ _
                                                                 (@RTrop.lt q6 _ _) pos) q29 :)
                                                            have q32 := Tropic.Op.impApp _ _ (@Scale.R.gap q6 _ _) (Iff.mpr (@Iff.refl _) q31)
                                                            have q34 := fun (q26 : ¬Tropic.Cmp q4 q27 q9 q10) => @Iff.mp _ (¬¬Grow q27 1 q10) (@Iff.refl _) q32 (@Iff.mpr _ _ (@Iff.refl _) q26)
                                                            have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.h) q27 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))
                                                            have q36 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) q27 q9 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                            have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 1 q9 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Classical.byContradiction q34) q36
                                                              (Tropic.Mag.rootMark q4 q27)
                                                            have q47 := fun (q45 : Tropic.Good q4 false false q7) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q6 0) q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4
                                                              (Tropic.Step.zero q4) q7) (@Iff.mp _ _ (@RTrop.lt q6 _ _) pos) (Tropic.Step.of_zero q4 q7 true q45)
                                                            have q50 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q4 q11 _ (@Tropic.Lin.radd q4 q11 q10 _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) q7 _
                                                              (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q4 q11 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                                            have q51 := Tropic.spot_intro q4 q11 5 (Tropic.Step.zero q4) 9 rfl rfl
                                                            have q54 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36
                                                            have q56 := fun (q49 : ¬Tropic.Cmp q4 q25 q10 q7) => have q52 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) q49 :);
                                                              have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q10 true _ _ q51 rfl) (Tropic.Pack.spot
                                                              (Nat.pow 9 3)) q52 :); (Tropic.Lin.finish q4 q11 false q10 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q50 _ q53) 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q54 :)
                                                            have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 2 q10 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) (Classical.byContradiction q56) q54
                                                              (Tropic.Mag.twoMark q4 q27)
                                                            have q59 := @Iff.mp _ (¬Tropic.Cmp q4 q27 q9 q8) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q6 h) mh)
                                                            have q60 := Tropic.checked q4 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                                            have q62 := fun (q1 : ¬0 ≤ h) => have q21 := (fun (q2 : ¬Tropic.Promo q4 false h q8) => have q18 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                              (Tropic.spot_intro q4 q11 0 q8 9 rfl rfl) q2 :); have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 3)) q17 (Tropic.Pack.spot (Nat.pow 9 0)) q18 :);
                                                              (Tropic.Lin.finish q4 q11 true h false (Tropic.Pack.spot (Nat.pow 9 4)) (@Tropic.spot_intro q4 _ 4 h 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q19) 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) q1 :) :);
                                                              have q22 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q21) :); have q24 := (fun (q23 : Tropic.Good q4 false false h) => q1
                                                              (Tropic.Step.of_zero q4 h false q23) :); have q39 := (Tropic.Lin.ofGood _ _ true q7 true _ _ (Tropic.spot_intro q4 q11 4 h 9 rfl rfl) (Tropic.Step.sign_cover q4 h q1) :);
                                                              have q44 := (fun (q38 : ¬Tropic.Cmp q4 q25 q7 q8) => have q40 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q11 0 q8 9 rfl rfl) q38 :);
                                                              have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q39 (Tropic.Pack.spot (Nat.pow 9 0)) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ _
                                                              (@Tropic.Lin.ofZero q4 q11 _ q7 _ (Tropic.Lin.rzNeg _ _ _ q12)) _ q41 :); (Tropic.Lin.finish q4 q11 true q7 true (Tropic.Pack.spot (Nat.pow 9 3))
                                                              (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot
                                                              (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot
                                                              (Nat.pow 9 0)))) q42 0 (@Tropic.checked q4 q11 _ 9 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@Iff.mp _ _ (@RTrop.lt q6 _ _) pos)) :) :);
                                                              have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q11 3 q7 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 0 q8 9 rfl rfl) (Classical.byContradiction q44) q47
                                                              (Tropic.Mag.twoMark q4 q27) :); have q58 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q48 _ q57) :); have q61 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                              (Tropic.spot_intro q4 q11 0 q8 9 rfl rfl) _ _ (Tropic.spot_intro q4 q11 1 q9 9 rfl rfl) q59 (Tropic.Step.cmp_link _ q25 _ _ q22 q24) _ q58 q60 :); (Tropic.Mag.finish _ _ q61 :)
                                                            exact Classical.byContradiction q62)) p) mh
  have hy := z.step_digits hp hy
  have k := z.level_le hs hx hy u
  have g := z.power_range_le hp hs z.valid_canon (e := z.step p y) mh
    (by rw [flag_canon,mul_one]; (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 _ _
                                  let q2 := z.toParams
                                  let q3 := q2.toSettings
                                  let q4 := Scale.v q3.G
                                  let q5 : (Hy ℤ) := hnatCast (step q2 p y)
                                  let q6 := fare q2 p q5
                                  let q7 := q6 - Slot.t s * HPrime.log p
                                  have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                  let q11 := Tropic.Step.two q10
                                  let q12 := h * Slot.b s - q7
                                  let q13 := max q12 0
                                  let q14 := Tropic.Op.sub q10 q13 (Tropic.Step.zero q10)
                                  let q16 := Tropic.Step.one q10
                                  let q17 := q6 - y
                                  let q18 : (Tropic.Basis q10) := { base := 31, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q14) fun h => Tropic.Step.zero q10) (Tropic.fork q10 2 (fun h =>
                                                                      q13) fun h_1 => max (Slot.t s * HPrime.log p + h * Slot.b s - y) 0)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q16) fun h => q7) (Tropic.fork q10 6 (fun h =>
                                                                      Slot.t s * HPrime.log p) fun h => hintCast q5 * HPrime.log p / hnatCast q3.n))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => q12) fun h_1 =>
                                    h * Slot.b s) (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 q13 q12) fun h => q17)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => y) fun h_1 => Slot.t s * HPrime.log p + h * Slot.b s)
                                    (Tropic.fork q10 14 (fun h_1 => Slot.t s * HPrime.log p + h * Slot.b s - y) (Tropic.fork q10 15 (fun h_1 => Tropic.Op.sub q10 (max (Slot.t s * HPrime.log p + h * Slot.b s - y) 0)
                                    (Slot.t s * HPrime.log p + h * Slot.b s - y)) fun h => Tropic.Op.sub q10 y (hintCast q5 * HPrime.log p / hnatCast q3.n))))) }
                                  have q19 := Tropic.spot_intro q10 q18 6 (Slot.t s * HPrime.log p) 31 rfl rfl
                                  have q20 := Tropic.spot_intro q10 q18 7 (hintCast q5 * HPrime.log p / hnatCast q3.n) 31 rfl rfl
                                  have q21 := Tropic.Op.subRow q10 (hintCast q5 * HPrime.log p / hnatCast q3.n) (Slot.t s * HPrime.log p)
                                  have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 5 q7 31 rfl rfl) _ _ q19 _ _ q20 q21
                                  have q23 := Tropic.spot_intro q10 q18 9 (h * Slot.b s) 31 rfl rfl
                                  have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro q10 q18 5 q7 31 rfl rfl) _ _ q23 (Tropic.Op.subRow q10 (h * Slot.b s) q7)
                                  have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                  have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 10 _ 31 rfl rfl) q12 _ (Tropic.spot_intro q10 q18 8 q12 31 rfl rfl) q13 _
                                    (@Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (@Tropic.Op.subRow q10 q13 q12)) _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q14 _ (@Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _
                                    (@Tropic.spot_intro q10 q18 1 _ 31 rfl rfl) q13 _ (@Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
                                  have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 q17 _ (@Tropic.spot_intro q10 q18 11 q17 31 rfl rfl) y _ (@Tropic.spot_intro q10 q18 12 y 31 rfl rfl) _ _ q20
                                    (@Tropic.Op.subRow q10 _ y))) _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 _ _ q19 _ _ q23 _ _ (@Tropic.spot_intro q10 q18 13 _ 31 rfl rfl) rfl))
                                  have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 14 _ 31 rfl rfl) y _ (@Tropic.spot_intro q10 q18 12 y 31 rfl rfl) _ _
                                    (@Tropic.spot_intro q10 q18 13 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ y)) _ (@Tropic.Lin.rzNeg q10 q18 _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 15 _ 31 rfl rfl) _ _
                                    (@Tropic.spot_intro q10 q18 14 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 3 _ 31 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                  have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28)
                                  have q30 := Tropic.spot_intro q10 q18 1 (Tropic.Step.zero q10) 31 rfl rfl
                                  have q31 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
                                  have q32 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q30 (Tropic.Step.of_zero _ _ false q31)
                                  have q40 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v (d q2)) q3.bar q16) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                  have q41 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q3.bar q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q40)
                                  have q51 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q10 q18 _ (@Tropic.Lin.radd q10 q18 q17 _ (Tropic.spot_intro q10 q18 11 q17 31 rfl rfl) y _
                                    (@Tropic.spot_intro q10 q18 12 y 31 rfl rfl) _ _ q20 (@Tropic.Op.subRow q10 _ y)) _ (@Tropic.Lin.radd q10 q18 _ _ (@Tropic.spot_intro q10 q18 16 _ 31 rfl rfl) _ _ q20 y _
                                    (@Tropic.spot_intro q10 q18 12 y 31 rfl rfl) (@Tropic.Op.subRow q10 y _)))
                                  have q52 := @Iff.mp (y ≤ q6) (Tropic.Good q10 true true (Tropic.Op.sub q10 y (hintCast q5 * HPrime.log p / hnatCast q3.n))) (@Tropic.Op.leSub q10 y _) (@And.left _ _ (@And.right _ _
                                    (@fare_step_trigger q2 p y)))
                                  have q53 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q10 q18 16 _ 31 rfl rfl) q52
                                  have q54 := Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q53
                                  have q56 := fun (q50 : ¬Tropic.Good q10 true false q17) => Tropic.Lin.finish q10 q18 true q17 false (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q10 q18 11 q17 31 rfl rfl) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) q54 0
                                    (@Tropic.checked q10 q18 _ 31 rfl rfl) q50
                                  have q58 := fun (q49 : Tropic.Promo q10 false q14 q17) => Tropic.Step.promo_sign _ _ _ _ q49 (Classical.byContradiction q56)
                                  have q59 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q18 11 q17 31 rfl rfl) q58
                                  have q61 := Tropic.Lin.ofGood _ _ true q14 false _ _ (@Tropic.spot_intro q10 q18 15 _ 31 rfl rfl) (@Tropic.Op.maxX q10 _ _)
                                  have q82 := Tropic.spot_intro q10 q18 3 (max (Slot.t s * HPrime.log p + h * Slot.b s - y) 0) 31 rfl rfl
                                  have q83 := @Iff.mp _ (¬Tropic.Cmp q10 q4 q16 (max (Slot.t s * HPrime.log p + h * Slot.b s - y) 0)) (@Iff.refl _) l
                                  have q84 := Tropic.checked q10 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) 31 rfl rfl
                                  have q89 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (Tropic.Op.subRow q10 q13 (Tropic.Step.zero q10))
                                  have q92 := fun (q1 : ¬AlmostLE q4 (h * Slot.b s) q7) => have q39 := (fun (q38 : ¬Tropic.Cmp q10 q4 q16 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q42 := (Tropic.Step.cmp_link _ _ _ _
                                    (Classical.byContradiction q39) q41 :); have q44 := (fun (q33 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q13 q12)) => have q34 := (Tropic.Op.maxComp q10 q12 (Tropic.Step.zero q10) q33 :);
                                    have q35 := (Tropic.Lin.ofGood _ _ false q13 true _ _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))
                                    (Tropic.Lin.ofGood _ _ false q13 true _ _ q30 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q18 _ q13 _
                                    (@Tropic.Lin.radd q10 q18 q14 _ (@Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _ q30 q13 _ (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (@Tropic.Op.subRow q10 q13 _))) _ q36 :);
                                    (Tropic.Lin.finish q10 q18 false q13 true (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 31 0))))) q37 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q42 :) :); have q45 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q44) :);
                                    have q46 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q10 q18 10 _ 31 rfl rfl) q45 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 1)) q32 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 31 10))) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q29) _ q47 :); have q70 := (fun (q64 : Tropic.Good q10 true true q14) =>
                                    have q65 := (Tropic.Step.sign_zero _ q14 (Tropic.Op.maxY q10 q12 (Tropic.Step.zero q10)) q64 :); have q66 := (Tropic.Lin.ofGood _ _ false q13 true _ _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) q65 :);
                                    have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q30 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q66 :);
                                    have q68 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q18 _ q13 _ (@Tropic.Lin.radd q10 q18 q14 _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _ q30 q13 _
                                    (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (@Tropic.Op.subRow q10 q13 _))) _ q67 :); (Tropic.Lin.finish q10 q18 false q13 true (Tropic.Pack.spot (Nat.pow 31 2))
                                    (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) q68 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q42 :) :);
                                    have q72 := (fun (q15 : ¬Tropic.Promo q10 true q14 (max (Slot.t s * HPrime.log p + h * Slot.b s - y) 0)) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                    (@Tropic.spot_intro q10 q18 3 _ 31 rfl rfl) q15 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q60 (Tropic.Pack.spot (Nat.pow 31 15)) q61 :);
                                    have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q59 _ q62 :); (Tropic.Lin.finish q10 q18 true q14 true (Tropic.Pack.spot (Nat.pow 31 0)) (@Tropic.spot_intro q10 _ 0 q14 31 rfl rfl)
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 31 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))
                                    (Tropic.Pack.spot (Nat.pow 31 15))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q63) 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q70 :) :); have q73 := (Tropic.Step.promo_cmp _ _ _ _
                                    (Classical.byContradiction q72) :); have q79 := (fun (q74 : Tropic.Good q10 false false q14) => have q75 := (Tropic.Lin.ofGood _ _ false q13 true _ _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) q74 :);
                                    have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q30 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q75 :);
                                    have q77 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q18 _ q13 _ (@Tropic.Lin.radd q10 q18 q14 _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _ q30 q13 _
                                    (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (@Tropic.Op.subRow q10 q13 _))) _ q76 :); (Tropic.Lin.finish q10 q18 false q13 true (Tropic.Pack.spot (Nat.pow 31 2))
                                    (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) q77 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q42 :) :);
                                    have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q18 4 q16 31 rfl rfl) _ _ (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) (Classical.byContradiction q39) q41 (Tropic.Mag.rootMark q10 q4) :);
                                    have q86 := (fun (q8 : Tropic.Cmp q10 q11 q13 q14) => have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.plus q10 q18 q4 _ (@Tropic.Mag.weak q10 q18 q4 q11 q14 _
                                    (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q10 q18 3 _ 31 rfl rfl) q73 q79 (@Tropic.Mag.twoMark q10 q4)) _ (@Tropic.Mag.weak q10 q18 q4 q11 q13 _
                                    (Tropic.spot_intro q10 q18 2 q13 31 rfl rfl) q14 _ (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) q8 q42 (@Tropic.Mag.twoMark q10 q4))) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q82 _ _
                                    (Tropic.spot_intro q10 q18 4 q16 31 rfl rfl) q83 (Tropic.Step.cmp_link _ q11 _ _ q73 q79) _ q81 q84 :); (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                    (Tropic.spot_intro q10 q18 0 q14 31 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q30 rfl)
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q87 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q89) _ q88 :);
                                    (Tropic.Lin.finish q10 q18 false q13 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                       (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 0))))) q90 0 (@Tropic.checked q10 q18 _ 31 rfl rfl) q42 :)
                                  exact Classical.byContradiction q92))
  rwa [levelSlot,sup_of_le_right g] at k

end Boat
end OAI.NumberTheory.RankCircuits.Square
