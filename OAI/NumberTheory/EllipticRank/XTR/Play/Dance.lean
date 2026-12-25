-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Move
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
namespace Deck

/-- Glass move. -/
theorem flash {D : Lab C} {d : Deck E} {r : ℤˢ} (box : d.Box r)
    (n : 0 ≤ r) (m : polish.Mod r) (g : Glass E D (peak G)) :
    ∃ e : Deck D, d.Wed g.cable e ∧ e.Box r ∧ d.Expense e 1 := by
  let R : Reel (peak G) := ⟨r,n,by (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1
                                    let q2 := Scale.v polish
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    let q8 := Q 509000000
                                    have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                      (Tropic.Step.of_zero q5 q8 true q7)
                                    have q11 := Tropic.Step.cmp_link q5 q2 q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                    have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                    have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                                    let q14 := Scale.R.val (Scale.res G q2)
                                    let q15 := q2 - q14
                                    let q16 := Tropic.Step.cost q5 q2
                                    have q17 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 4 (Q 510000000) 9 rfl rfl
                                    have q18 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 1 q6 9 rfl rfl
                                    have q19 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                    have q20 := Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ q18 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q19)
                                    have q21 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) 9 rfl rfl
                                    have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ q17 q13 q11 _ q20 q21
                                    let q24 := Tropic.Step.two q5
                                    have q27 := fun (q25 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q25)
                                    have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 2 q16 9 rfl rfl
                                    have q35 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 3 q2 9 rfl rfl
                                    have q36 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 (Scale.v G))
                                    have q50 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 7 (Tropic.Step.cost q5 q14) 9 rfl rfl
                                    have q51 := Tropic.Mag.marked _ _ _ _ _ q50 (Tropic.Mag.rootMark q5 q14)
                                    have q59 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 6 q14 9 rfl rfl
                                    have q60 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5
                                      (Tropic.fork q5 4 (fun h => Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) 0 q15 9 rfl rfl
                                    have q66 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q18))
                                    have q67 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q34
                                    have q70 := fun (q1 : ¬Grow (Scale.R.val (peak G)) (hintCast r) 1) => have q33 := (fun (q23 : Tropic.Cmp q5 q24 q16 q6) => have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                      (@Tropic.spot_intro q5 _ 2 q16 9 rfl rfl) _ _ q18 q23 q27 (Tropic.Mag.twoMark q5 q14) :); have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q14 _ (@Tropic.Mag.negUnit q5 _ _
                                      (@Tropic.Mag.ofOne q5 _ _ q18))) _ q28 :); have q30 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q16 9 rfl rfl) _ q29 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                      have q31 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q18 m (Tropic.Step.cmp_z q5 q14 (hintCast r) q6 q1) q30 :); have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _
                                      (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q1 q11 _ q31 (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q32 :) :); have q37 := (Tropic.Mag.weak _ _ _ q24 _ _ q34 _ _ q35
                                      (Tropic.Step.cost_ub _ _ q33) q27 q36 :); have q38 := (Tropic.Mag.plus _ _ _ _ q37 _ (@Tropic.Mag.weak q5 _ _ q8 q2 _ q35 q6 _ q18 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q24 q16 q2
                                      (Tropic.Step.cost_ub _ _ q33) q27) (@Tropic.Mag.leftMark q5 _ q8 _ q19)) :); have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.negUnit q5 _ _
                                      (@Tropic.Mag.ofOne q5 _ _ q18))) _ q38 :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 q16 9 rfl rfl) _ q39 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                      have q41 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q40) _ (@Tropic.Mag.weak q5 _ _ q24 q2 _ q35 q16 _ q34 (@Tropic.Step.cost_lb q5 q2) (@Tropic.Step.cmp_link q5 q24 q16 q2
                                      (Tropic.Step.cost_ub _ _ q33) q27) q36) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q18)) _ q41 :); have q45 := (fun (q3 : ¬Tropic.Cmp q5
                                      (Scale.v G) q2 q6) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 3 q2 9 rfl rfl) q3 q11 _ q42 (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _
                                      (Tropic.Mag.joinOut _ _ _ _ q22 q43) :) :); have q46 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q45) :); have q47 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q15)
                                      (@Iff.refl _) q46 :); have q52 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.cost_ub _ _ q33) q27 :); have q58 := (fun (q49 : Tropic.Cmp q5 q24 q2 q14) => have q53 := (Tropic.Mag.weak _ _ _ q24 _ _
                                      (@Tropic.spot_intro q5 _ 6 q14 9 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q5 q14) (Tropic.Step.cmp_link _ _ _ _ q49 q52) (Tropic.Mag.twoMark q5 q14) :); have q54 := (Tropic.Mag.plus _ _ _ _
                                      (Tropic.Mag.plus _ _ _ _ q51 _ q53) _ (@Tropic.Mag.plus q5 _ q14 _ (@Tropic.Mag.weak q5 _ q14 q24 q16 _ q34 q2 _ q35 (Tropic.Step.cost_ub _ _ q33) q27 (Tropic.Mag.twoMark q5 q14)) _
                                      (@Tropic.Mag.weak q5 _ q14 q24 q2 _ q35 q14 _ (@Tropic.spot_intro q5 _ 6 q14 9 rfl rfl) q49 q52 (Tropic.Mag.twoMark q5 q14))) :); have q55 := (Tropic.Mag.forceMark _ _ _ _ _ q34 _ q54
                                      (@Tropic.checked q5 _ _ 9 rfl rfl) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) _ _ q18 m (Tropic.Step.cmp_z q5 q14 (hintCast r) q6 q1) q55 :);
                                      have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q1 q11 _ q56 (@Tropic.checked q5 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :) :); have q64 := (fun
                                      (q48 : ¬Tropic.Cmp q5 q24 q2 q15) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q59 q58) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q60 q48) :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ q15 _
                                      (@Tropic.spot_intro q5 _ 0 q15 9 rfl rfl) q14 _ (@Tropic.spot_intro q5 _ 6 q14 9 rfl rfl) q2 _ q35 (@Tropic.Op.subRow q5 q2 q14))) _ q61 :); (Tropic.Lin.finish q5
                                      ({ base := 9, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q15) fun h => q6) (Tropic.fork q5 2 (fun h => q16) fun h => q2)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h =>
                                      Q 510000000) fun h => hintCast r) (Tropic.fork q5 6 (fun h => q14) fun h => Tropic.Step.cost q5 q14)) }) false q2 true (Tropic.Pack.spot (Nat.pow 9 3)) q35 (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q62 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q52 :) :); have q65 := (Tropic.Step.cmp_link _ _ _ _
                                      (Classical.byContradiction q64) q52 :); have q68 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q67) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q24 q16 _ q34 q2 _ q35
                                      (Tropic.Step.cost_ub _ _ q33) q27 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 _ _ q24 q2 _ q35 q15 _ q60 (Classical.byContradiction q64) q52 (@Tropic.Mag.twoMark q5 _))) :);
                                      have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) q47 q65 _ q68 (@Tropic.checked q5 _ _ 9 rfl rfl) :);
                                      (Tropic.Mag.finish _ _ q69 :)
                                    exact Classical.byContradiction q70)⟩
  obtain ⟨e,eq,w⟩ := send (Y:=fun t => g.emit R (d.tok t))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Glass.legal_emit g R J) (Plot.app (d.legal J) ‹Plot x›)) (fun t => g.wire R (box t))
  refine ⟨e,w,fun t => ?_,w.expense ?_⟩
  · rw [eq]; exact g.zbox R _
  intro t u
  rw [Ray.d2_formula, Ray.d2_formula,one_mul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.energy (e.tok t)
   let q3 := Ray.energy (e.tok u)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := Ray.pair (e.tok t) (e.tok u)
   let q6 := Scale.R.val (q2 + q3 - 2 * q5)
   let q7 := Ray.pair (d.tok t) (d.tok u)
   let q8 := Scale.R.val (Ray.energy (d.tok t) + Ray.energy (d.tok u) - 2 * q7)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Scale.R.val (Scale.res G (Scale.v polish))
   let q13 := Tropic.Step.one q11
   let q14 := Scale.R.val q5
   let q15 := Scale.R.val q7
   let q16 := q14 - q15
   have q18 := fun (q9 : Tropic.Cmp q11 q12 q13 q16) => Iff.mp (@Iff.refl _) (Glass.pair _ (w t) (w u)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q9)
   let q20 := q6 - q8
   let q21 := max q20 0
   let q23 := Tropic.Step.two q11
   let q24 := Tropic.Step.zero q11
   let q25 := Tropic.Op.sub q11 q21 q24
   let q29 := Q 509000000
   have q31 := fun (q28 : Tropic.Good q11 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q11 true true q29) (Tropic.Op.ltNot q11 q24 q29) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q11 q29 true q28)
   have q32 := Tropic.Step.cmp_link q11 (Scale.v polish) q29 q13 (@And.right _ _ (@QS_cmp _)) q31
   have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q34 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11)) _ (Tropic.Op.subRow q11 q21 q24) (Tropic.X.NF.atom q11 q21) (@Eq.refl (Hy ℝ) q24) q33
   let q39 := Scale.R.val (q2 + q3) - Scale.R.val (2 * q5)
   let q40 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   let q41 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   let q42 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q40 q41
   let q43 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q44 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q43
   let q45 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q44 q42
   have q46 := Tropic.Op.subRow q11 (Scale.R.val q2 + Scale.R.val q3) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q14)
   have q47 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q40 q41
   have q48 := Tropic.X.NF.add q11 (Scale.R.val q2) (Scale.R.val q3) (Scale.R.val q2 + Scale.R.val q3) q40 q41 q42 rfl (Tropic.X.NF.atom q11 (Scale.R.val q2)) (Tropic.X.NF.atom q11 (Scale.R.val q3)) q47
   have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q43
   have q50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
   have q51 := Tropic.X.NF.scale q11 q14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q43) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q43) 0 2 1 0 rfl (@Tropic.Op.scaleMul q11 _ q14 _ 1 2 rfl (@Tropic.Op.castRow q11 2)) (Tropic.X.NF.atom q11 q14) q50
   have q52 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q43 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q42
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q52 q53
   have q55 := Tropic.X.NF.sub q11 (Scale.R.val q2 + Scale.R.val q3) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q14) q39 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨2, 0, 0⟩) q43) q45 q46 q48 q51 q54
   let q56 := Scale.R.val (Ray.energy (d.tok t))
   let q57 := Scale.R.val (Ray.energy (d.tok u))
   let q58 := Scale.R.val (Ray.energy (d.tok t) + Ray.energy (d.tok u)) - Scale.R.val (2 * q7)
   let q59 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   let q60 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   let q61 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))
   let q62 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q61
   let q63 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q61)) q60
   have q64 := Tropic.Op.subRow q11 (q56 + q57) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q15)
   have q65 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q11) q60 q59
   have q66 := Tropic.X.NF.add q11 q56 q57 (q56 + q57) q60 q59 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 q60) rfl (Tropic.X.NF.atom q11 q56) (Tropic.X.NF.atom q11 q57) q65
   have q67 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q11) q61
   have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q67 rfl
   have q69 := Tropic.X.NF.scale q11 q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q61) q62 0 2 1 0 rfl
     (@Tropic.Op.scaleMul q11 _ q15 _ 1 2 rfl (@Tropic.Op.castRow q11 2)) (Tropic.X.NF.atom q11 q15) q68
   have q70 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q59 q60
   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q61 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) q59
   have q73 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q71 q72
   have q74 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q73 q70
   have q75 := Tropic.X.NF.sub q11 (q56 + q57) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q15) q58 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 q60) q62 q63 q64 q66 q69 q74
   have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q44 q42
   have q77 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q78 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q61 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q79 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q11))
   have q80 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q77 q78 q79
   have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q81 q53
   have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q80 q82 q53
   have q84 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q83 q76
   have q85 := Tropic.X.NF.sub _ q39 q58 q20 _ _ _ (@Tropic.Op.subRow q11 _ _) q55 q75 q84
   have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q86 q71 q79
   have q88 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q89 q90 q79
   have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q88 q91 q79
   have q93 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q87 q92 q79
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q95 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q94 q33
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q95 q93 q33
   have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q21 q20) (Tropic.X.NF.atom q11 q21) q85 q96
   have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q102 q94 q79
   have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q103 q93 q79
   let q107 := Scale.R.val q2 - q56
   have q110 := fun (q108 : Tropic.Cmp q11 q12 q13 q107) => Iff.mp (@Iff.refl _) (Glass.energy _ (w t)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q108)
   let q112 := Scale.R.val q3 - q57
   have q113 := Tropic.spot_intro q11 ({ base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q21) (Tropic.fork q11 3 (fun h => q107) fun h => q112)) }) 3 q107 7 rfl rfl
   have q114 := Tropic.spot_intro q11 ({ base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q21) (Tropic.fork q11 3 (fun h => q107) fun h => q112)) }) 1 q13 7 rfl rfl
   have q116 := Tropic.checked q11 ({ base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q21) (Tropic.fork q11 3 (fun h => q107) fun h => q112)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q56 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q120 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q40
   have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q81 q120
   have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 (Scale.R.val q2) q56) (Tropic.X.NF.atom q11 (Scale.R.val q2)) (Tropic.X.NF.atom q11 q56) q121
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q2) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q125 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q81 q124 q79
   have q126 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q11) q41
   have q127 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q124 q126
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q81 q127 q126
   let q129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q57 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))
   have q130 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q129 q62) q41
   have q131 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q128 q130
   have q132 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) q44) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q129 q62) q41)
   have q133 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q131 q132
   have q138 := fun (q136 : Tropic.Cmp q11 q12 q13 q112) => Iff.mp (@Iff.refl _) (Glass.energy _ (w u)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q136)
   have q142 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q77 q126
   have q143 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 (Scale.R.val q3) q57) (Tropic.X.NF.atom q11 (Scale.R.val q3)) (Tropic.X.NF.atom q11 q57) q142
   have q145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q77 q145 q79
   have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q43)
   have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q147 q148
   have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 q14 q15) (Tropic.X.NF.atom q11 q14) (Tropic.X.NF.atom q11 q15) q149
   have q152 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q67 rfl
   have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q43) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q61)
   have q154 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q50 q152 q153
   have q155 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q61)
   have q156 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q61)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q157 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q155 q156
   have q158 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q43) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q59
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q61)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) (Scale.R.val q3) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q11)))))
   have q159 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q157 q158
   have q161 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))))
   have q162 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q52 q161
   have q163 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q80 q145 q79
   have q164 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q162 q163 q161
   have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := Tropic.spot_intro q11 ({ base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q21) (Tropic.fork q11 3 (fun h => q107) fun h => q112)) }) 0 q16 7 rfl rfl
   have q175 := Tropic.checked q11 ({ base := 7, env := Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q16) fun h => q13) (Tropic.fork q11 2 (fun h => q21) (Tropic.fork q11 3 (fun h => q107) fun h => q112)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q177 := fun (q1 : ¬AlmostLE (Scale.R.val (peak G)) q6 q8) => have q27 := (fun (q26 : ¬Tropic.Cmp q11 q12 q13 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q37 := (fun (q22 : ¬Tropic.Cmp q11 q23 q21 q25) =>
     have q35 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q34 q22) (Tropic.X.NF.atom q11 q21) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q32 q35 :) :);
     have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q32 :); have q100 := (fun (q98 : ¬Tropic.Good q11 false false (Tropic.Op.sub q11 q21 q20)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q38
     (Tropic.Op.maxComp q11 q20 q24 q98) :); have q101 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q100) :); have q105 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q97 q101) q104 :); have q118 := (fun
     (q106 : Tropic.Promo q11 true q21 q107) => have q111 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q106) q38 :); have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q12 q12 q13 _ q114 q21 _
     (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl) (Classical.byContradiction q27) q32 (@Tropic.Mag.rootMark q11 q12)) _ (@Tropic.Mag.weak q11 _ q12 q23 q21 _ (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl) q107 _ q113
     (Tropic.Step.promo_cmp _ _ _ _ q106) q38 (@Tropic.Mag.twoMark q11 q12)) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ q113 _ _ q114 q110 q111 _ q115 q116 :); (Tropic.Mag.finish _ _ q117 :) :);
     have q123 := (Tropic.X.D.lack q11 q21 true q107 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q119 q40) q122 q118 :); have q134 := (Tropic.X.D.plus _ _ _ _ _ _ q105 (Tropic.X.D.negate _ _ _ _ _ q123 q125) q133 :); have q141 := (fun
     (q135 : Tropic.Promo q11 true q21 q112) => have q139 := (Tropic.Step.cmp_link _ q23 _ _ (Tropic.Step.promo_cmp _ _ _ _ q135) q38 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q11 _ 4 q112 7 rfl rfl) _ _ q114 q138 q139 _ (@Tropic.Mag.plus q11 _ q12 _ (@Tropic.Mag.weak q11 _ q12 q12 q13 _ q114 q21 _ (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl) (Classical.byContradiction q27) q32
     (@Tropic.Mag.rootMark q11 q12)) _ (@Tropic.Mag.weak q11 _ q12 q23 q21 _ (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl) q112 _ (@Tropic.spot_intro q11 _ 4 q112 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q135) q38
     (@Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q144 := (Tropic.X.D.lack q11 q21 true q112 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) q129 q41) q143 q141 :);
     have q171 := (fun (q19 : ¬Tropic.Promo q11 false q21 q16) => have q151 := (Tropic.X.D.lack q11 q21 false q16 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q43)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q61)) q150 q19 :); have q160 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q144 q146) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q151 q154) q159 :);
     have q166 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q134 q160 q164) (Tropic.X.NF.atom q11 q21) q165 :); have q167 := (Tropic.X.D.good _ _ q25 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q11) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q11)))) (Tropic.X.NF.atom q11 q21) q166 :); have q168 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q167 q102) q34 q165 :); have q169 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q11 q20 q24) q168 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q38 q169 :) :);
     have q172 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q171) :); have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 _ q12 q12 q13 _ q114 q21 _ (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl)
     (Classical.byContradiction q27) q32 (@Tropic.Mag.rootMark q11 q12)) _ (@Tropic.Mag.weak q11 _ q12 q23 q21 _ (@Tropic.spot_intro q11 _ 2 q21 7 rfl rfl) q16 _ q173 q172 q38 (@Tropic.Mag.twoMark q11 q12)) :);
     have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ q173 _ _ q114 q18 (Tropic.Step.cmp_link _ q23 _ _ q172 q38) _ q174 q175 :); (Tropic.Mag.finish _ _ q176 :)
   exact Classical.byContradiction q177)

variable {d : Deck E} {R R' : E.Ray} {i j : ℤˢ} (s : Slice d.bay R R' i j)

/-- Slice move. -/
def slice : Deck s.tray.lab where
  bay := s.cable.bay _
  tok t := s.tray.see (d.tok t)
  legal := by exact fun I => plot_fun fun J r x a => Plot.app (Tray.legal_see (Slice.tray s) J) (Plot.app (d.legal J) ‹Plot x›)
  wave _ _ := (s.twin (d.wave ..)).out

theorem slice_wed : d.Wed s.cable (slice s) := fun t => s.linked (d.duo t)

theorem slice_expense : d.Expense (slice s) s.tray.share⁻¹.val := by
  apply (slice_wed s).expense
  intro t u; dsimp [slice]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.R.val (Ray.d2 (Tray.see (Slice.tray s) (d.tok t)) (Tray.see (Slice.tray s) (d.tok u)))
   let q3 := (Scale.R.val (Tray.share (Slice.tray s)))⁻¹ * Scale.R.val (Ray.d2 (d.tok t) (d.tok u))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   let q8 := max (q2 - q3) 0
   have q9 := Slice.d2 s (@duo _ qi1 κ C E d t) (@duo _ qi1 κ C E d u)
   have q11 := fun (q4 : Tropic.Cmp q6 (Scale.R.val (Scale.res G (Scale.v polish))) q7 q8) => Iff.mp (@Iff.refl _) q9 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q4)
   have q12 := @Iff.mpr _ (¬Tropic.Cmp q6 (Scale.R.val (Scale.res G (Scale.v polish))) q7 q8) (Iff.refl (¬Grow (Scale.R.val (peak G)) 1 q8)) q11
   have q13 := fun (q1 : ¬AlmostLE (Scale.R.val (peak G)) q2 q3) => q1 q12
   exact Classical.byContradiction q13)

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

open Dither

/-- Slice and dither; mirrors for permutations preserving slicing variable. -/
theorem dance {d : Deck (room Ω pos)} (p : d.Plays) (box : d.Box pathRad)
    {R R' : (room Ω pos).Ray} (s : Slice d.bay R R' i j)
    {t : Dither.Tilt G} [Testable (t.Hand Ω)]
    (P : Projector (peak G) s.tray t) :
    ∃ e : Deck P.lab, (slice s).Expense e 1 ∧ e.Box pathRad ∧ e.Plays ∧
      ∀ g, R.pull g ≈ᵣ[peak G] R → d.Mirror e g (every t.Col g) := by
  have b : (slice s).Box pathRad := fun _ => s.tray.zbox (box _)
  obtain ⟨e,w,eb,ex⟩ := flash b (by (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     have q4 := Tropic.X.Map.weak q3 (NSA.Obj.El (fixed ℤ)) Cash.NSARules.instEmbeddingElFixedIntReal 0 pathRad
                                     have q5 := Tropic.Op.subRow q3 (hintCast 0) (hintCast (hnatCast (QN 507300000)))
                                     let q6 := Tropic.Step.zero q3
                                     have q7 := Tropic.Op.aliasEq q3 (hintCast 0) q6 Cash.NSARules.int_zero
                                     have q8 := @Cash.Proof.mzr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                       (Tropic.X.NF.setup q3)))
                                     have q9 := Tropic.X.NF.scale q3 q6 (hintCast 0) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)) 0 1 0 0 rfl q7 rfl q8
                                     have q10 := Tropic.Op.aliasEq q3 (hintCast (hnatCast (QN 507300000))) (hnatCast (QN 507300000)) (Cash.NSARules.int_nat (QN 507300000))
                                     have q11 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps
                                       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                     have q12 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 (@Eq.refl Bool true)
                                     have q13 := Tropic.X.NF.scale q3 (hnatCast (QN 507300000)) (hintCast (hnatCast (QN 507300000))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El
                                       (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)
                                       (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) 0 1 0 0
                                       (@Eq.refl Bool true) q10 (Tropic.X.NF.atom q3 (hnatCast (QN 507300000))) q12
                                     have q14 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps
                                       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q15 := Tropic.X.D.good q3 true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507300000)))) false (hnatCast (QN 507300000)) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)
                                       (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3
                                       (hnatCast (QN 507300000))) (Cash.NSARules.nat_nonneg (QN 507300000))
                                     have q16 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (hnatCast (QN 507300000)) (nat_lit 1) (@Cash.Proof.eps
                                       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q17 := Tropic.X.D.doneNeg _ _ _ _ _ q15 (Tropic.X.NF.sub _ _ _ _ _ _ _ q5 q9 q13 q14) q16
                                     have q18 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (hintCast 0) (hintCast (hnatCast (QN 507300000))))) q4 q17
                                     exact Classical.byContradiction (fun (q1 : ¬0 ≤ pathRad) => q1 q18))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                let q4 : (Hy ℝ) := hnatCast (QN 507300000)
                                                                                                                let q5 : (Hy ℝ) := hintCast (hnatCast (QN 507300000))
                                                                                                                have q6 := Tropic.X.D.good q3 true q5 false q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                                                  (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q4) (Cash.NSARules.nat_nonneg (QN 507300000))
                                                                                                                have q7 := Tropic.Op.aliasEq q3 q5 q4 (Cash.NSARules.int_nat (QN 507300000))
                                                                                                                have q8 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))
                                                                                                                have q9 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q3) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 (@Eq.refl Bool true)
                                                                                                                have q10 := Tropic.X.NF.scale q3 q4 q5 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                                                  (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3)))) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                                                                                                                  (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3)))) 0 1 0 0 (@Eq.refl Bool true) q7 (Tropic.X.NF.atom q3 q4) q9
                                                                                                                let q11 := Q 507300000
                                                                                                                let q13 := Tropic.Step.two q3
                                                                                                                have q14 := @Nat.le_of_ble_eq_true (Nat.succ 507300000) 509000000 rfl
                                                                                                                let q15 := Tropic.Step.one q3
                                                                                                                have q16 := @Iff.mp _ (¬Tropic.Cmp q3 q11 (Q 509000000) q15) (@Iff.refl _) (Q_gap q14)
                                                                                                                let q17 := Scale.v (QS 509000000)
                                                                                                                have q18 := Tropic.Step.cmp_link q3 q17 (Q 509000000) q15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
                                                                                                                have q21 := fun (q19 : Tropic.Good q3 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q3 true true q11) (Tropic.Op.ltNot q3
                                                                                                                  (Tropic.Step.zero q3) q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q11 true q19)
                                                                                                                have q22 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                      (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) 1 q11 11 rfl rfl
                                                                                                                have q23 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                      (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) 2 (Tropic.Step.cost q3 q11) 11 rfl rfl
                                                                                                                have q24 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 q13 q17) q11)
                                                                                                                have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
                                                                                                                have q26 := Tropic.Mag.weak _ _ _ q13 _ _ q22 _ _ q23 (Tropic.Step.cost_lb q3 q11) q21 q25
                                                                                                                have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 _ _ q11 _ (@Tropic.spot_intro q3 _ 2 _ 11 rfl rfl)
                                                                                                                  (@Tropic.Mag.rightMark q3 _ _ q11 (@Tropic.Mag.rootMark q3 _))) _ q26
                                                                                                                have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _
                                                                                                                  (@Tropic.spot_intro q3 _ 0 q15 11 rfl rfl))) _ q27
                                                                                                                have q29 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                      (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) 0 q15 11 rfl rfl
                                                                                                                have q30 := @Iff.mp _ (¬Tropic.Cmp q3 q13 q11 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                                                                have q31 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                   (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                  (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                                                                                                                have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q22 q30 q18 _ q28 q31
                                                                                                                have q37 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                      (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) 3 q5 11 rfl rfl
                                                                                                                have q38 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q15) (Tropic.fork q3 1
                                                                                                                                                      (fun h => q11) fun h => Tropic.Step.cost q3 q11)) (Tropic.fork q3 3 (fun h => q5)
                                                                                                                  (Tropic.fork q3 4 (fun h => q4) fun h => Q 509000000)) }) 4 q4 11 rfl rfl
                                                                                                                have q42 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                                                                                                  (⟨0, 1, 0⟩) rfl
                                                                                                                have q43 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                                                                                                  (⟨1, 0, 0⟩) rfl
                                                                                                                have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) q16 q18 _
                                                                                                                  (@Tropic.Mag.weak q3 _ _ q17 _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) q15 _ q29 (@And.right _ _ (@QS_cmp _))
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rightMark q3 _ q13 q17 (Tropic.Mag.leftMark _ _ _ _ q24)))
                                                                                                                  (@Tropic.checked q3 _ _ 11 rfl (@Eq.refl Bool true))
                                                                                                                have q55 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨1, 0, 0⟩)
                                                                                                                  (⟨0, 1, 0⟩) rfl
                                                                                                                have q56 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))) (⟨0, 1, 0⟩)
                                                                                                                  (⟨1, 0, 0⟩) rfl
                                                                                                                have q57 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1)
                                                                                                                  (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                                                                                have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q56 q57
                                                                                                                have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q3 q4 q11) (Tropic.X.NF.atom q3 q4) (Tropic.X.NF.atom q3 q11) q58
                                                                                                                have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q3 q4 q11) (@QN_cast _))
                                                                                                                have q61 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3))
                                                                                                                have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q3) _ _ _ _ _ _ _ q42 q56 q61
                                                                                                                have q63 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q59 q60) q62
                                                                                                                have q64 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1)
                                                                                                                  (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3))))
                                                                                                                have q65 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q3) _ _ _ _ _ q56 q64
                                                                                                                have q71 := fun (q1 : ¬Scale.Mod polish (hintCast pathRad)) => have q36 := (fun (q33 : ¬Tropic.Cmp q3 q13 q5 q4) =>
                                                                                                                  have q34 := (Tropic.X.D.small q3 false q5 false q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                                                  (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q4) q33 :); (Tropic.Step.cmp_z q3 q17 q5 q15 q1
                                                                                                                  (Tropic.X.D.donePos _ _ _ _ q34 q10) :) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ q38
                                                                                                                  (Classical.byContradiction q36) (Tropic.Step.cmp_z q3 q17 q5 q15 q1) q25 :); have q46 := (fun
                                                                                                                  (q40 : Tropic.Good q3 false false q4) => have q41 := (Tropic.X.D.good q3 true q5 true q4 (@Cash.Proof.leaf (NSA.Obj.El
                                                                                                                  (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1)
                                                                                                                  (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q4)
                                                                                                                  (Tropic.Step.of_zero q3 q4 true q40) :); have q44 := (Tropic.X.D.doneNeg _ _ _ _ _
                                                                                                                  (Tropic.X.D.negate _ _ _ _ _ q41 q42) q10 q43 :); have q45 := (Tropic.Step.sign_zero _ _
                                                                                                                  (Tropic.X.D.donePos _ _ _ _ q6 q10) q44 :); (Tropic.Step.cmp_z q3 q17 q5 q15 q1 q45 :) :); have q53 := (fun
                                                                                                                  (q12 : Tropic.Cmp q3 q13 q4 q11) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ q22 q12 q46 q25 :);
                                                                                                                  have q48 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q39 _ q47) :); have q49 := (Tropic.Mag.plus _ _ _ _
                                                                                                                  (@Tropic.Mag.plus q3 _ _ _ (@Tropic.Mag.ofUnit q3 _ _ _ (@Tropic.Mag.ofOne q3 _ _ q29)) _ (@Tropic.Mag.marked q3 _ _ q11 _ q23
                                                                                                                  (@Tropic.Mag.rightMark q3 _ _ q11 q24))) _ q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _
                                                                                                                  (@Tropic.spot_intro q3 _ 3 q5 11 rfl rfl) q1 q18 _ q49 (@Tropic.checked q3 _ _ 11 rfl (@Eq.refl Bool true)) :);
                                                                                                                  have q52 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q50) q51 :); (Tropic.Mag.finish _ _ q52 :) :);
                                                                                                                  have q54 := (Tropic.X.D.small q3 true q4 true q11 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩)
                                                                                                                  (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q11 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q11) q53 :); have q66 := (Tropic.X.D.plus _ _ _ _ _ _
                                                                                                                  (Tropic.X.D.negate _ _ _ _ _ q54 q55) q63 q65 :); have q67 := (Tropic.X.D.doneNeg _ _ _ _ _ q66
                                                                                                                  (Tropic.X.NF.atom q3 q4) q43 :); have q68 := (Tropic.X.D.good q3 true q5 true q4 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ))
                                                                                                                  (Tropic.X.NF.setup q3) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3) q4 (nat_lit 1)
                                                                                                                  (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q3)))) (Tropic.X.NF.atom q3 q4) q67 :);
                                                                                                                  have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q68 q42) q10 q43 :);
                                                                                                                  have q70 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q6 q10) q69 :); (Tropic.Step.cmp_z q3 q17 q5 q15 q1 q70 :)
                                                                                                                exact Classical.byContradiction q71)) P.glass
  refine ⟨e,ex,eb,w.plays ((slice_wed s).plays p),fun g h a b k => ?_⟩
  exact P.follow (w a) (w b)
    (s.follows h (d.duo a).fst (d.duo b).fst k)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
