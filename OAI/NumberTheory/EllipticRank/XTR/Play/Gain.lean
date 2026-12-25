-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Deck
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Room

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

/-- Nonnegative gains, moderate at wave precision. -/
structure Gain where
  val : ℝˢ
  nn : 0 ≤ val
  small : polish.Mod val

namespace Gain
instance : Law Gain (internalSpace Dyn.{0}) := Law.pull val
instance : AllLegal Gain := ⟨fun a => by change Legal a.val; exact fun I => legal_auto a.val I⟩

theorem legal_val : Legal val := by (suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → Gain), Plot x → Plot fun i => (x i).val from fun I => plot_fun fun J r x a => h J x a; refine fun I x hx => (?_ : Plot fun i => (x i).val)); exact hx
theorem legal_mk : Legal @mk := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (fixed ℝ)), Plot (α := fun i => NSA.Obj.El (fixed ℝ)) (S := internalSpace Dyn) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), 0 ≤ x i), Plot (α := fun i => 0 ≤ x i)
    (S := trivialSpace Unit) x_1 → ∀ (x_2 : ∀ (i : NSA.Obj.El ↑I), Scale.Mod polish (x i)), Plot (α := fun i => Scale.Mod polish (x i)) (S := trivialSpace Unit) x_2 → Plot (α := fun i => Gain) (S := internalSpace Dyn) fun i =>
    { val := x i, nn := x_1 i, small := x_2 i } from fun I => plot_fun (α := fun i => NSA.Obj.El (fixed ℝ)) (β := fun i x => 0 ≤ x → Scale.Mod polish x → Gain) fun J r x a => plot_fun (α := fun i => 0 ≤ x i) (β := fun i x_1 =>
    Scale.Mod polish (x i) → Gain) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Scale.Mod polish (x (ieval r i))) (β := fun i x => Gain) fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (α := fun j =>
    NSA.Obj.El (fixed ℝ)) (Plot.reindex (α := fun i => NSA.Obj.El (fixed ℝ)) a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex (α := fun i => 0 ≤ x (ieval r i)) a_1 r_1) x_2 a_2
  refine fun I x hx h _h k _k => (?_ : Plot (α := fun i => Gain) (S := internalSpace Dyn) fun i => { val := x i, nn := h i, small := k i }); exact hx

theorem cost (g : Gain) :
    0 ≤ g.val ∧ polish.Mod g.val := ⟨g.nn,g.small⟩

variable (g h : Gain)

def mul : Gain := ⟨g.val*h.val,by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   have q3 := Tropic.Step.prod_sign ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) g.val h.val (g.val * h.val) rfl false false (And.left (cost g)) (And.left
                                     (cost h))
                                   exact Classical.byContradiction (fun (q1 : ¬0 ≤ g.val * h.val) => q1 q3)),by 
                                          (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := g.val * h.val
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := Q 509000000
                                           have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                             (Tropic.Step.of_zero q5 q6 true q3)
                                           let q9 := Tropic.Step.one q5
                                           have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                           have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => g.val) fun h_1 => h.val) }) 0 q9 11 rfl rfl
                                           have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                           have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => g.val) fun h_1 => h.val) }) 1 q2 11 rfl rfl
                                           have q24 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h => g.val) fun h_1 => h.val) }) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 11 3))))))) 11 rfl rfl
                                           have q26 := fun (q1 : ¬Scale.Mod polish q2) => have q13 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v polish) _ q12) _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofMul q5 _ _ _
                                             (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q5 _ 1 q2 11 rfl rfl) rfl (@Tropic.Step.cmp_z q5 _ q2 q9 q1))) :); have q16 := (fun
                                             (q14 : Tropic.Good q5 false false g.val) => Tropic.Step.cmp_z q5 (Scale.v polish) q2 q9 q1 (Tropic.Step.prod_left q5 g.val h.val q2 rfl q14) :); have q17 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) _ _ q11 (And.right (cost g)) q16 (Tropic.Mag.rootMark q5 (Scale.v polish)) :); have q20 := (fun (q18 : Tropic.Good q5 false false h.val) =>
                                             Tropic.Step.cmp_z q5 (Scale.v polish) q2 q9 q1 (Tropic.Step.prod_right q5 g.val h.val q2 rfl q18) :); have q21 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) _ _ q11
                                             (And.right (cost h)) q20 (Tropic.Mag.rootMark q5 (Scale.v polish)) :); have q22 := (Tropic.Mag.plus _ _ _ _ q13 _ (Tropic.Mag.plus _ _ _ _ q17 _ q21) :);
                                             have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q23 q1 q10 _ q22 q24 :); (Tropic.Mag.finish _ _ q25 :)
                                           exact Classical.byContradiction q26)⟩
instance : Mul Gain := ⟨mul⟩
set_option maxRecDepth 100000 in
theorem legal_mul : Legal (· * · : Gain → _ → _) := by
  change Legal mul; unfold mul; (set_option backward.isDefEq.respectTransparency false in
                                 let q6 := internalSpace Dyn
                                 have q21 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q22 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q21 }
                                 let q32 := Q 509000000
                                 have q34 := fun (q31 : Tropic.Good q22 false false q32) => @Iff.mp (0 < q32) (¬Tropic.Good q22 true true q32) (Tropic.Op.ltNot q22 (Tropic.Step.zero q22) q32) (@And.left _ _ (@Q_large _))
                                   (Tropic.Step.of_zero q22 q32 true q31)
                                 let q35 := Tropic.Step.one q22
                                 have q36 := Tropic.Step.cmp_link q22 (Scale.v polish) q32 q35 (@And.right _ _ (@QS_cmp _)) q34
                                 exact fun (q1 : Probe) => have q59 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Gain) (q5 : Plot q4) => have q57 := (fun (q7 : Probe) (q8 : NSA.Obj.El
                                   (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → Gain) (q10 : Plot q9) => have q13 := (fun (q11 : NSA.Obj.El q7.obj) => @instMulHy._proof_1 ℝ Real.instMul ((q4 (ieval q8 q11)).val) ((q9 q11).val) :);
                                   have q14 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q7 :); have q15 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q16 := (Plot.app
                                   (legal_val q7) (Plot.app (Plot.asLegal q5 q7) q15) :); have q17 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q14 q16) (Plot.app (legal_val q7) q10) :);
                                   have q18 := (Plot.app (legal_mk q7) (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q17) :); have q25 := (fun (q19 : NSA.Obj.El q7.obj) => have q23 := (Tropic.Step.prod_sign q22 ((q4 (ieval q8 q19)).val)
                                   ((q9 q19).val) ((q4 (ieval q8 q19)).val * (q9 q19).val) rfl false false (And.left (cost (q4 (ieval q8 q19)))) (And.left (cost (q9 q19))) :); have q24 := (fun (q20 : ¬0 ≤ (q4
                                   (ieval q8 q19)).val * (q9 q19).val) => q20 q23 :); (Classical.byContradiction q24 :) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q18 q25 (@plot_proof q7 _ q25) :);
                                   have q55 : (∀ (q27 : NSA.Obj.El q7.obj), Scale.Mod polish ((q4 (ieval q8 q27)).val * (q9 q27).val)) := (fun (q27 : NSA.Obj.El q7.obj) => let q29 := ((q4 (ieval q8 q27)).val :);
                                   let q30 := (q29 * (q9 q27).val :); have q37 := (Tropic.spot_intro q22 ({ base := 11, env := Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q35) fun h => q30) (Tropic.fork q22 2 (fun h => q29) fun h =>
                                   (q9 q27).val) }) 0 q35 11 rfl rfl :); have q38 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q37) :); have q51 := (Tropic.spot_intro q22
                                   ({ base := 11, env := Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q35) fun h => q30) (Tropic.fork q22 2 (fun h => q29) fun h => (q9 q27).val) }) 1 q30 11 rfl rfl :); have q52 := (Tropic.checked q22
                                   ({ base := 11, env := Tropic.fork q22 1 (Tropic.fork q22 0 (fun h => q35) fun h => q30) (Tropic.fork q22 2 (fun h => q29) fun h => (q9 q27).val) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl :); have q54 := (fun
                                   (q28 : ¬Scale.Mod polish q30) => have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v polish) _ q38) _ (@Tropic.Mag.ofUnit q22 _ _ _ (@Tropic.Mag.ofMul q22 _ q29 _
                                   (@Tropic.spot_intro q22 _ 2 q29 11 rfl rfl) _ _ (@Tropic.spot_intro q22 _ 3 _ 11 rfl rfl) q30 _ (@Tropic.spot_intro q22 _ 1 q30 11 rfl rfl) rfl (@Tropic.Step.cmp_z q22 _ q30 q35 q28))) :); have q43 := (fun
                                   (q40 : Tropic.Good q22 false false q29) => have q41 := (Tropic.Step.prod_left q22 q29 ((q9 q27).val) q30 rfl q40 :); (Tropic.Step.cmp_z q22 (Scale.v polish) q30 q35 q28 q41 :) :);
                                   have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 2 q29 11 rfl rfl) _ _ q37 (And.right (cost (q4 (ieval q8 q27)))) q43 (Tropic.Mag.rootMark q22 (Scale.v polish)) :); have q48 := (fun
                                   (q45 : Tropic.Good q22 false false (q9 q27).val) => have q46 := (Tropic.Step.prod_right q22 q29 ((q9 q27).val) q30 rfl q45 :); (Tropic.Step.cmp_z q22 (Scale.v polish) q30 q35 q28 q46 :) :);
                                   have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q22 _ 3 _ 11 rfl rfl) _ _ q37 (And.right (cost (q9 q27))) q48 (Tropic.Mag.rootMark q22 (Scale.v polish)) :);
                                   have q50 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q44 _ q49) :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q37 _ _ q51 q28 q36 _ q50 q52 :); (Tropic.Mag.finish _ _ q53 :) :);
                                   (Classical.byContradiction q54 :) :); (@Plot.app _ _ _ _ _ _ _ _ q26 q55 (@plot_proof q7 _ q55) :) :); (@plot_fun q2 (fun i => Gain) (fun i x => Gain) q6 q6 (fun i => instLawInternalSpaceDyn) (fun i x =>
                                   instLawInternalSpaceDyn) (fun i h => { val := (q4 i).val * h.val, nn := mul._proof_1 (q4 i) h, small := mul._proof_2 (q4 i) h }) q57 :) :);
                                   (@plot_fun q1 (fun i => Gain) (fun i x => Gain → Gain) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i g h =>
                                      { val := g.val * h.val, nn := mul._proof_1 g h, small := mul._proof_2 g h }) q59 :))

@[simp] theorem val_mul : (g*h).val = g.val*h.val := rfl

variable (G) in
theorem mod : G.Mod g.val := by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1
                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                 let q5 := Q 509000000
                                 have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                   (Tropic.Step.of_zero q4 q5 true q2)
                                 let q8 := Tropic.Step.one q4
                                 have q9 := Tropic.Step.cmp_link q4 (Scale.v polish) q5 q8 (@And.right _ _ (@QS_cmp _)) q7
                                 have q10 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                 have q11 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) q8) (@Iff.refl _) (Q_gap q10)
                                 let q12 := Tropic.Step.cost q4 (Scale.v polish)
                                 have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                   (fun h => Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) 3 (Q 510000000) 11 rfl rfl
                                 have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                   (fun h => Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) 1 q8 11 rfl rfl
                                 have q16 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                 have q17 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q15 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rightMark _ _ _ _ q16)
                                 have q18 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                   Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                 have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q14 q11 q9 _ q17 q18
                                 let q21 := Tropic.Step.two q4
                                 have q24 := fun (q22 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q22)
                                 have q31 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                   (fun h => Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) 0 q12 11 rfl rfl
                                 have q32 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                   (fun h => Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) 2 (Scale.v polish) 11 rfl rfl
                                 have q33 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                                 have q36 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) q8 _ q15 1 2 (@Tropic.Op.castRow q4 2)) _
                                   (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) _ _ q32 _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                 have q37 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3
                                   (fun h => Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) 6 (Tropic.Op.sub q4 2 (Scale.v polish)) 11 rfl rfl
                                 have q38 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v polish))) (Tropic.Op.leSub q4 2 (Scale.v polish)) (Scale.two_le (QS 509000000))
                                 have q41 := fun (q35 : ¬Tropic.Promo q4 true q8 (Scale.v polish)) => have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q35)
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q37 q38) :);
                                   (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q8) fun h => Scale.v polish)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                      Q 510000000) fun h => g.val) (Tropic.fork q4 5 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v polish))) }) true q8 true (Tropic.Pack.spot (Nat.pow 11 1)) q15 (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 1 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                 have q42 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                 have q43 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ q15 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q21 _ _ q42 q9) (@Tropic.Mag.leftMark q4 _ q5 _ q16)
                                 have q49 := fun (q1 : ¬Scale.Mod G g.val) => have q30 := (fun (q20 : Tropic.Cmp q4 q21 q12 q8) => have q25 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ _ q15 q20 q24
                                   (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q15))) _ q25 :);
                                   have q27 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ q26 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q15 (And.right (cost g)) (Tropic.Step.cmp_z q4 (Scale.v G) g.val q8 q1) q27 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _
                                   (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q9 _ q28 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q34 := (Tropic.Mag.weak _ _ _ q21 _ _ q31 _ _ q32
                                   (Tropic.Step.cost_ub _ _ q30) q24 q33 :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q15))) _
                                   (Tropic.Mag.plus _ _ _ _ q34 _ q43) :); have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 11 rfl rfl) _ q44 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                   have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ q15 (And.right (cost g)) (Tropic.Step.cmp_z q4 (Scale.v G) g.val q8 q1) q45 :);
                                   have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q1 q9 _ q46 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q47) :)
                                 exact Classical.byContradiction q49)

def cash (G : Scale) [Deep G] := G.res' g.val (g.mod G)

def curve (G : Scale) [Deep G] : Curve G where
  run x := g.val*x
  mono := fun _ _ k => mul_le_mul_of_nonneg_left k g.nn
  mod := by intros; (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3
                     let q2 := g.val * qi2
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Q 509000000
                     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                     let q9 := Tropic.Step.one q5
                     have q10 := Tropic.Step.cmp_link q5 (Scale.v polish) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                     have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                     have q12 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q9) (@Iff.refl _) (Q_gap q11)
                     let q13 := Tropic.Step.cost q5 (Scale.v polish)
                     have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q15 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 3 (Q 510000000) 11 rfl rfl
                     have q16 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 1 q9 11 rfl rfl
                     have q17 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q6 (Scale.v G))
                     have q18 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q17)
                     have q19 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q5 5
                       (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                       (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                     have q20 := Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q12 q10 _ q18 q19
                     have q21 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q6 (Scale.v G)) _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q16))
                     have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 5 g.val 11 rfl rfl
                     have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 6 qi2 11 rfl rfl
                     have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 4 q2 11 rfl rfl
                     let q35 := Tropic.Step.two q5
                     have q36 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q16))
                     have q40 := fun (q38 : Tropic.Good q5 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q38)
                     have q48 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 0 q13 11 rfl rfl
                     have q49 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 2 (Scale.v polish) 11 rfl rfl
                     have q50 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q6 (Scale.v G))
                     have q53 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) q9 _ q16 1 2 (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 _ _ _
                       (@Tropic.spot_intro q5 _ 8 _ 11 rfl rfl) _ _ q49 _ _ (@Tropic.spot_intro q5 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                     have q54 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2
                       (Scale.v polish)))) }) 8 (Tropic.Op.sub q5 2 (Scale.v polish)) 11 rfl rfl
                     have q55 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v polish))) (Tropic.Op.leSub q5 2 (Scale.v polish)) (Scale.two_le (QS 509000000))
                     have q58 := fun (q52 : ¬Tropic.Promo q5 true q9 (Scale.v polish)) => have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q52)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q54 q55) :);
                       (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13) fun h => q9) (Tropic.fork q5 2 (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q5 5
                          (Tropic.fork q5 4 (fun h => q2) fun h => g.val) (Tropic.fork q5 6 (fun h => qi2) (Tropic.fork q5 7 (fun h => 2) fun h => Tropic.Op.sub q5 2 (Scale.v polish)))) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) q16
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q56) 1 (@Tropic.checked q5 _ _ 11 rfl rfl) (Tropic.Step.pos_one q5) :)
                     have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
                     have q60 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q16 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q35 _ _ q59 q10) (@Tropic.Mag.leftMark q5 _ q6 _ q17)
                     have q67 := fun (q1 : ¬Scale.Mod G q2) => have q25 := (Tropic.Mag.ofMul _ _ _ _ q22 _ _ q23 _ _ q24 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q2) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1) :); have q26 := (Tropic.Mag.ofUnit _ _
                       (Tropic.Mag.join q5 q6 (Scale.v G)) _ q25 :); have q29 := (fun (q27 : Tropic.Good q5 false false qi2) => Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1 (Tropic.Step.prod_right q5 g.val qi2 q2 rfl q27) :);
                       have q30 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q16 qi3 q29 (Tropic.Mag.rightMark _ _ _ _ q17) :); have q33 := (fun (q31 : Tropic.Good q5 false false g.val) => Tropic.Step.cmp_z q5 (Scale.v G) q2 q9 q1
                       (Tropic.Step.prod_left q5 g.val qi2 q2 rfl q31) :); have q37 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q25 :); have q47 := (fun (q34 : Tropic.Cmp q5 q35 q13 q9) => have q41 := (Tropic.Mag.weak _ _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 0 q13 11 rfl rfl) _ _ q16 q34 q40 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q42 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q13 11 rfl rfl) _
                       (Tropic.Mag.plus _ _ _ _ q36 _ q41) (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q16 (And.right (cost g)) q33 q42 :); have q44 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.weak q5 _ _ _ qi2 _ q23 q9 _ q16 qi3 q29 (@Tropic.Mag.rootMark q5 _)) _ q43 :); have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q36 _ q37) _ q44 :);
                       have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q24 q1 q10 _ q45 (@Tropic.checked q5 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :) :); have q51 := (Tropic.Mag.weak _ _ _ q35 _ _ q48 _ _ q49
                       (Tropic.Step.cost_ub _ _ q47) q40 q50 :); have q61 := (Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q51 _ q60) :); have q62 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q13 11 rfl rfl) _ q61
                       (@Tropic.checked q5 _ _ 11 rfl rfl) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q16 (And.right (cost g)) q33 q62 :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q21 _ q26) _
                       (Tropic.Mag.plus _ _ _ _ q30 _ q63) :); have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ (@Tropic.spot_intro q5 _ 4 q2 11 rfl rfl) q1 q10 _ q64 (@Tropic.checked q5 _ _ 11 rfl rfl) :);
                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q20 q65) :)
                     exact Classical.byContradiction q67)
  legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty g.val) J) a)

def on (X : E.Ray) := X.bend (g.curve G)

theorem tame : (g.curve G).Tame (peak G) := by
  unfold curve; intro x m; dsimp; (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   let q2 := g.val * x
                                   let q3 := Scale.v polish
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Tropic.Step.one q6
                                   let q9 := Q 509000000
                                   have q11 := fun (q8 : Tropic.Good q6 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q6 true true q9) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q9) (@And.left _ _ (@Q_large _))
                                     (Tropic.Step.of_zero q6 q9 true q8)
                                   have q12 := Tropic.Step.cmp_link q6 q3 q9 q7 (@And.right _ _ (@QS_cmp _)) q11
                                   have q13 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 510000000) q7) (@Iff.refl _) (Q_gap q13)
                                   let q15 := Scale.R.val (Scale.res G q3)
                                   let q16 := q3 - q15
                                   let q17 := Tropic.Step.cost q6 q3
                                   have q18 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 4 (Q 510000000) 11 rfl rfl
                                   have q19 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 1 q7 11 rfl rfl
                                   have q20 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
                                   have q21 := Tropic.Mag.weak _ _ _ _ _ _ q18 _ _ q19 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.rightMark _ _ _ _ q20)
                                   have q22 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                      fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                                   have q23 := Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q18 q14 q12 _ q21 q22
                                   let q25 := Tropic.Step.two q6
                                   have q36 := fun (q34 : Tropic.Good q6 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q34)
                                   have q44 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 2 q17 11 rfl rfl
                                   have q45 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 3 q3 11 rfl rfl
                                   have q46 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 (Scale.v G))
                                   have q60 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 9 (Tropic.Step.cost q6 q15) 11 rfl rfl
                                   have q61 := Tropic.Mag.marked _ _ _ _ _ q60 (Tropic.Mag.rootMark q6 q15)
                                   have q70 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 8 q15 11 rfl rfl
                                   have q71 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3)
                                                                         fun h => Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) 0 q16 11 rfl rfl
                                   have q77 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q19))
                                   have q78 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ q44
                                   have q81 := fun (q1 : ¬Grow (Scale.R.val (peak G)) q2 1) => have q26 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q19))) _
                                     (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.ofMul q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) x _ (@Tropic.spot_intro q6 _ 7 x 11 rfl rfl) q2 _ (@Tropic.spot_intro q6 _ 5 q2 11 rfl rfl) rfl
                                     (@Tropic.Step.cmp_z q6 q15 q2 q7 q1))) :); have q29 := (fun (q27 : Tropic.Good q6 false false x) => Tropic.Step.cmp_z q6 q15 q2 q7 q1 (Tropic.Step.prod_right q6 g.val x q2 rfl q27) :);
                                     have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 x 11 rfl rfl) _ _ q19 m q29 (Tropic.Mag.rootMark q6 q15) :); have q33 := (fun (q31 : Tropic.Good q6 false false g.val) =>
                                     Tropic.Step.cmp_z q6 q15 q2 q7 q1 (Tropic.Step.prod_left q6 g.val x q2 rfl q31) :); have q43 := (fun (q24 : Tropic.Cmp q6 q25 q17 q7) => have q37 := (Tropic.Mag.weak _ _ _ _ _ _
                                     (@Tropic.spot_intro q6 _ 2 q17 11 rfl rfl) _ _ q19 q24 q36 (Tropic.Mag.twoMark q6 q15) :); have q38 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q15 _ (@Tropic.Mag.negUnit q6 _ _
                                     (@Tropic.Mag.ofOne q6 _ _ q19))) _ q37 :); have q39 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 2 q17 11 rfl rfl) _ q38 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                     have q40 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) _ _ q19 (And.right (cost g)) q33 q39 :); have q41 := (Tropic.Mag.plus _ _ _ _ q26 _
                                     (Tropic.Mag.plus _ _ _ _ q30 _ q40) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q6 _ 5 q2 11 rfl rfl) q1 q12 _ q41 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q42 :) :); have q47 := (Tropic.Mag.weak _ _ _ q25 _ _ q44 _ _ q45 (Tropic.Step.cost_ub _ _ q43) q36 q46 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _
                                     (@Tropic.Mag.weak q6 _ _ q9 q3 _ q45 q7 _ q19 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q6 q25 q17 q3 (Tropic.Step.cost_ub _ _ q43) q36) (@Tropic.Mag.leftMark q6 _ q9 _ q20)) :);
                                     have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q19))) _ q48 :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _
                                     (@Tropic.spot_intro q6 _ 2 q17 11 rfl rfl) _ q49 (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q44 q50) _
                                     (@Tropic.Mag.weak q6 _ _ q25 q3 _ q45 q17 _ q44 (@Tropic.Step.cost_lb q6 q3) (@Tropic.Step.cmp_link q6 q25 q17 q3 (Tropic.Step.cost_ub _ _ q43) q36) q46) :); have q52 := (Tropic.Mag.plus _ _ _ _
                                     (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q19)) _ q51 :); have q55 := (fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _
                                     (@Tropic.spot_intro q6 _ 3 q3 11 rfl rfl) q4 q12 _ q52 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q23 q53) :) :); have q56 := (Tropic.Op.impApp _ _
                                     (@Scale.res_approx G q3) (Classical.byContradiction q55) :); have q57 := (@Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q16) (@Iff.refl _) q56 :); have q62 := (Tropic.Step.cmp_link _ q25 _ _
                                     (Tropic.Step.cost_ub _ _ q43) q36 :); have q69 := (fun (q59 : Tropic.Cmp q6 q25 q3 q15) => have q63 := (Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q6 _ 8 q15 11 rfl rfl) _ _ q60
                                     (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_link _ _ _ _ q59 q62) (Tropic.Mag.twoMark q6 q15) :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q63) _ (@Tropic.Mag.plus q6 _ q15 _
                                     (@Tropic.Mag.weak q6 _ q15 q25 q17 _ q44 q3 _ q45 (Tropic.Step.cost_ub _ _ q43) q36 (Tropic.Mag.twoMark q6 q15)) _ (@Tropic.Mag.weak q6 _ q15 q25 q3 _ q45 q15 _
                                     (@Tropic.spot_intro q6 _ 8 q15 11 rfl rfl) q59 q62 (Tropic.Mag.twoMark q6 q15))) :); have q65 := (Tropic.Mag.forceMark _ _ _ _ _ q44 _ q64 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                     have q66 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) _ _ q19 (And.right (cost g)) q33 q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ q26 _
                                     (Tropic.Mag.plus _ _ _ _ q30 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ (@Tropic.spot_intro q6 _ 5 q2 11 rfl rfl) q1 q12 _ q67 (@Tropic.checked q6 _ _ 11 rfl rfl) :);
                                     (Tropic.Mag.finish _ _ q68 :) :); have q75 := (fun (q58 : ¬Tropic.Cmp q6 q25 q3 q16) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))
                                     (Tropic.Lin.ofSmall _ _ false _ true _ _ q70 q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q71 q58) :); have q73 := (Tropic.Lin.plus _ _ _ _ _
                                     (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ q16 _ (@Tropic.spot_intro q6 _ 0 q16 11 rfl rfl) q15 _ (@Tropic.spot_intro q6 _ 8 q15 11 rfl rfl) q3 _ q45 (@Tropic.Op.subRow q6 q3 q15))) _ q72 :);
                                     (Tropic.Lin.finish q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q16) fun h => q7) (Tropic.fork q6 2 (fun h => q17) (Tropic.fork q6 3 (fun h => q3) fun h =>
                                                                Q 510000000))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => q2) fun h => g.val) (Tropic.fork q6 7 (fun h => x) (Tropic.fork q6 8 (fun h => q15) fun h =>
                                     Tropic.Step.cost q6 q15))) }) false q3 true (Tropic.Pack.spot (Nat.pow 11 3)) q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
                                     (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q73 0
                                     (@Tropic.checked q6 _ _ 11 rfl rfl) q62 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75) q62 :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q78) _
                                     (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.weak q6 _ _ q25 q17 _ q44 q3 _ q45 (Tropic.Step.cost_ub _ _ q43) q36 (@Tropic.Mag.twoMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q25 q3 _ q45 q16 _ q71
                                     (Classical.byContradiction q75) q62 (@Tropic.Mag.twoMark q6 _))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q57 q76 _ q79 (@Tropic.checked q6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
                                   exact Classical.byContradiction q81)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_curve : Legal (curve (G:=G)) := by unfold curve; (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         let q6 := internalSpace Dyn
                                                                         let q10 := fixed ℝ
                                                                         have q25 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         have q26 := @IsOrderedRing.toPosMulMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q25)
                                                                         have q38 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q39 : Tropic.Kit := { K := NSA.Obj.El q10, field := instFieldHy, order := instLinearOrderHy, strict := q38 }
                                                                         let q40 := Q 509000000
                                                                         have q42 := fun (q37 : Tropic.Good q39 false false q40) => @Iff.mp (0 < q40) (¬Tropic.Good q39 true true q40) (Tropic.Op.ltNot q39 (Tropic.Step.zero q39) q40)
                                                                           (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q39 q40 true q37)
                                                                         let q43 := Tropic.Step.one q39
                                                                         have q44 := Tropic.Step.cmp_link q39 (Scale.v polish) q40 q43 (@And.right _ _ (@QS_cmp _)) q42
                                                                         have q45 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                         have q46 := @Iff.mp _ (¬Tropic.Cmp q39 q40 (Q 510000000) q43) (@Iff.refl _) (Q_gap q45)
                                                                         let q47 := Tropic.Step.cost q39 (Scale.v polish)
                                                                         have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                         have q51 := Tropic.Mag.rootMark q39 (Tropic.Mag.join q39 q40 (Scale.v G))
                                                                         let q71 := Tropic.Step.two q39
                                                                         have q76 := fun (q74 : Tropic.Good q39 false false q47) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
                                                                         have q86 := Tropic.Mag.twoMark q39 (Tropic.Mag.join q39 q40 (Scale.v G))
                                                                         have q91 := @Iff.mp _ (Tropic.Good q39 true true (Tropic.Op.sub q39 2 (Scale.v polish))) (Tropic.Op.leSub q39 2 (Scale.v polish)) (Scale.two_le (QS 509000000))
                                                                         have q116 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                                         exact fun (q1 : Probe) => have q124 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Gain) (q5 : Plot q4) => have q19 := (fun
                                                                           (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → NSA.Obj.El q10) (q11 : Plot q9) => have q14 := (fun (q12 : NSA.Obj.El q7.obj) =>
                                                                           @instMulHy._proof_1 ℝ Real.instMul ((q4 (ieval q8 q12)).val) (q9 q12) :); have q15 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                                           (Option Unit))) Transfer.Prog.empty q7 :); have q16 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q17 := (Plot.app (legal_val q7)
                                                                           (Plot.app (Plot.asLegal q5 q7) q16) :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q15 q17) q11 :);
                                                                           (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q18 :) :); have q20 := (@plot_fun q2 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i =>
                                                                           instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10) (fun i x => (q4 i).val * x) q19 :); have q29 := (fun (q21 : NSA.Obj.El q2.obj) => fun
                                                                           (q22 : NSA.Obj.El q10) (q23 : NSA.Obj.El q10) (q24 : q22 ≤ q23) => @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q26 q24 (nn (q4 q21)) :); have q30 := (@plot_proof _
                                                                           (fun i => Monotone fun x => (q4 i).val * x) q29 :); have q31 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Curve.legal_mk G q2) q20) q29 q30 :); have q105 := (fun
                                                                           (q32 : NSA.Obj.El q2.obj) => have q104 : (∀ ⦃q33 : NSA.Obj.El q10⦄, Scale.Mod G q33 → Scale.Mod G
                                                                                                          ((q4 q32).val * q33)) := (fun ⦃q33 : NSA.Obj.El q10⦄ (q34 : Scale.Mod G q33) => let q36 := ((q4 q32).val * q33 :);
                                                                           have q49 := (Tropic.spot_intro q39 ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2
                                                                                                                   (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val)
                                                                           (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2) fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 3 (Q 510000000) 11 rfl rfl :);
                                                                           have q50 := (Tropic.spot_intro q39 ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2
                                                                                                                   (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val)
                                                                           (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2) fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 1 q43 11 rfl rfl :);
                                                                           have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ q50 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.rightMark _ _ _ _ q51) :);
                                                                           have q53 := (Tropic.checked q39 ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2
                                                                                                                (fun h => Scale.v polish) fun h => Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val)
                                                                           (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2) fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl :); have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ q49 q46 q44 _ q52 q53 :); have q55 := (Tropic.Mag.ofUnit _ _
                                                                           (Tropic.Mag.join q39 q40 (Scale.v G)) _ (@Tropic.Mag.negUnit q39 _ _ (@Tropic.Mag.ofOne q39 _ _ q50)) :); have q56 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 5 ((q4 q32).val) 11 rfl rfl :); have q57 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 6 q33 11 rfl rfl :); have q58 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 4 q36 11 rfl rfl :); have q72 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q39 _ _
                                                                           (@Tropic.Mag.ofOne q39 _ _ q50)) :); have q84 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 0 q47 11 rfl rfl :); have q85 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 2 (Scale.v polish) 11 rfl rfl :); have q89 := (Tropic.Lin.ofZero _ _ true q43 _ (@Tropic.Lin.rzPlus q39 _ _
                                                                           (@Tropic.Lin.rscale q39 _ _ _ (@Tropic.spot_intro q39 _ 7 _ 11 rfl rfl) q43 _ q50 1 2 (@Tropic.Op.castRow q39 2)) _ (@Tropic.Lin.radd q39 _ _ _
                                                                           (@Tropic.spot_intro q39 _ 8 _ 11 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q39 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q39 _ _))) :); have q90 := (Tropic.spot_intro q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) 8 (Tropic.Op.sub q39 2 (Scale.v polish)) 11 rfl rfl :); have q94 := (fun (q88 : ¬Tropic.Promo q39 true q43
                                                                           (Scale.v polish)) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q85 q88)
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q43 _ _ _ q90 q91) :); (Tropic.Lin.finish q39
                                                                           ({ base := 11, env := Tropic.fork q39 3 (Tropic.fork q39 1 (Tropic.fork q39 0 (fun h => q47) fun h => q43) (Tropic.fork q39 2 (fun h => Scale.v polish) fun h =>
                                                                                Q 510000000)) (Tropic.fork q39 5 (Tropic.fork q39 4 (fun h => q36) fun h => (q4 q32).val) (Tropic.fork q39 6 (fun h => q33) (Tropic.fork q39 7 (fun h => 2)
                                                                           fun h => Tropic.Op.sub q39 2 (Scale.v polish)))) }) true q43 true (Tropic.Pack.spot (Nat.pow 11 1)) q50 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 1
                                                                           (@Tropic.checked q39 _ _ 11 rfl rfl) (Tropic.Step.pos_one q39) :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :);
                                                                           have q96 := (Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ q50 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q71 _ _ q95 q44) (@Tropic.Mag.leftMark q39 _ q40 _ q51) :);
                                                                           have q103 := (fun (q35 : ¬Scale.Mod G q36) => have q59 := (Tropic.Mag.ofMul _ _ _ _ q56 _ _ q57 _ _ q58 (@Eq.refl (NSA.Obj.El q10) q36) (Tropic.Step.cmp_z q39
                                                                           (Scale.v G) q36 q43 q35) :); have q60 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q39 q40 (Scale.v G)) _ q59 :); have q64 := (fun
                                                                           (q61 : Tropic.Good q39 false false q33) => have q62 := (Tropic.Step.prod_right q39 ((q4 q32).val) q33 q36 rfl q61 :); (Tropic.Step.cmp_z q39
                                                                           (Scale.v G) q36 q43 q35 q62 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ q50 q34 q64 (Tropic.Mag.rightMark _ _ _ _ q51) :); have q69 := (fun
                                                                           (q66 : Tropic.Good q39 false false (q4 q32).val) => have q67 := (Tropic.Step.prod_left q39 ((q4 q32).val) q33 q36 rfl q66 :); (Tropic.Step.cmp_z q39
                                                                           (Scale.v G) q36 q43 q35 q67 :) :); have q73 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q59 :); have q83 := (fun (q70 : Tropic.Cmp q39 q71 q47 q43) =>
                                                                           have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q39 _ 0 q47 11 rfl rfl) _ _ q50 q70 q76 (Tropic.Mag.twoMark q39 (Scale.v G)) :);
                                                                           have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q39 _ 0 q47 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q77)
                                                                           (@Tropic.checked q39 _ _ 11 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q50 (And.right (cost (q4 q32))) q69 q78 :);
                                                                           have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q39 _ _ _ q33 _ q57 q43 _ q50 q34 q64 (@Tropic.Mag.rootMark q39 _)) _ q79 :);
                                                                           have q81 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) _ q80 :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _ q58 q35 q44 _ q81
                                                                           (@Tropic.checked q39 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :); have q87 := (Tropic.Mag.weak _ _ _ q71 _ _ q84 _ _ q85
                                                                           (Tropic.Step.cost_ub _ _ q83) q76 q86 :); have q97 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q87 _ q96) :);
                                                                           have q98 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q39 _ 0 q47 11 rfl rfl) _ q97 (@Tropic.checked q39 _ _ 11 rfl rfl) :);
                                                                           have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q50 (And.right (cost (q4 q32))) q69 q98 :); have q100 := (Tropic.Mag.plus _ _ _ _
                                                                           (Tropic.Mag.plus _ _ _ _ q55 _ q60) _ (Tropic.Mag.plus _ _ _ _ q65 _ q99) :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ q50 _ _
                                                                           (@Tropic.spot_intro q39 _ 4 q36 11 rfl rfl) q35 q44 _ q100 (@Tropic.checked q39 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                           (Tropic.Mag.joinOut _ _ _ _ q54 q101) :) :); (Classical.byContradiction q103 :) :); (q104 :) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q31 q105
                                                                           (@plot_proof q2 _ q105) :); have q122 := (fun (q107 : NSA.Obj.El q2.obj) => fun (q108 : Probe) => have q119 := (fun (q109 : Probe) (q110 : NSA.Obj.El
                                                                           (Arr q109.obj q108.obj)) (q111 : NSA.Obj.El q109.obj → NSA.Obj.El q10) (q112 : Plot q111) => have q115 := (fun (q113 : NSA.Obj.El q109.obj) =>
                                                                           @instMulHy._proof_1 ℝ Real.instMul ((q4 q107).val) (q111 q113) :); have q117 := (@legal_auto _ _ _ q116 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                           ℝ) q10 Transfer.Prog.empty (q4 q107).val) q109 :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q115 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q117 q112) :) :);
                                                                           (@plot_fun q108 (fun i => NSA.Obj.El q10) (fun i x => NSA.Obj.El q10) q6 q6 (fun i => instLawElInternalSpaceDyn q10) (fun i x => instLawElInternalSpaceDyn q10)
                                                                           (fun i x => (q4 q107).val * x) q119 :) :); have q123 := (@plot_proof _ (fun i => Legal fun x => (q4 i).val * x) q122 :);
                                                                           (@Plot.app _ _ _ _ _ _ _ _ q106 q122 q123 :) :); (@plot_fun q1 (fun i => Gain) (fun i x => Curve G) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn)
                                                                                                                               (fun i x => Curve.instLawHomInternalSpaceDyn) (fun i g =>
                                                                                                                               { run := fun x => g.val * x, mono := curve._proof_3 g, mod := curve._proof_1 g G, legal := curve._proof_2 g }) q124 :))
theorem legal_cash : Legal (cash (G:=G)) := by unfold cash; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_res' J) (Plot.app (legal_val J) a)) (plot_proof fun i => mod G (x i))
theorem legal_on : Legal (on (E:=E)) := by unfold on; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Ray.legal_bend J_1) a_1) (Plot.app (legal_curve J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1))))

variable (X Y : E.Ray)

theorem open_on (w) : (g.on X) w = (X.bend (g.curve G)) w := rfl

theorem on_scale : g.on X = X.scale g.val (g.mod G) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal = Obj.Flag.scale (X.val w) g.val (mod G g) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @mod _ qi1 g
      have q2 := @id (∀ (w : NSA.Obj.El E.Ω), (on g X).val w = (Ray.scale X g.val q1).val w) q0
      exact Ray.pilot_eq _ _ q2)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve g G).run x = max g.val 0 * x from (by
                                                rename_i qi1
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                                have q3 := Obj.Stage.Eval.eq_iff q2 (Obj.Stage.Eval.scale q1 _ (@mod _ qi1 g))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal q3) q0)); intros; dsimp [curve]; rw [max_eq_left g.nn]

theorem pair : (g.on X).pair Y = g.cash G * X.pair Y := by
  unfold cash; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Y.val w) = Scale.res' G g.val (mod G g) * Obj.Flag.pair (X.val w)
                  (Y.val w) from (by
                   rename_i qi1
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := @mod _ qi1 g
                   have q2 := Stat.mul (@Ray.stat_pair G κ C E X Y) (Scale.res' G g.val q1)
                   have q3 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair ((on g X).val w) (Y.val w) = Scale.res' G g.val q1 * Obj.Flag.pair (X.val w) (Y.val w)) q0
                   exact Stat.same (@Ray.stat_pair G κ C E (on g X) Y) q2 q3)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve g G).run x * y = g.val * (x * y) from (by
                                                                                             rename_i qi1
                                                                                             set_option backward.isDefEq.respectTransparency false in
                                                                                             have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w))
                                                                                             have q2 := @Obj.Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w))
                                                                                             have q3 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q1 q2) (Obj.Stage.scalar_rep _ (@mod _ qi1 g))
                                                                                             have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                                                                             exact Obj.Stage.finish _ (Obj.Stage.eq (Obj.Stage.Eval.pair q4 q2) q3) q0)); intros; dsimp [curve]; ring

@[simp] theorem on_add : g.on (X+Y) = g.on X + g.on Y := by simp [on_scale]
@[simp] theorem on_zero : g.on (0:E.Ray) = 0 := by simp [on_scale]

theorem d2 : (g.on X).d2 (g.on Y) = g.cash G ^ 2 * X.d2 Y := by
  unfold cash; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.d (Obj.Flag.rescore (X.val w) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal) (Obj.Flag.rescore (Y.val w) (curve g G).run (curve g G).mono (curve g G).mod
                  (curve g G).legal) ^ 2 = Scale.res' G g.val (mod G g) ^ 2 * Obj.Flag.d (X.val w) (Y.val w) ^ 2 from (by
                   rename_i qi1
                   set_option backward.isDefEq.respectTransparency false in
                   have q1 := @mod _ qi1 g
                   have q2 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.d ((on g X).val w) ((on g Y).val w) ^ 2 = Scale.res' G g.val q1 ^ 2 * Obj.Flag.d (X.val w) (Y.val w) ^ 2 :) q0
                   exact Stat.same (@Ray.stat_d2 G κ C E (on g X) (on g Y)) (@Stat.mul G κ C E _ _ (@Ray.stat_d2 G κ C E X Y) _) q2)); intro w; 
                                 (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → ((curve g G).run x - (curve g G).run y) ^ 2 = g.val ^ 2 * (x - y) ^ 2 from (by
                                     rename_i qi1
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w))
                                     have q2 := @Obj.Stage.Eval.y G κ C (E.V w) (X.val w) (Y.val w) (Obj.stageOf (X.val w) (Y.val w))
                                     have q3 := Obj.Stage.Scalar.pow (Obj.Stage.scalar_rep _ (@mod _ qi1 g)) 2
                                     have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                     have q5 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                     have q6 := Obj.Stage.eq (Obj.Stage.Eval.d q4 q5) (Obj.Stage.Val.mul_l (Obj.Stage.Eval.d q1 q2) q3)
                                     exact Obj.Stage.finish _ q6 q0)); intros; dsimp [curve]; ring

theorem energy : (g.on X).energy = g.cash G ^ 2 * X.energy := by simpa using g.d2 X 0

theorem mul_on : (g*h).on X = g.on (h.on X) := by
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.rescore (X.val w) (curve (g * h) G).run (curve (g * h) G).mono (curve (g * h) G).mod (curve (g * h) G).legal = Obj.Flag.rescore (Obj.Flag.rescore (X.val w) (curve h G).run (curve h G).mono
     (curve h G).mod (curve h G).legal) (curve g G).run (curve g G).mono (curve g G).mod (curve g G).legal from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @id (∀ (w : NSA.Obj.El E.Ω), (on (g * h) X).val w = (on g (on h X)).val w) q0
      exact Ray.pilot_eq _ _ q1)); intro w; (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → (curve (g * h) G).run x = (curve g G).run ((curve h G).run x) from (by
                                                rename_i qi1
                                                set_option backward.isDefEq.respectTransparency false in
                                                have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (X.val w) (X.val w) (Obj.stageOf (X.val w) (X.val w))
                                                have q2 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve (g * h) G)) (@Curve.mod G (curve (g * h) G)) (@Curve.legal G (curve (g * h) G))
                                                have q3 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (curve h G)) (@Curve.mod G (curve h G)) (@Curve.legal G (curve h G))
                                                have q4 := Obj.Stage.Eval.rescore q3 _ (@Curve.mono G (curve g G)) (@Curve.mod G (curve g G)) (@Curve.legal G (curve g G))
                                                exact Obj.Stage.finish _ (Obj.Stage.Two.goal (Obj.Stage.Eval.eq_iff q2 q4)) q0)); intros; dsimp [curve]; ring

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
theorem pull (f) (X : (room Ω pos).Ray) : (g.on X).pull f = g.on (X.pull f) := rfl

variable {X Y} {F : Bay E (peak G)}

theorem near (e : X ≈ᵣ[peak G] Y) : g.on X ≈ᵣ[peak G] g.on Y := by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1
                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                    let q5 := Tropic.Step.one q4
                                                                    let q7 := Q 509000000
                                                                    have q9 := fun (q6 : Tropic.Good q4 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@And.left _ _
                                                                      (@Q_large _)) (Tropic.Step.of_zero q4 q7 true q6)
                                                                    let q10 := Scale.v polish
                                                                    have q11 := Tropic.Step.cmp_link q4 q10 q7 q5 (@And.right _ _ (@QS_cmp _)) q9
                                                                    let q12 := Scale.R.val (Scale.res G g.val)
                                                                    let q13 := Ray.d2 (on g X) (on g Y)
                                                                    let q14 := Scale.R.val q13
                                                                    let q15 := Scale.R.val (Ray.d2 X Y)
                                                                    let q16 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q15
                                                                    let q17 := Tropic.Step.cost q4 q10
                                                                    let q18 := Scale.R.val (Scale.res G q10)
                                                                    let q19 := q10 - q18
                                                                    have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q21 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => g.val - q12) fun h => q5)
                                                                                                       (Tropic.fork q4 2 (fun h => q14) (Tropic.fork q4 3 (fun h => q15) fun h => q12))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h =>
                                                                                                       Scale.R.val (cash g G) ^ 2) fun h => Scale.R.val (cash g G ^ 2) * q15) (Tropic.fork q4 7 (fun h => q16) (Tropic.fork q4 8 (fun h =>
                                                                                                       g.val) fun h => Tropic.Op.sub q4 q14 (Scale.R.val (cash g G ^ 2) * q15))))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10
                                                                      (fun h => q17) fun h => Tropic.Step.cost q4 q18) (Tropic.fork q4 12 (fun h => q18) (Tropic.fork q4 13 (fun h => q10) fun h => q19))) (Tropic.fork q4 16 (Tropic.fork q4 15
                                                                      (fun h => Q 510000000) fun h => 2) (Tropic.fork q4 17 (fun h => Tropic.Op.sub q4 2 q10) (Tropic.fork q4 18 (fun h => q7) fun h => Tropic.Step.zero q4)))) }
                                                                    have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl)
                                                                    have q23 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q22) 2
                                                                    have q24 := Tropic.spot_intro q4 q21 5 (Scale.R.val (cash g G) ^ 2 :) 23 rfl rfl
                                                                    let q27 := Tropic.Step.two q4
                                                                    have q28 := @Iff.mp (q14 = Scale.R.val (cash g G ^ 2 * Ray.d2 X Y) :) (Tropic.Good q4 false false (Tropic.Op.sub q4 q14 (Scale.R.val (cash g G ^ 2) * q15)) :)
                                                                      (@Tropic.Op.eqSub q4 q14 _) (@Iff.mp _ _ (@RTrop.eq G q13 _) (@d2 G qi1 κ C E g X Y))
                                                                    have q29 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q21 9 _ 23 rfl rfl) (Tropic.Step.of_zero _ _ true q28)
                                                                    have q37 := @Iff.mp _ (Tropic.Good q4 true false q14) (@RTrop.le G 0 q13) (@Ray.d2_nonneg G κ C E (on g X) (on g Y))
                                                                    have q48 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q15))
                                                                    have q59 := Tropic.spot_intro q4 q21 15 (Q 510000000) 23 rfl rfl
                                                                    have q60 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                    have q61 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Q 510000000) q5) (@Iff.refl _) (Q_gap q60)
                                                                    have q62 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q61) (@Tropic.Mag.rightMark q4 _ q7 _
                                                                      (@Tropic.Mag.rootMark q4 _))
                                                                    have q63 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) 23 rfl rfl
                                                                    have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ q59 q61 q11 _ q62 q63
                                                                    have q68 := fun (q66 : Tropic.Cmp q4 q18 q5 q15) => Iff.mp (Iff.refl (¬Grow (peak G) 1 (Ray.d2 X Y))) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q66)
                                                                    have q72 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                    have q76 := fun (q74 : Tropic.Good q4 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q74)
                                                                    have q85 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
                                                                    have q94 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q21 11 _ 23 rfl rfl) (Tropic.Mag.rootMark q4 q18)
                                                                    have q103 := @Iff.mp _ (¬Tropic.Cmp q4 q27 q7 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                                                    have q104 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) 23 rfl rfl
                                                                    have q106 := fun (q100 : Tropic.Cmp q4 q27 q17 q5) => have q101 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) _
                                                                      (@Tropic.Mag.plus q4 q21 q27 _ (@Tropic.Mag.ofUnit q4 q21 q27 _ (Tropic.Mag.negUnit _ _ _ q22)) _ (@Tropic.Mag.weak q4 q21 q27 q27 q17 _
                                                                      (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q100 q76 (@Tropic.Mag.rootMark q4 q27)))
                                                                      (@Tropic.checked q4 q21 _ 23 rfl rfl) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 18 q7 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (@And.right _ _ (QS_cmp 509000000)) q9 q101 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 18 q7 23 rfl rfl) q103 q11 _ q102 q104 :); (Tropic.Mag.finish _ _ q105 :)
                                                                    have q107 := Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q106) q76
                                                                    have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.left (QS_cmp 509000000)) q107
                                                                      (Tropic.Mag.leftMark _ _ _ _ q85)
                                                                    have q111 := fun (q99 : ¬Tropic.Cmp q4 (Scale.v G) q10 q5) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) q99 q11 _ q108 (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q109) :)
                                                                    have q112 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q111)
                                                                    have q113 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q19) (@Iff.refl _) q112
                                                                    have q115 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (Tropic.Op.subRow q4 q10 q18)
                                                                    have q116 := Tropic.Lin.rzPlus _ _ _ q115 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 16 _ 23 rfl rfl) q5 _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 17 _ 23 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 16 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
                                                                    have q123 := Tropic.spot_intro q4 q21 17 (Tropic.Op.sub q4 2 q10) 23 rfl rfl
                                                                    have q124 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 q10)) (Tropic.Op.leSub q4 2 q10) (Scale.two_le (QS 509000000))
                                                                    have q129 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                    have q130 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl)
                                                                    have q140 := fun (q95 : Tropic.Good q4 false false q18) => have q119 := (fun (q117 : Tropic.Promo q4 true q5 q18) => Tropic.Step.promo_sign _ _ _ _ q117
                                                                      (Tropic.Step.of_zero q4 q18 true q95) :); have q120 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q119 :);
                                                                      have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q116) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q120 :); have q127 := (fun
                                                                      (q114 : ¬Tropic.Promo q4 true q5 q19) => have q122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q114 :);
                                                                      have q125 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17)))
                                                                      (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q123 q124) :); (Tropic.Lin.finish q4 q21 true q5 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl)
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 12)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 17)) (Tropic.Pack.spot (Nat.pow 23 13)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Lin.plus _ _ _ _ _ q121 _ q125) 1 (@Tropic.checked q4 q21 _ 23 rfl rfl)
                                                                      (Tropic.Step.pos_one q4) :) :); have q128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q133 := (fun (q98 : Tropic.Cmp q4 q27 q10 q19) =>
                                                                      have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q130) _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q27 q17 _
                                                                      (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q106) q76 (@Tropic.Mag.twoMark q4 _)) _
                                                                      (@Tropic.Mag.weak q4 q21 _ q27 q10 _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q98 q107
                                                                      (@Tropic.Mag.twoMark q4 _))) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q113 (Tropic.Step.cmp_link _ q27 _ _ q128 q11) _ q131 (@Tropic.checked q4 q21 _ 23 rfl rfl) :);
                                                                      (Tropic.Mag.finish _ _ q132 :) :); have q134 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q133 :); have q138 := (fun
                                                                      (q96 : ¬Tropic.Cmp q4 q27 q10 q18) => have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q96 :);
                                                                      have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q134 :);
                                                                      have q136 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q10 _ (@Tropic.Lin.radd q4 q21 q19 _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q18 _
                                                                      (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (@Tropic.Op.subRow q4 q10 q18))) _ q135 :);
                                                                      (Tropic.Lin.finish q4 q21 false q10 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q136 0 (@Tropic.checked q4 q21 _ 23 rfl rfl) q107 :) :);
                                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) q107 q95 :)
                                                                    have q141 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q4 q18) q140
                                                                      (Tropic.Mag.twoMark q4 q18)
                                                                    have q161 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl) q15 _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 19 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q15)))
                                                                    have q162 := Tropic.spot_intro q4 q21 19 (Tropic.Step.zero q4) 23 rfl rfl
                                                                    have q163 := Tropic.Lin.ofGood _ _ false q16 true _ _ q162 rfl
                                                                    have q172 := Tropic.spot_intro q4 q21 6 (Scale.R.val (cash g G ^ 2) * q15 :) 23 rfl rfl
                                                                    have q181 := Tropic.Lin.ofZero _ _ false q12 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 0 _ 23 rfl rfl) q12 _
                                                                      (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) (@Tropic.Op.subRow q4 _ q12)))
                                                                    have q183 := Tropic.spot_intro q4 q21 0 (g.val - q12) 23 rfl rfl
                                                                    have q189 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v G) q18) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                    have q190 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v G) q18)
                                                                    have q194 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v G) q18)
                                                                    have q201 := fun (q1 : ¬Ray.Near (peak G) (on g X) (on g Y)) => have q35 := (fun (q34 : ¬Grow (peak G) 1 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :);
                                                                      have q36 := (@Iff.mp _ (Tropic.Cmp q4 q18 q5 q14) (@RTrop.grow G (peak G) 1 q13) (Classical.byContradiction q35) :); have q39 := (fun
                                                                      (q33 : Tropic.Good q4 true true q14) => Tropic.Step.cmp_link _ _ _ _ q36 q11 (Tropic.Step.sign_zero _ _ q37 q33) :); have q41 := (fun (q26 : (¬Tropic.Cmp q4 q27 q14
                                                                      (Scale.R.val (cash g G ^ 2) * q15) :)) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) q26 :);
                                                                      have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q29 :);
                                                                      have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q14 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 9 _ 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) (@Tropic.Op.subRow q4 q14 _))) _ q31 :);
                                                                      (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) q32 0 (@Tropic.checked q4 q21 _ 23 rfl rfl) q39 :) :);
                                                                      have q43 := (fun (q25 : Tropic.Good q4 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.cmp_link _ _ _ _ q36 q11)
                                                                      (@Tropic.Step.prod_left q4 _ q15 _ rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q4 q12 _ 1 rfl) q25)) :); have q44 := (Tropic.Mag.ofPow _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) _ _ q24 _ rfl q43 :); have q45 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q44) :);
                                                                      have q46 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q4 q21 _ (@Tropic.Mag.ofMul q4 q21 _ _ q24 q15 _ (@Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q27 q14 _ (Classical.byContradiction q41) (Tropic.Step.cmp_link _ _ _ _ q36 q11)))) :);
                                                                      have q51 := (fun (q49 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q36 q11) (@Tropic.Step.prod_right q4 _ q15 _ rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q15) q49)) :); have q52 := (Tropic.Op.impApp _ _
                                                                      (@Scale.R.gap G 0 (Ray.d2 X Y)) (Iff.mpr q48 q51) :); have q54 := (fun (q47 : ¬Tropic.Cmp q4 (Scale.v G) q5 q16) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q16) (@Iff.refl _) q52
                                                                      (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl)
                                                                      (Classical.byContradiction q54) q11 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q23 _ q45) _
                                                                      (Tropic.Mag.plus _ _ _ _ q46 _ q55) :); have q71 := (fun (q69 : Tropic.Good q4 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q36 q11) (@Tropic.Step.prod_right q4 _ q15 _ rfl q69) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 2) _
                                                                      (@Tropic.Mag.plus q4 q21 q18 _ (@Tropic.Mag.weak q4 q21 q18 q18 q5 _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q14 _ (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) q36 q11
                                                                      (@Tropic.Mag.rootMark q4 q18)) _ (@Tropic.Mag.ofUnit q4 q21 q18 _ q44)) :); have q158 := (fun (q57 : Tropic.Cmp q4 q27 q12 g.val) => have q83 := (fun
                                                                      (q65 : Tropic.Cmp q4 q27 q17 q5) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q65 q76 (Tropic.Mag.twoMark q4 q18) :); have q78 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q77) (@Tropic.checked q4 q21 _ 23 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.right (cost g)) (Tropic.Step.cmp_link _ _ _ _ q57 q43) q78 :);
                                                                      have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 q18 _ (@Tropic.Mag.ofMul q4 q21 _ _ q24 q15 _ (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q27 q14 _ (Classical.byContradiction q41) (Tropic.Step.cmp_link _ _ _ _ q36 q11)))) _
                                                                      (Tropic.Mag.times _ _ _ _ q79 2) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.plus q4 q21 q18 _ (@Tropic.Mag.weak q4 q21 q18 q27 q14 _
                                                                      (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) (Classical.byContradiction q41) (Tropic.Step.cmp_link _ _ _ _ q36 q11)
                                                                      (Tropic.Mag.twoMark q4 q18)) _ (@Tropic.Mag.times q4 q21 q18 _ (@Tropic.Mag.weak q4 q21 q18 q27 q12 _ (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) q57 q43 (Tropic.Mag.twoMark q4 q18)) 2)) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q68 q71 _ (Tropic.Mag.plus _ _ _ _ q73 _ q81)
                                                                      (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q82 :) :); have q84 := (Tropic.Step.cmp_link _ q27 _ _ (Tropic.Step.cost_ub _ _ q83) q76 :);
                                                                      have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.left (QS_cmp 509000000)) q84
                                                                      (Tropic.Mag.leftMark _ _ _ _ q85) :); have q89 := (fun (q58 : ¬Tropic.Cmp q4 (Scale.v G) q10 q5) => have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) q58 q11 _ q86 (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q64 q87) :) :); have q90 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q89) :); have q91 := (@Iff.mp _
                                                                      (¬Tropic.Cmp q4 (Scale.v G) q5 q19) (@Iff.refl _) q90 :); have q148 := (fun (q93 : Tropic.Cmp q4 q27 q10 q18) => have q142 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q94 _ q141) _ (@Tropic.Mag.plus q4 q21 q18 _ (@Tropic.Mag.weak q4 q21 q18 q27 q17 _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q76 (Tropic.Mag.twoMark q4 q18)) _ (@Tropic.Mag.weak q4 q21 q18 q27 q10 _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) q18 _ (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q93 q84 (Tropic.Mag.twoMark q4 q18))) :);
                                                                      have q143 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) _ q142 (@Tropic.checked q4 q21 _ 23 rfl rfl) :);
                                                                      have q144 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.right (cost g))
                                                                      (Tropic.Step.cmp_link _ _ _ _ q57 q43) q143 :); have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 q18 _ (@Tropic.Mag.ofMul q4 q21 _ _ q24 q15 _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q27 q14 _ (Classical.byContradiction q41)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q36 q11)))) _ (Tropic.Mag.times _ _ _ _ q144 2) :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q4 q21 q18 _
                                                                      (@Tropic.Mag.weak q4 q21 q18 q27 q14 _ (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) (Classical.byContradiction q41)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q36 q11) (Tropic.Mag.twoMark q4 q18)) _ (@Tropic.Mag.times q4 q21 q18 _ (@Tropic.Mag.weak q4 q21 q18 q27 q12 _
                                                                      (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) q57 q43 (Tropic.Mag.twoMark q4 q18)) 2)) :);
                                                                      have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q68 q71 _
                                                                      (Tropic.Mag.plus _ _ _ _ q73 _ q146) (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                      (Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q148 :); have q154 := (fun (q92 : ¬Tropic.Cmp q4 q27 q10 q19) => have q150 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                      (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q92 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q149 (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 23 14))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q10 _ (@Tropic.Lin.radd q4 q21 q19 _
                                                                      (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q4 q21 12 q18 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl)
                                                                      (@Tropic.Op.subRow q4 q10 q18))) _ q151 :); (Tropic.Lin.finish q4 q21 false q10 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl)
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) q152 0
                                                                      (@Tropic.checked q4 q21 _ 23 rfl rfl) q84 :) :); have q155 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q84 :); have q156 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q129 _ q130) _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q27 q17 _ (Tropic.spot_intro q4 q21 10 q17 23 rfl rfl) q10 _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q83) q76 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q21 _ q27 q10 _
                                                                      (Tropic.spot_intro q4 q21 13 q10 23 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) (Classical.byContradiction q154) q84 (@Tropic.Mag.twoMark q4 _))) :);
                                                                      have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 14 q19 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q91 q155 _ q156
                                                                      (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q157 :) :); have q166 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q11 :);
                                                                      have q168 := (fun (q160 : ¬Tropic.Cmp q4 q27 q16 q15) => have q164 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) q160 :);
                                                                      have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q163 (Tropic.Pack.spot (Nat.pow 23 3)) q164 :);
                                                                      (Tropic.Lin.finish q4 q21 false q16 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q165) 0
                                                                      (@Tropic.checked q4 q21 _ 23 rfl rfl) q166 :) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) (Classical.byContradiction q168) q166 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q173 := (Tropic.Step.cmp_link _ _ _ _
                                                                      (Classical.byContradiction q41) (Tropic.Step.cmp_link _ _ _ _ q36 q11) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q172 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl)
                                                                      (@Scale.R.mod G (cash g G ^ 2 * Ray.d2 X Y :)) q173 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q177 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) g.val q5) =>
                                                                      have q159 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) q158
                                                                      (Tropic.Step.cmp_z _ _ _ _ q2) :); have q170 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q159 2) _ q169 :); have q171 := (Tropic.Mag.strong _ _
                                                                      (Scale.v G) _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) q2 q11 :); have q175 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q174 _ q171) _ q170 :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 23 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q4 _ 8 _ 23 rfl rfl) q2 q11 _ (Tropic.Mag.plus _ _ _ _ q56 _ q175) (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :);
                                                                      have q178 := (Tropic.Op.impApp _ _ (@Scale.res_approx G g.val) (Classical.byContradiction q177) :); have q179 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (g.val - q12))
                                                                      (@Iff.refl _) q178 :); have q182 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 8 g.val 23 rfl rfl) q158 :); have q187 := (fun
                                                                      (q180 : ¬Tropic.Cmp q4 q27 q12 (g.val - q12)) => have q184 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q183 q180 :); have q185 := (Tropic.Lin.plus _ _ _ _
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q182 (Tropic.Pack.spot (Nat.pow 23 0)) q184 :); (Tropic.Lin.finish q4 q21 false q12 true (Tropic.Pack.spot
                                                                      (Nat.pow 23 4)) (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                                      (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
                                                                      (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q185) 0 (@Tropic.checked q4 q21 _ 23 rfl rfl) q43 :) :); have q188 := (Tropic.Step.cmp_link _ _ _ _
                                                                      (Classical.byContradiction q187) q43 :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _
                                                                      (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) q36 q11 (Tropic.Mag.rightMark _ _ _ _ q190) :); have q192 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.times _ _ _ _ q189 2) _ q191 :); have q193 := (Tropic.Mag.plus _ _ _ _ q192 _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.strong q4 q21 _ q18 q15 _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q68 q71) _ (@Tropic.Mag.ofUnit q4 q21 _ _ q44)) :);
                                                                      have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 2 q14 23 rfl rfl) _ _ q172 (Classical.byContradiction q41)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q36 q11) q194 :); have q196 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q4 q21 _ q27 q12 _
                                                                      (Tropic.spot_intro q4 q21 4 q12 23 rfl rfl) _ _ q183 (Classical.byContradiction q187) q43 q194) 2 :); have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q21 _ _
                                                                      (@Tropic.Mag.ofUnit q4 q21 _ _ (@Tropic.Mag.ofMul q4 q21 _ _ q24 q15 _ (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ q172 rfl q173)) _
                                                                      (@Tropic.Mag.strong q4 q21 _ _ _ _ q183 q5 _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q179 q188)) _ (Tropic.Mag.plus _ _ _ _ q195 _ q196) :);
                                                                      have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q179 q188 _
                                                                      (Tropic.Mag.plus _ _ _ _ q193 _ q197) (@Tropic.checked q4 q21 _ 23 rfl rfl) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q68 q71 _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ _ q5 _
                                                                      (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl) (Classical.byContradiction q54) q11 (@Tropic.Mag.leftMark q4 _ _ q18 q190)) _
                                                                      (@Tropic.Mag.weak q4 q21 _ q27 q16 _ (Tropic.spot_intro q4 q21 7 q16 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q21 3 q15 23 rfl rfl)
                                                                      (Classical.byContradiction q168) q166 q194)) (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q199) :)
                                                                    exact Classical.byContradiction q201)
theorem mild (m : X.Mild (peak G)) : (g.on X).Mild (peak G) := by (set_option backward.isDefEq.respectTransparency false in
                                                                   rename_i qi1
                                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                   let q5 := Tropic.Step.one q4
                                                                   let q7 := Q 509000000
                                                                   have q9 := fun (q6 : Tropic.Good q4 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@And.left _ _
                                                                     (@Q_large _)) (Tropic.Step.of_zero q4 q7 true q6)
                                                                   let q10 := Scale.v polish
                                                                   have q11 := Tropic.Step.cmp_link q4 q10 q7 q5 (@And.right _ _ (@QS_cmp _)) q9
                                                                   let q13 := Scale.R.val (Scale.res G g.val)
                                                                   let q15 := Tropic.Step.two q4
                                                                   let q16 := Scale.R.val (Ray.energy (on g X))
                                                                   have q17 := @Iff.mp (q16 = Scale.R.val (cash g G ^ 2 * Ray.energy X) :) (Tropic.Good q4 false false (Tropic.Op.sub q4 q16 (Scale.R.val (cash g G ^ 2) * Scale.R.val
                                                                     (Ray.energy X))) :) (@Tropic.Op.eqSub q4 q16 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@energy G qi1 κ C E g X))
                                                                   let q18 := Tropic.Step.cost q4 q10
                                                                   let q19 := Scale.R.val (Scale.res G q10)
                                                                   let q20 := q10 - q19
                                                                   let q21 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => g.val - q13) (Tropic.fork q4 1 (fun h => q5) fun h =>
                                                                                                      q16)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => Scale.R.val (Ray.energy X)) fun h => q13) (Tropic.fork q4 5 (fun h => Scale.R.val
                                                                                                      (cash g G) ^ 2) fun h => Scale.R.val (cash g G ^ 2) * Scale.R.val (Ray.energy X)))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7
                                                                     (fun h => g.val) fun h => Tropic.Op.sub q4 q16 (Scale.R.val (cash g G ^ 2) * Scale.R.val (Ray.energy X))) (Tropic.fork q4 9 (fun h => q18) fun h =>
                                                                     Tropic.Step.cost q4 q19)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => q19) fun h => q10) (Tropic.fork q4 13 (fun h => q20) fun h => Q 510000000))) }
                                                                   have q22 := Tropic.spot_intro q4 q21 8 (Tropic.Op.sub q4 q16 (Scale.R.val (cash g G ^ 2) * Scale.R.val (Ray.energy X)) :) 23 rfl rfl
                                                                   have q23 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q22 (Tropic.Step.of_zero _ _ true q17)
                                                                   have q30 := @Iff.mp _ (Tropic.Good q4 true false q16) (@RTrop.le G 0 (Ray.energy (on g X))) (@Ray.energy_nonneg G κ C E (on g X))
                                                                   have q37 := Tropic.spot_intro q4 q21 5 (Scale.R.val (cash g G) ^ 2 :) 23 rfl rfl
                                                                   have q48 := Tropic.spot_intro q4 q21 14 (Q 510000000) 23 rfl rfl
                                                                   have q49 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                                                   have q50 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Q 510000000) q5) (@Iff.refl _) (Q_gap q49)
                                                                   have q51 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q50) (@Tropic.Mag.rightMark q4 _ q7 _
                                                                     (@Tropic.Mag.rootMark q4 _))
                                                                   have q52 := Tropic.checked q4 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) 23 rfl rfl
                                                                   have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ q48 q50 q11 _ q51 q52
                                                                   have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl)
                                                                   have q56 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q55)
                                                                   have q57 := Tropic.spot_intro q4 q21 3 (Scale.R.val (Ray.energy X)) 23 rfl rfl
                                                                   have q61 := @Iff.mp _ (Tropic.Cmp q4 q19 (Scale.R.val (Ray.energy X)) q5) (@RTrop.grow G (peak G) (Ray.energy X) 1) m
                                                                   have q67 := fun (q65 : Tropic.Good q4 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q65)
                                                                   have q76 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
                                                                   have q99 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q55)
                                                                   have q100 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl)
                                                                   have q112 := Tropic.Lin.ofZero _ _ false q13 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 0 _ 23 rfl rfl) q13 _
                                                                     (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) (@Tropic.Op.subRow q4 _ q13)))
                                                                   have q114 := Tropic.spot_intro q4 q21 0 (g.val - q13) 23 rfl rfl
                                                                   have q120 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v G) q19)
                                                                   have q126 := Tropic.spot_intro q4 q21 6 (Scale.R.val (cash g G ^ 2) * Scale.R.val (Ray.energy X) :) 23 rfl rfl
                                                                   have q127 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Scale.v G) q19)
                                                                   have q133 := fun (q1 : ¬Ray.Mild (peak G) (on g X)) => have q29 := (fun (q28 : Tropic.Cmp q4 q19 q16 q5) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q28) :); have q32 := (fun
                                                                     (q27 : Tropic.Good q4 true true q16) => Tropic.Step.cmp_z _ _ _ _ q29 (Tropic.Step.sign_zero _ _ q30 q27) :); have q34 := (fun (q14 : (¬Tropic.Cmp q4 q15 q16 (Scale.R.val
                                                                     (cash g G ^ 2) * Scale.R.val (Ray.energy X)) :)) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) q14 :);
                                                                     have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q23 :);
                                                                     have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 _ _ q16 _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q4 _ 6 _ 23 rfl rfl) q16 _ (@Tropic.spot_intro q4 _ 2 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 _))) _ q25 :); (Tropic.Lin.finish q4 q21 true q16 true
                                                                     (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                                                     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) q26 0 (@Tropic.checked q4 q21 _ 23 rfl rfl) q32 :) :); have q36 := (fun (q12 : Tropic.Good q4 false false q13) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Step.prod_left q4 _ _ _ rfl (@Iff.mpr _ _
                                                                     (@Tropic.Step.pow_zero_link q4 q13 _ 1 rfl) q12)) :); have q38 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) _ _ q37 _ (@Eq.refl (Hy ℝ)
                                                                     (Scale.R.val (cash g G) ^ 2 :)) q36 :); have q39 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q38) :); have q40 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 23 rfl rfl))) _ q39 :); have q43 := (fun (q41 : (Tropic.Good q4 false false
                                                                     (Scale.R.val (cash g G) ^ 2) :)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     (@Tropic.Step.prod_left q4 _ _ _ rfl q41) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (@Scale.R.mod G
                                                                     (cash g G ^ 2 :)) q43 (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q60 := (fun (q58 : Tropic.Good q4 false false (Scale.R.val (Ray.energy X))) =>
                                                                     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29) (@Tropic.Step.prod_right q4 _ _ _ rfl q58) :);
                                                                     have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q61 q60 (Tropic.Mag.rootMark q4 q19) :);
                                                                     have q63 := (Tropic.Mag.plus _ _ _ _ q62 _ (@Tropic.Mag.ofUnit q4 q21 q19 _ q38) :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q56 2) _ q63 :);
                                                                     have q103 := (fun (q46 : Tropic.Cmp q4 q15 q13 g.val) => have q74 := (fun (q54 : Tropic.Cmp q4 q15 q18 q5) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q54 q67 (Tropic.Mag.twoMark q4 q19) :);
                                                                     have q69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q68) (@Tropic.checked q4 q21 _ 23 rfl rfl) :);
                                                                     have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.right (cost g))
                                                                     (Tropic.Step.cmp_link _ _ _ _ q46 q36) q69 :); have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 q19 _ (@Tropic.Mag.ofMul q4 q21 _ _ q37 _ _ q57 _ _
                                                                     (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q15 q16 _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29)))) _
                                                                     (Tropic.Mag.times _ _ _ _ q70 2) :); have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q4 q21 q19 _ (@Tropic.Mag.weak q4 q21 q19 q15 q16 _
                                                                     (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     (Tropic.Mag.twoMark q4 q19)) _ (@Tropic.Mag.times q4 q21 q19 _ (@Tropic.Mag.weak q4 q21 q19 q15 q13 _ (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) q46 q36 (Tropic.Mag.twoMark q4 q19)) 2)) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) q29 q11 _ (Tropic.Mag.plus _ _ _ _ q64 _ q72)
                                                                     (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q73 :) :); have q75 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.cost_ub _ _ q74) q67 :);
                                                                     have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.left (QS_cmp 509000000)) q75
                                                                     (Tropic.Mag.leftMark _ _ _ _ q76) :); have q80 := (fun (q47 : ¬Tropic.Cmp q4 (Scale.v G) q10 q5) => have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) q47 q11 _ q77 (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                     (Tropic.Mag.joinOut _ _ _ _ q53 q78) :) :); have q81 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q80) :); have q82 := (@Iff.mp _
                                                                     (¬Tropic.Cmp q4 (Scale.v G) q5 q20) (@Iff.refl _) q81 :); have q91 := (fun (q84 : Tropic.Cmp q4 q15 q10 q19) => have q85 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.plus q4 q21 q19 _ (@Tropic.Mag.marked q4 q21 q19 q19 _ (@Tropic.spot_intro q4 q21 10 _ 23 rfl rfl) (Tropic.Mag.rootMark q4 q19)) _
                                                                     (@Tropic.Mag.weak q4 q21 q19 q15 q19 _ (Tropic.spot_intro q4 q21 11 q19 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 10 _ 23 rfl rfl) (@Tropic.Step.cost_lb q4 q19)
                                                                     (@Tropic.Step.cmp_link q4 q15 q10 q19 q84 q75) (Tropic.Mag.twoMark q4 q19))) _ (@Tropic.Mag.plus q4 q21 q19 _ (@Tropic.Mag.weak q4 q21 q19 q15 q18 _
                                                                     (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q74) q67 (Tropic.Mag.twoMark q4 q19)) _
                                                                     (@Tropic.Mag.weak q4 q21 q19 q15 q10 _ (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) q19 _ (Tropic.spot_intro q4 q21 11 q19 23 rfl rfl) q84 q75
                                                                     (Tropic.Mag.twoMark q4 q19))) :); have q86 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl) _ q85 (@Tropic.checked q4 q21 _ 23 rfl rfl) :);
                                                                     have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (And.right (cost g))
                                                                     (Tropic.Step.cmp_link _ _ _ _ q46 q36) q86 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q21 q19 _ (@Tropic.Mag.ofMul q4 q21 _ _ q37 _ _ q57 _ _
                                                                     (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q15 q16 _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29)))) _
                                                                     (Tropic.Mag.times _ _ _ _ q87 2) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.plus q4 q21 q19 _ (@Tropic.Mag.weak q4 q21 q19 q15 q16 _
                                                                     (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     (Tropic.Mag.twoMark q4 q19)) _ (@Tropic.Mag.times q4 q21 q19 _ (@Tropic.Mag.weak q4 q21 q19 q15 q13 _ (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) _ _
                                                                     (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) q46 q36 (Tropic.Mag.twoMark q4 q19)) 2)) :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) q29 q11 _ (Tropic.Mag.plus _ _ _ _ q64 _ q89)
                                                                     (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :) :); have q92 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                     (Tropic.spot_intro q4 q21 11 q19 23 rfl rfl) q91 :); have q97 := (fun (q83 : ¬Tropic.Cmp q4 q15 q10 q20) => have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                     (Tropic.spot_intro q4 q21 13 q20 23 rfl rfl) q83 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) q92 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 23 13))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q21 _ q10 _ (@Tropic.Lin.radd q4 q21 q20 _
                                                                     (Tropic.spot_intro q4 q21 13 q20 23 rfl rfl) q19 _ (@Tropic.spot_intro q4 q21 11 q19 23 rfl rfl) q10 _ (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl)
                                                                     (@Tropic.Op.subRow q4 q10 q19))) _ q94 :); (Tropic.Lin.finish q4 q21 false q10 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q95 0
                                                                     (@Tropic.checked q4 q21 _ 23 rfl rfl) q75 :) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q75 :); have q101 := (Tropic.Mag.plus _ _ _ _
                                                                     (Tropic.Mag.plus _ _ _ _ q99 _ q100) _ (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.weak q4 q21 _ q15 q18 _ (Tropic.spot_intro q4 q21 9 q18 23 rfl rfl) q10 _
                                                                     (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) (Tropic.Step.cost_ub _ _ q74) q67 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q21 _ q15 q10 _
                                                                     (Tropic.spot_intro q4 q21 12 q10 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 13 q20 23 rfl rfl) (Classical.byContradiction q97) q75 (@Tropic.Mag.twoMark q4 _))) :);
                                                                     have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 13 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q82 q98 _ q101
                                                                     (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :); have q108 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) g.val q5) =>
                                                                     have q45 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) q2 q11 :);
                                                                     have q104 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) q103
                                                                     (Tropic.Step.cmp_z _ _ _ _ q2) :); have q105 := (Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.times _ _ _ _ q104 2) :); have q106 := (Tropic.Mag.plus _ _ _ _ q40 _
                                                                     (Tropic.Mag.plus _ _ _ _ q44 _ q105) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 1 q5 23 rfl rfl) _ _
                                                                     (@Tropic.spot_intro q4 _ 7 _ 23 rfl rfl) q2 q11 _ q106 (@Tropic.checked q4 q21 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :) :); have q109 := (Tropic.Op.impApp _ _
                                                                     (@Scale.res_approx G g.val) (Classical.byContradiction q108) :); have q110 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 (g.val - q13)) (@Iff.refl _) q109 :);
                                                                     have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q21 7 g.val 23 rfl rfl) q103 :); have q118 := (fun (q111 : ¬Tropic.Cmp q4 q15 q13
                                                                     (g.val - q13)) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q114 q111 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 23 7))) q113 (Tropic.Pack.spot (Nat.pow 23 0)) q115 :); (Tropic.Lin.finish q4 q21 false q13 true (Tropic.Pack.spot (Nat.pow 23 4))
                                                                     (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                                                     (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.spot
                                                                     (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 0 (@Tropic.checked q4 q21 _ 23 rfl rfl) q36 :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _
                                                                     (Classical.byContradiction q118) q36 :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ q57 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q61 q60
                                                                     (Tropic.Mag.rightMark _ _ _ _ q120) :); have q122 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v G) q19) _ q38 :); have q123 := (Tropic.Mag.plus _ _ _ _
                                                                     (@Tropic.Mag.plus q4 q21 _ _ (@Tropic.Mag.times q4 q21 _ _ (@Tropic.Mag.ofUnit q4 q21 _ _ (Tropic.Mag.negUnit _ _ _ q55)) 2) _ (@Tropic.Mag.strong q4 q21 _ q19 q5 _
                                                                     (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) q29 q11)) _ (Tropic.Mag.plus _ _ _ _ q121 _ q122) :);
                                                                     have q124 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Scale.v G) q19) _ (@Tropic.Mag.ofMul q4 q21 _ _ q37 _ _ q57 _ _ (@Tropic.spot_intro q4 q21 6 _ 23 rfl rfl) rfl
                                                                     (@Tropic.Step.cmp_link q4 q15 q16 _ (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29))) :); have q125 := (Tropic.Mag.strong _ _ (Tropic.Mag.join q4
                                                                     (Scale.v G) q19) _ _ _ q114 _ _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q110 q119 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                     (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) _ _ q126 (Classical.byContradiction q34) (Tropic.Step.cmp_z _ _ _ _ q29) q127 :); have q129 := (Tropic.Mag.times _ _ _ _
                                                                     (@Tropic.Mag.weak q4 q21 _ q15 q13 _ (Tropic.spot_intro q4 q21 4 q13 23 rfl rfl) _ _ q114 (Classical.byContradiction q118) q36 q127) 2 :);
                                                                     have q130 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q124 _ q125) _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) :); have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                     (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q110 q119 _ (Tropic.Mag.plus _ _ _ _ q123 _ q130)
                                                                     (@Tropic.checked q4 q21 _ 23 rfl rfl) :); have q132 := (Tropic.Mag.joinOut _ _ _ _ q131 (@Tropic.Mag.forceOut q4 q21 _ q19 q5 _
                                                                     (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) q29 q11 _ (@Tropic.Mag.weak q4 q21 _ _ q16 _
                                                                     (Tropic.spot_intro q4 q21 2 q16 23 rfl rfl) q5 _ (Tropic.spot_intro q4 q21 1 q5 23 rfl rfl) (@Scale.R.mod G _) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                                     (@Tropic.Mag.leftMark q4 _ _ q19 q120)) (@Tropic.checked q4 q21 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q132 :)
                                                                   exact Classical.byContradiction q133)

theorem beam (x : F.Beam X Y) : F.Beam (g.on X) (g.on Y) := by
  rw [on_scale,on_scale]; exact x.scale _ (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                               let q5 := Tropic.Step.one q4
                                               let q7 := Q 509000000
                                               have q9 := fun (q6 : Tropic.Good q4 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q4 true true q7) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q7) (@And.left _ _ (@Q_large _))
                                                 (Tropic.Step.of_zero q4 q7 true q6)
                                               let q10 := Scale.v polish
                                               have q11 := Tropic.Step.cmp_link q4 q10 q7 q5 (@And.right _ _ (@QS_cmp _)) q9
                                               let q13 := Scale.R.val (Scale.res G q10)
                                               let q14 := Scale.R.val (Scale.res G g.val)
                                               let q16 := Tropic.Step.cost q4 q10
                                               let q17 := q10 - q13
                                               let q18 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => g.val - q14) fun h => q5) (Tropic.fork q4 2 (fun h => q14) (Tropic.fork q4 3
                                                                                  (fun h => g.val) fun h => q16))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 q13) fun h => q13) (Tropic.fork q4 7 (fun h => q10)
                                                 (Tropic.fork q4 8 (fun h => q17) fun h => Q 510000000))) }
                                               let q21 := Tropic.Step.two q4
                                               have q23 := Tropic.spot_intro q4 q18 9 (Q 510000000) 9 rfl rfl
                                               have q24 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                               have q25 := @Iff.mp _ (¬Tropic.Cmp q4 q7 (Q 510000000) q5) (@Iff.refl _) (Q_gap q24)
                                               have q26 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rightMark q4 _ q7 _
                                                 (@Tropic.Mag.rootMark q4 _))
                                               have q27 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))))) 9 rfl rfl
                                               have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) _ _ q23 q25 q11 _ q26 q27
                                               have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl)
                                               have q32 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q31)
                                               have q35 := fun (q33 : Tropic.Good q4 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q33)
                                               have q43 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q7 (Scale.v G))
                                               have q64 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q31)
                                               have q65 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl)
                                               have q75 := Tropic.Lin.ofZero _ _ false q14 _ (@Tropic.Lin.rzNeg q4 q18 _ (@Tropic.Lin.radd q4 q18 _ _ (@Tropic.spot_intro q4 q18 0 _ 9 rfl rfl) q14 _
                                                 (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) (@Tropic.Op.subRow q4 _ q14)))
                                               have q77 := Tropic.spot_intro q4 q18 0 (g.val - q14) 9 rfl rfl
                                               have q84 := Tropic.checked q4 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9 2)))))) 9 rfl rfl
                                               have q86 := fun (q1 : ¬Grow (peak G) (Scale.res G g.val) 1) => have q15 := (fun (q12 : Tropic.Cmp q4 q13 q14 q5) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q12) :);
                                                 have q19 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) (@Scale.R.mod G (Scale.res G g.val))
                                                 (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q68 := (fun (q20 : Tropic.Cmp q4 q21 q14 g.val) => have q30 := (Tropic.Step.cmp_link _ _ _ _ q20
                                                 (Tropic.Step.cmp_z _ _ _ _ q15) :); have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) q20
                                                 (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q4 q13) :); have q41 := (fun (q29 : Tropic.Cmp q4 q21 q16 q5) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) q29 q35 (Tropic.Mag.twoMark q4 q13) :); have q37 := (Tropic.Mag.forceMark _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q32 _ q36) (@Tropic.checked q4 q18 _ 9 rfl rfl) :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) (And.right (cost g)) q30 q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) q15 q11 _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) (@Tropic.checked q4 q18 _ 9 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_ub _ _ q41) q35 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) (And.left (QS_cmp 509000000)) q42 (Tropic.Mag.leftMark _ _ _ _ q43) :); have q47 := (fun
                                                 (q22 : ¬Tropic.Cmp q4 (Scale.v G) q10 q5) => have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) _ _
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) q22 q11 _ q44 (@Tropic.checked q4 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q28 q45) :) :);
                                                 have q48 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q47) :); have q49 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5 q17) (@Iff.refl _) q48 :);
                                                 have q56 := (fun (q51 : Tropic.Cmp q4 q21 q10 q13) => have q52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q18 q13 _ (@Tropic.Mag.marked q4 q18 q13 q13 _
                                                 (@Tropic.spot_intro q4 q18 5 _ 9 rfl rfl) (@Tropic.Mag.rootMark q4 q13)) _ (@Tropic.Mag.weak q4 q18 q13 q21 q13 _ (Tropic.spot_intro q4 q18 6 q13 9 rfl rfl) _ _
                                                 (@Tropic.spot_intro q4 q18 5 _ 9 rfl rfl) (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_link q4 q21 q10 q13 q51 q42) (Tropic.Mag.twoMark q4 q13))) _ (@Tropic.Mag.plus q4 q18 q13 _
                                                 (@Tropic.Mag.weak q4 q18 q13 q21 q16 _ (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl) q10 _ (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q35
                                                 (Tropic.Mag.twoMark q4 q13)) _ (@Tropic.Mag.weak q4 q18 q13 q21 q10 _ (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) q13 _ (Tropic.spot_intro q4 q18 6 q13 9 rfl rfl) q51 q42
                                                 (Tropic.Mag.twoMark q4 q13))) :); have q53 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl) _ q52 (@Tropic.checked q4 q18 _ 9 rfl rfl) :);
                                                 have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) (And.right (cost g)) q30 q53 :);
                                                 have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) q15 q11 _ (Tropic.Mag.plus _ _ _ _ q54 _ q39)
                                                 (@Tropic.checked q4 q18 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 6 q13 9 rfl rfl) q56 :);
                                                 have q62 := (fun (q50 : ¬Tropic.Cmp q4 q21 q10 q17) => have q58 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 8 q17 9 rfl rfl) q50 :);
                                                 have q59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ _
                                                 (@Tropic.Lin.ofZero q4 q18 _ q10 _ (@Tropic.Lin.radd q4 q18 q17 _ (Tropic.spot_intro q4 q18 8 q17 9 rfl rfl) q13 _ (@Tropic.spot_intro q4 q18 6 q13 9 rfl rfl) q10 _
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) (@Tropic.Op.subRow q4 q10 q13))) _ q59 :); (Tropic.Lin.finish q4 q18 false q10 true (Tropic.Pack.spot (Nat.pow 9 7))
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 8))))) q60 0
                                                 (@Tropic.checked q4 q18 _ 9 rfl rfl) q42 :) :); have q63 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q42 :); have q66 := (Tropic.Mag.plus _ _ _ _
                                                 (Tropic.Mag.plus _ _ _ _ q64 _ q65) _ (@Tropic.Mag.plus q4 q18 _ _ (@Tropic.Mag.weak q4 q18 _ q21 q16 _ (Tropic.spot_intro q4 q18 4 q16 9 rfl rfl) q10 _
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) (Tropic.Step.cost_ub _ _ q41) q35 (@Tropic.Mag.twoMark q4 _)) _ (@Tropic.Mag.weak q4 q18 _ q21 q10 _
                                                 (Tropic.spot_intro q4 q18 7 q10 9 rfl rfl) q17 _ (Tropic.spot_intro q4 q18 8 q17 9 rfl rfl) (Classical.byContradiction q62) q42 (@Tropic.Mag.twoMark q4 _))) :);
                                                 have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q18 8 q17 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) q49 q63 _ q66 (@Tropic.checked q4 q18 _ 9 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q67 :) :); have q71 := (fun (q2 : ¬Tropic.Cmp q4 (Scale.v G) g.val q5) => have q69 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                                 (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) q68 (Tropic.Step.cmp_z _ _ _ _ q2) :); have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (@Tropic.spot_intro q4 _ 1 q5 9 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q2 q11 _ (Tropic.Mag.plus _ _ _ _ q19 _ q69) (@Tropic.checked q4 q18 _ 9 rfl rfl) :);
                                                 (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Op.impApp _ _ (@Scale.res_approx G g.val) (Classical.byContradiction q71) :); have q73 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q5
                                                 (g.val - q14)) (@Iff.refl _) q72 :); have q76 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q18 3 g.val 9 rfl rfl) q68 :); have q80 := (fun (q74 : ¬Tropic.Cmp q4 q21 q14
                                                 (g.val - q14)) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q76 (Tropic.Pack.spot (Nat.pow 9 0))
                                                 (Tropic.Lin.ofSmall _ _ false _ false _ _ q77 q74) :); (Tropic.Lin.finish q4 q18 false q14 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))))
                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 0 (@Tropic.checked q4 q18 _ 9 rfl rfl)
                                                 (Tropic.Step.cmp_z _ _ _ _ q15) :) :); have q81 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q82 := (Tropic.Mag.strong _ _
                                                 (Scale.v G) _ _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) q15 q11 :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q4 q18 2 q14 9 rfl rfl) _ _ q77 (Classical.byContradiction q80) (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                 have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q77 _ _ (Tropic.spot_intro q4 q18 1 q5 9 rfl rfl) q73 q81 _ (Tropic.Mag.plus _ _ _ _ q82 _ q83) q84 :); (Tropic.Mag.finish _ _ q85 :)
                                               exact Classical.byContradiction q86))
theorem span (x : F.Span X) : F.Span (g.on X) := (g.beam x.choose_spec).span

theorem fold {n} {a : HFin n → E.Ray} {P : ℕˢ → E.Ray}
    (f : Fold (peak G) a P) :
    Fold (peak G) (fun i => g.on (a i)) (fun i => g.on (P i)) where
  leg := by have : Legal a := f.leg; exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (legal_on J) (legal_auto g J)) (Plot.app (this J) a_1)
  legal := by have : Legal P := f.legal; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_on J) (legal_auto g J)) (Plot.app (this J) a)
  zero := by simpa using g.near f.zero
  mild i b := g.mild (f.mild i b)
  step i := by simpa using g.near (f.step i)

end Gain
open Gain

/-- Base unit. -/
def cool : Gain := ⟨K⁻¹,by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (Q 507000000)
                            have q7 := fun (q2 : ¬Tropic.Good q4 true false K⁻¹) => @Iff.mp (0 < Q 507000000) (¬Tropic.Good q4 true true (Q 507000000)) q5 (@And.left _ _ (@Q_large _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q4 _ _ rfl _ _)
                              (@Tropic.Step.sign_cover q4 _ q2))
                            have q8 := fun (q1 : ¬0 ≤ K⁻¹) => q1 (Classical.byContradiction q7)
                            exact Classical.byContradiction q8),by (set_option backward.isDefEq.respectTransparency false in
                                                                    have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                    let q5 := Q 507000000
                                                                    have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                    have q7 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                    have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 0
                                                                      (Tropic.Step.one q4) 9 rfl rfl
                                                                    have q9 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.ofOne _ _ _ q8)
                                                                    have q14 := fun (q10 : Tropic.Good q4 false false q5) => have q11 := (Iff.mpr (Tropic.Step.inv_good q4 q5 (K⁻¹) rfl false false) q10 :); have q12 := (Iff.mp
                                                                      (Tropic.Step.inv_good q4 q5 (K⁻¹) rfl true true) (Tropic.Step.of_zero q4 (K⁻¹) true q11) :);
                                                                      (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q12 :)
                                                                    have q15 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 2 q5 9 rfl rfl
                                                                    have q16 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) 1 (K⁻¹) 9 rfl rfl
                                                                    have q17 := Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K⁻¹)) q14
                                                                    have q18 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q17)
                                                                    have q19 := Tropic.Mag.strong _ _ (Scale.v polish) _ _ _ q8 _ _ q15 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
                                                                    have q20 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q18 _ q19)
                                                                    have q21 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => K⁻¹) fun h => q5) }) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                      (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                                    have q23 := fun (q1 : ¬Scale.Mod polish K⁻¹) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q16 q1 q7 _ q20 q21 :); (Tropic.Mag.finish _ _ q22 :)
                                                                    exact Classical.byContradiction q23)⟩
@[simp] theorem cool_val : cool.val = K⁻¹ := rfl

/-- Variance unit. -/
def dry : Gain := ⟨(K^2)⁻¹,by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               have q3 := Tropic.Step.inv_good ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (K ^ 2 :) ((K ^ 2)⁻¹ :) rfl true false
                               have q4 := Tropic.Step.pow_even ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (Q 507000000) (K ^ 2 :) 1 rfl
                               have q5 := fun (q1 : (¬0 ≤ (K ^ 2)⁻¹ :)) => q1 (Iff.mpr q3 q4)
                               exact Classical.byContradiction q5),by (set_option backward.isDefEq.respectTransparency false in
                                                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                       let q5 := Q 507000000
                                                                       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                                       have q7 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                                       have q8 := Tropic.spot_intro q4 (({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => (K ^ 2)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                         q5) fun h => K ^ 2) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 15 rfl rfl
                                                                       have q9 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.ofOne _ _ _ q8)
                                                                       have q12 := fun (q10 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                         (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q10)
                                                                       have q13 := Tropic.spot_intro q4 (({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => (K ^ 2)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                         q5) fun h => K ^ 2) } : (Tropic.Basis q4)) :) 2 q5 15 rfl rfl
                                                                       have q14 := Tropic.spot_intro q4 (({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => (K ^ 2)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                         q5) fun h => K ^ 2) } : (Tropic.Basis q4)) :) 3 (K ^ 2 :) 15 rfl rfl
                                                                       have q15 := Tropic.Mag.ofPow _ _ _ _ q13 _ _ q14 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K ^ 2 :)) q12
                                                                       have q16 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q15)
                                                                       have q17 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 3) _ q16
                                                                       have q21 := fun (q18 : (Tropic.Good q4 false false (K ^ 2) :)) => have q19 := (Tropic.Step.of_zero q4 q5 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 q5 _ 1
                                                                         (@Eq.refl (NSA.Obj.El (fixed ℝ)) (K ^ 2 :))) q18) :); (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                                                                                  (@Q_large _)) q19 :)
                                                                       have q22 := Tropic.Mag.ofInv _ _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 1 _ 15 rfl rfl) rfl q21
                                                                       have q23 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                       have q24 := Tropic.Mag.strong _ _ (Scale.v polish) _ _ _ q8 _ _ q13 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
                                                                       have q25 := Tropic.Mag.plus _ _ _ _ q23 _ (Tropic.Mag.times _ _ _ _ q24 2)
                                                                       have q26 := Tropic.spot_intro q4 (({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => (K ^ 2)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                         q5) fun h => K ^ 2) } : (Tropic.Basis q4)) :) 1 ((K ^ 2)⁻¹ :) 15 rfl rfl
                                                                       have q27 := Tropic.checked q4 (({ base := 15, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => (K ^ 2)⁻¹) (Tropic.fork q4 2 (fun h => q5)
                                                                         fun h => K ^ 2) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 15 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                         (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 15 0)))) 2)))) 15 rfl rfl
                                                                       have q29 := fun (q1 : (¬Scale.Mod polish (K ^ 2)⁻¹ :)) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q26 q1 q7 _ (Tropic.Mag.plus _ _ _ _ q17 _ q25) q27 :);
                                                                         (Tropic.Mag.finish _ _ q28 :)
                                                                       exact Classical.byContradiction q29)⟩
@[simp] theorem dry_val : dry.val = (K^2)⁻¹ := rfl

/-- Averaging factor for bank. -/
def pool : Gain := ⟨(N : ℝˢ)⁻¹,by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   have q3 := Tropic.Step.inv_good ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hnatCast N) ((hnatCast N)⁻¹) rfl true false
                                   have q4 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 ((hnatCast N)⁻¹))) => q1 (Iff.mpr q3 (trop_hnatCast (QN 506000000)))
                                   exact Classical.byContradiction q4),by (set_option backward.isDefEq.respectTransparency false in
                                                                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
                                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                           let q5 := Q 506000000
                                                                           let q6 := Tropic.Step.one q4
                                                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509000000) q6) (@Iff.refl _) (Q_gap q2)
                                                                           have q8 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                                           have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                             hnatCast N) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) 0 q6 11 rfl rfl
                                                                           have q10 := Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.ofOne _ _ _ q9)
                                                                           have q12 := Tropic.Step.inv_good q4 (hnatCast N) ((hnatCast N)⁻¹) rfl false false
                                                                           have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                             hnatCast N) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) 2 (hnatCast N) 11 rfl rfl
                                                                           have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                             hnatCast N) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) 1 ((hnatCast N)⁻¹) 11 rfl rfl
                                                                           have q20 := Tropic.Mag.strong _ _ (Scale.v polish) _ _ _ q9 _ _ (@Tropic.spot_intro q4 _ 3 q5 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                             (@Q_large _))) q8
                                                                           have q22 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q5 _
                                                                             (@Tropic.spot_intro q4 _ 3 q5 11 rfl rfl) _ _ q15 (@Tropic.Op.subRow q4 _ q5)))
                                                                           have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h =>
                                                                             hnatCast N) (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) 4 (Tropic.Op.sub q4 (hnatCast N) q5) 11 rfl rfl
                                                                           have q24 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ q5) (@QN_cast _))
                                                                           have q27 := fun (q21 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 (hnatCast N)) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q15 q21) (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q23 q24) :);
                                                                             (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h => hnatCast N)
                                                                                (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 3))
                                                                                (@Tropic.spot_intro q4 _ 3 q5 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                                                                (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q5)
                                                                             (@And.left _ _ (@Q_large _))) :)
                                                                           have q30 := fun (q28 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                                             (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q28)
                                                                           have q31 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q5 11 rfl rfl) _ _ q15 (Classical.byContradiction q27) q30 (Tropic.Mag.twoMark q4
                                                                             (Scale.v polish))
                                                                           have q33 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => (hnatCast N)⁻¹) (Tropic.fork q4 2 (fun h => hnatCast N)
                                                                             (Tropic.fork q4 3 (fun h => q5) fun h => Tropic.Op.sub q4 (hnatCast N) q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2) (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 11 3))))))) 11 rfl rfl
                                                                           have q35 := fun (q1 : ¬Scale.Mod polish (hnatCast N)⁻¹) => have q14 := (fun (q11 : Tropic.Good q4 false false (hnatCast N)) => Tropic.Step.cmp_z q4 (Scale.v polish)
                                                                             ((hnatCast N)⁻¹) q6 q1 (Iff.mpr q12 q11) :); have q17 := (Tropic.Mag.ofInv _ _ _ _ q15 _ _ q16 (@Eq.refl (NSA.Obj.El (fixed ℝ)) ((hnatCast N)⁻¹)) q14 :);
                                                                             have q18 := (Tropic.Mag.ofUnit _ _ (Scale.v polish) _ (Tropic.Mag.negUnit _ _ _ q17) :); have q19 := (Tropic.Mag.plus _ _ _ _
                                                                             (Tropic.Mag.times _ _ _ _ q10 2) _ q18 :); have q32 := (Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q20 _ q31) :);
                                                                             have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q16 q1 q8 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                                           exact Classical.byContradiction q35)⟩
@[simp] theorem pool_val : pool.val = (N : ℝˢ)⁻¹ := rfl

end OAI.NumberTheory.RankCircuits.XTR.Player
