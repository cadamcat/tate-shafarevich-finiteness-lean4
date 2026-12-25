-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Melt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}

/-- Unit positive tests. -/
def Pale (Z : E.Ray) := ∀ w, (Z w).Within 0 1

omit [Deep G] in
theorem Pale.value {Z : E.Ray} (h : Pale Z) :
    Z.energy ≤ Z.tr ∧ Z.tr ≤ 1 := by
  constructor <;> (first
                   | (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair (Z.val w) (Z.val w) ≤ Obj.Flag.tr (Z.val w) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         exact Stat.le (@Ray.stat_energy G κ C E Z) (@Ray.stat_tr G κ C E Z) (id q0)))
                   | (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.Flag.tr (Z.val w) ≤ Obj.dim (E.V w) from (by
                         set_option backward.isDefEq.respectTransparency false in
                         exact Stat.le (@Ray.stat_tr G κ C E Z) (@stat_one G κ C E) (id q0)))) <;>
                              intro w <;> (first
                                           | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ x ∧ x ≤ 1 → x * x ≤ x from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q1 := @Obj.Stage.Eval.x G κ C (E.V w) (Z.val w) (Z.val w) (Obj.stageOf (Z.val w) (Z.val w))
                                                 have q2 := Obj.Stage.le (Obj.Stage.Eval.pair q1 q1) (Obj.Stage.Eval.tr q1)
                                                 have q3 := Obj.Stage.usingHyp _ q2 (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ _ _ _ _ _ q1 _ _)) (h w)
                                                 exact Obj.Stage.finish _ q3 q0))
                                           | (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 0 ≤ x ∧ x ≤ 1 → x ≤ 1 from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q1 := Z.val w
                                                 have q2 := @Obj.Stage.Eval.x G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1)
                                                 have q3 := @Obj.Stage.dim G κ C (E.V w) q1 q1 (Obj.stageOf q1 q1)
                                                 have q4 := Obj.Stage.usingHyp _ (Obj.Stage.le (Obj.Stage.Eval.tr q2) q3) (@Obj.Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ q1 q1 _ q1 _ q2 _ _)) (h w)
                                                 exact Obj.Stage.finish _ q4 q0)))
    <;> intros <;> (first
                    | (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _ _ _ qi2
                       let q2 := fixed ℝ
                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q4 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                       have q5 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))
                       have q6 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q5 rfl
                       have q7 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                       have q8 := @Cash.Proof.preB _ (Tropic.X.NF.setup q4) qi1 _ _ _ 1 1 q7
                       have q9 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                       have q10 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1)
                         (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 2)
                         (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
                       have q11 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ q6 q9 q10
                       have q12 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q4 qi1 (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4)))
                       have q13 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                       have q14 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1)
                         (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
                       have q15 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q13 q14
                       have q16 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 qi1 (Tropic.Step.one q4)) (Tropic.X.NF.atom q4 qi1) (Tropic.X.NF.one q4) q15
                       have q17 := Tropic.X.NF.mul _ qi1 _ (Tropic.Op.mul q4 qi1 (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4))) _ _ _ q12 (Tropic.X.NF.atom q4 qi1) q16 q11
                       let q18 := Tropic.Op.sub q4 (qi1 * qi1) qi1
                       have q19 := @Iff.mp (qi1 ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4))) (Tropic.Op.leSub q4 qi1 (Tropic.Step.one q4)) (And.right qi2)
                       have q20 := Tropic.Step.prod_sign q4 qi1 (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4)) (Tropic.Op.mul q4 qi1 (Tropic.Op.sub q4 qi1 (Tropic.Step.one q4))) q12 false true (And.left qi2) q19
                       have q21 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                         (⟨0, 1, 0⟩) rfl
                       have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                         (⟨1, 0, 0⟩) rfl
                       have q23 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q4))
                       have q24 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q21 q22 q23
                       have q25 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 true _ _ q17 q20) q24
                       have q26 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                         (⟨1, 0, 0⟩) rfl
                       have q27 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                         (⟨0, 1, 0⟩) rfl
                       have q28 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q26 q27 q23
                       have q29 := Tropic.X.NF.mul q4 qi1 qi1 (qi1 * qi1) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1) (@Cash.Proof.eps
                         (NSA.Obj.El q2) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                         (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                         (Tropic.X.NF.setup q4)))) rfl (Tropic.X.NF.atom q4 qi1) (Tropic.X.NF.atom q4 qi1) q9
                       have q30 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q4) qi1 (nat_lit 2)
                         (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q4))))
                       have q31 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q22 q30
                       have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (qi1 * qi1) qi1) q29 (Tropic.X.NF.atom q4 qi1) q31
                       have q33 := @Iff.mpr _ (Tropic.Good q4 true true q18) (Tropic.Op.leSub q4 (qi1 * qi1) qi1) (Tropic.X.D.doneNeg _ _ _ _ _ q25 q32 q28)
                       exact Classical.byContradiction (fun (q1 : ¬qi1 * qi1 ≤ qi1) => q1 q33))
                    | (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1 _ _ _ qi2
                       exact Classical.byContradiction (fun (q1 : ¬qi1 ≤ 1) => q1 (And.right qi2))))

namespace Deck
variable (d : Deck E)

/-- Response of clipped square to tester Z (signed depending on s),
i.e., Wind pairing with linear term removed. -/
def tap (u : Pairing) (s : Bit) (Z : E.Ray) :=
  (d.Wind u s).pair Z - punch G * (d.X u s).pair Z

theorem legal_tap : Legal d.tap := by unfold tap; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Scale.legal_sub J_2) (Plot.app (Plot.app (Ray.legal_pair J_2) (Plot.app
                                        (Plot.app (legal_Wind d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
                                        (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) ‹Plot x_2›)) (Plot.app (Plot.app (Scale.legal_mul J_2) (legal_auto (punch G) J_2)) (Plot.app (Plot.app (Ray.legal_pair J_2) (Plot.app (Plot.app
  (legal_X d J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) ‹Plot x_2›))

/-- Cancellation between sides. -/
theorem tap_flip (u s) {Z} (z : d.bay.Cal Z) :
    d.tap u s Z + d.tap u (rev s) Z =ₐ[peak G] 0 := by
  unfold tap
  have h := (d.X_beam u s).splits z
  have k := (d.Wind_beam u s).splits z
  simp only [Ray.Splits] at h k
  rw [Ray.pair_comm Z,Ray.pair_comm Z] at h k
  have m : punch G ≼ₐ[peak G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1
                                       let q2 := 2 * clip
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q7 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 509000000 rfl
                                       let q8 := Q 504000000
                                       have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q8 (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
                                       let q10 := Scale.v polish
                                       have q11 := Tropic.Step.cmp_link q5 q10 (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                       let q12 := Scale.R.val (Scale.res G q2)
                                       let q13 := q2 - q12
                                       let q14 := Tropic.Step.cost q5 q10
                                       let q15 := Scale.R.val (Scale.res G q10)
                                       let q16 := q10 - q15
                                       let q17 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q13) (Tropic.fork q5 1 (fun h => q6) fun h => q12)) (Tropic.fork q5 4
                                                                          (Tropic.fork q5 3 (fun h => q2) fun h => q8) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q8) fun h => Q 509000000))) (Tropic.fork q5 9 (Tropic.fork q5 7 (fun h =>
                                         Tropic.Step.cost q5 (Q 509000000)) (Tropic.fork q5 8 (fun h => Q 510000000) fun h => q14)) (Tropic.fork q5 11 (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q15) fun h => q15) (Tropic.fork q5 12
                                         (fun h => q10) fun h => q16))) }
                                       have q18 := Tropic.spot_intro q5 q17 5 (Tropic.Step.cost q5 q8) 11 rfl rfl
                                       have q19 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q8) (Q 509000000))
                                       have q20 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                       have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q18 q20)
                                       have q24 := fun (q22 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                         (Tropic.Step.of_zero q5 q8 true q22)
                                       let q25 := Tropic.Step.two q5
                                       have q26 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v G) q8) (Q 509000000))
                                       have q27 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q5 q8) q24 q26
                                       have q29 := Tropic.Op.scaleMul q5 2 q8 q2 1 2 rfl (Tropic.Op.castRow q5 2)
                                       have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q17 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) _ _ q29
                                       have q31 := Tropic.Lin.ofZero _ _ true q2 _ (Tropic.Lin.rzNeg _ _ _ q30)
                                       have q36 := fun (q34 : ¬Tropic.Promo q5 true q8 q2) => Tropic.Lin.finish q5 q17 true q8 true (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 3)))) (@Tropic.Lin.plus q5 q17 _ q8 _ (@Tropic.Lin.ofZero q5 q17 _ q8 _ q30) _ (@Tropic.Lin.ofNotPromo q5 q17 q8 _ q2 _ (Tropic.spot_intro q5 q17 3 q2 11 rfl rfl) q34)) 1
                                         (@Tropic.checked q5 q17 _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _)))
                                       have q37 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q36)
                                       have q39 := fun (q28 : ¬Tropic.Cmp q5 q25 q2 q8) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) q28 :); have q33 := (Tropic.Lin.times _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q32 2 :); (Tropic.Lin.finish q5 q17 true q2 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q17 3 q2 11 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                           (Tropic.Pack.spot (Nat.pow 11 4)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) 2))
                                                                                                           (Tropic.Lin.plus _ _ _ _ _ q31 _ q33) 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) q37 :)
                                       have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36)
                                       have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 3 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) (Classical.byContradiction q39)
                                         (Tropic.Step.cmp_link _ q25 _ _ q40 q24) q26
                                       have q42 := Tropic.Mag.plus _ _ _ _ q21 _ (Tropic.Mag.plus _ _ _ _ q27 _ q41)
                                       have q44 := Tropic.spot_intro q5 q17 6 (Q 509000000) 11 rfl rfl
                                       have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ (@Tropic.Mag.ofOne q5 q17 _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl))) _ (@Tropic.Mag.plus q5 q17 _ _
                                         (@Tropic.Mag.marked q5 q17 _ _ _ (@Tropic.spot_intro q5 q17 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q19)) _ (@Tropic.Mag.weak q5 q17 _ q25 _ _ q44 _ _
                                         (@Tropic.spot_intro q5 q17 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q9) q26))
                                       have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ q44 q9 q11 _ q45 (@Tropic.checked q5 q17 _ 11 rfl rfl)
                                       have q47 := Tropic.spot_intro q5 q17 8 (Q 510000000) 11 rfl rfl
                                       have q48 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                                       have q49 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q48)
                                       have q50 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.leftMark q5 _ _ q8
                                         (Tropic.Mag.leftMark _ _ _ _ q19))
                                       have q51 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) 11 rfl rfl
                                       have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ q47 q49 q11 _ q50 q51
                                       have q54 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q6 11 rfl rfl) _ _
                                         (@Tropic.spot_intro q5 _ 3 q2 11 rfl rfl) q3 q11 _ q42 (@Tropic.checked q5 q17 _ 11 rfl rfl) :); have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q46) q52 :);
                                         (Tropic.Mag.finish _ _ q53 :)
                                       have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q54)
                                       have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q13) (@Iff.refl _) q55
                                       have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (@Tropic.Lin.rzNeg q5 q17 _ (@Tropic.Lin.radd q5 q17 q13 _ (@Tropic.spot_intro q5 q17 0 q13 11 rfl rfl) q12 _
                                         (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) q2 _ (Tropic.spot_intro q5 q17 3 q2 11 rfl rfl) (@Tropic.Op.subRow q5 q2 q12)))
                                       have q64 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G))
                                       have q65 := Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rightMark _ _ _ _ q64)
                                       have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ q47 q49 q11 _ q65 q51
                                       have q68 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl)
                                       have q69 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q68)
                                       have q72 := fun (q70 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q70)
                                       have q77 := fun (q67 : Tropic.Cmp q5 q25 q14 q6) => have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q67 q72
                                         (Tropic.Mag.twoMark q5 q8) :); have q74 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q69 _ q73) (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
                                         have q75 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q74 :);
                                         have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ q44 q9 q11 _ q75 (@Tropic.checked q5 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
                                       have q78 := Tropic.Step.cmp_link _ q25 _ _ (Tropic.Step.cost_ub _ _ q77) q72
                                       have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) q78 (@Tropic.Mag.leftMark q5 _ _ _ q64)
                                       have q82 := fun (q63 : ¬Tropic.Cmp q5 (Scale.v G) q10 q6) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) q63 q11 _ q79 (@Tropic.checked q5 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q80) :)
                                       have q83 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q82)
                                       have q84 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q16) (@Iff.refl _) q83
                                       have q85 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q68)
                                       have q86 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl)
                                       have q89 := fun (q62 : Tropic.Cmp q5 q25 q10 q16) => have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q85 _ q86) _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q25 q14 _
                                         (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q77) q72 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q17 _ q25 q10 _
                                         (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) q16 _ (Tropic.spot_intro q5 q17 13 q16 11 rfl rfl) q62 q78 (@Tropic.Mag.twoMark q5 _))) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q5 q17 13 q16 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q84 (Tropic.Step.cmp_link _ _ _ _ q62 q78) _ q87 (@Tropic.checked q5 q17 _ 11 rfl rfl) :);
                                         (Tropic.Mag.finish _ _ q88 :)
                                       have q90 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 13 q16 11 rfl rfl) q89
                                       have q94 := fun (q60 : ¬Tropic.Cmp q5 q25 q10 q15) => have q61 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 11 q15 11 rfl rfl) q60 :); have q91 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q17 _ q10 _
                                         (@Tropic.Lin.radd q5 q17 q16 _ (@Tropic.spot_intro q5 q17 13 q16 11 rfl rfl) q15 _ (Tropic.spot_intro q5 q17 11 q15 11 rfl rfl) q10 _ (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl)
                                         (@Tropic.Op.subRow q5 q10 q15))) _ q91 :); (Tropic.Lin.finish q5 q17 false q10 true (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) q92 0
                                                                                       (@Tropic.checked q5 q17 _ 11 rfl rfl) q78 :)
                                       have q95 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) q78
                                       have q96 := Tropic.spot_intro q5 q17 10 (Tropic.Step.cost q5 q15) 11 rfl rfl
                                       have q97 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q8 q15)
                                       have q98 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q5 q17 11 q15 11 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q5 q15) q95 q97
                                       have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q17 _ q15 _ (@Tropic.spot_intro q5 q17 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q5 _ q8 q15 (@Tropic.Mag.rootMark q5 _))) _ q98
                                       have q100 := Tropic.Mag.plus _ _ _ _ q99 _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q25 q14 _ (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl) q10 _
                                         (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) (Tropic.Step.cost_ub _ _ q77) q72 q97) _ (@Tropic.Mag.weak q5 q17 _ q25 q10 _ (Tropic.spot_intro q5 q17 12 q10 11 rfl rfl) q15 _
                                         (Tropic.spot_intro q5 q17 11 q15 11 rfl rfl) (Classical.byContradiction q94) q78 q97))
                                       have q101 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q17 9 q14 11 rfl rfl) _ q100 (@Tropic.checked q5 q17 _ 11 rfl rfl)
                                       have q102 := Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q101
                                       have q103 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _ q44 q9 q11 _ q102 (@Tropic.checked q5 q17 _ 11 rfl rfl)
                                       have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q17 _ _ q68) _ (@Tropic.Mag.marked q5 q17 _ q8 _ q18 (@Tropic.Mag.leftMark q5 _ q8 q15 (@Tropic.Mag.rootMark q5 _)))
                                       have q121 := Tropic.checked q5 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 2)))))) 11 rfl rfl
                                       have q123 := fun (q1 : ¬Grow (peak G) (punch G) 1) => have q105 := (fun (q104 : Tropic.Cmp q5 q15 q12 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q104) :); have q110 := (fun
                                         (q59 : Tropic.Cmp q5 q25 q12 q8) => have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q5 q17 _ _ (@Tropic.Mag.weak q5 q17 _ q25 q8 _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) _ _ q18
                                         (Tropic.Step.cost_lb q5 q8) q24 q97) _ (@Tropic.Mag.weak q5 q17 _ q25 q12 _ (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) q8 _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) q59
                                         (@Tropic.Step.cmp_z q5 q15 q12 q6 q105) q97)) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) q105 q11 _ q107 (@Tropic.checked q5 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q108) :) :);
                                         have q111 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q17 4 q8 11 rfl rfl) q110 :); have q112 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 4))) q111 2 :); have q117 := (fun (q57 : ¬Tropic.Cmp q5 q25 q12 q13) => have q113 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q17 0 q13 11 rfl rfl) q57 :);
                                         have q114 := (Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.spot (Nat.pow 11 0)) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q58) _ q114 :);
                                         (Tropic.Lin.finish q5 q17 false q12 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 4)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 4))) 2) (Tropic.Pack.spot (Nat.pow 11 0)))) q115 0 (@Tropic.checked q5 q17 _ 11 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q105) :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _
                                         (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q105) :); have q119 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) q105 q11 :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q17 2 q12 11 rfl rfl) _ _ (Tropic.spot_intro q5 q17 0 q13 11 rfl rfl)
                                         (Classical.byContradiction q117) (Tropic.Step.cmp_z _ _ _ _ q105) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q17 0 q13 11 rfl rfl) _ _
                                         (Tropic.spot_intro q5 q17 1 q6 11 rfl rfl) q56 q118 _ (Tropic.Mag.plus _ _ _ _ q119 _ q120) q121 :); (Tropic.Mag.finish _ _ q122 :)
                                       exact Classical.byContradiction q123)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Ray.pair (Wind d u s) Z
   let q3 := Ray.pair (X d u s) Z
   let q4 := punch G * q3
   let q5 := q2 - q4
   let q6 := Ray.pair (Wind d u (rev s)) Z
   let q7 := Ray.pair (X d u (rev s)) Z
   let q8 := punch G * q7
   let q9 := q6 - q8
   let q10 := q5 + q9
   have q12 := @Scale.instIsStrictOrderedRingR G
   let q13 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q12 }
   let q14 := Tropic.Step.two q13
   let q15 := q3 + q7
   let q16 := q15 - 0
   let q18 := q10 - 0
   let q19 := Scale.res G (2 * clip)
   let q20 := Tropic.Op.mul q13 q19 q15
   let q24 := q2 + q6 - 0
   have q25 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.res G (Scale.v polish)) (Tropic.Step.one q13) q24) (@Iff.refl _) k
   have q27 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 6 q24 15 rfl rfl
   have q28 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 1 (Tropic.Step.one q13) 15 rfl rfl
   have q30 := Tropic.checked q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h => q15)
     (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))) 15 rfl rfl
   let q33 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q2 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q34 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q6 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   have q35 := Tropic.Op.subRow q13 (q2 + q6) (Tropic.Step.zero q13)
   have q36 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q33 q34
   have q37 := Tropic.X.NF.add q13 q2 q6 (q2 + q6) q33 q34 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 q34) rfl (Tropic.X.NF.atom q13 q2) (Tropic.X.NF.atom q13 q6) q36
   have q38 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 q34)
   have q39 := Tropic.X.NF.sub q13 (q2 + q6) (Tropic.Step.zero q13) q24 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 q34) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) (@Cash.Proof.node (Scale.R G)
     (Tropic.X.NF.setup q13) q33 q34) q35 q37 (@Eq.refl (Scale.R G) (Tropic.Step.zero q13)) q38
   have q41 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   have q42 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 q41
   have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
   have q44 := @Cash.Proof.epsL (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   have q45 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q19 _ _ _ 1 q44
   have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
   let q47 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q48 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q47
   let q49 := @Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q50 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q49
   have q51 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q48 q50
   have q52 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q43 q46 q51
   let q53 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q3 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q54 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q7 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   let q55 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q54 q53
   have q56 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q53 q54
   have q57 := Tropic.X.NF.add q13 q3 q7 q15 q53 q54 q55 (@Eq.refl (Scale.R G) q15) (Tropic.X.NF.atom q13 q3) (Tropic.X.NF.atom q13 q7) q56
   have q58 := Tropic.X.NF.mul _ q19 q15 q20 _ _ _ (@Eq.refl (Scale.R G) q20) (Tropic.X.NF.atom q13 q19) q57 q52
   have q59 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q61 := @Cash.Proof.azl (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13))
   have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q59 q60 q61
   have q64 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q34 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q47)
   let q65 := @Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q34 (@Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q47)
   let q66 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q49
   have q67 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q65 q66
   have q68 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q64 q67
   have q69 := @Cash.Proof.aj (Scale.R G) (Tropic.X.NF.setup q13) q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q65 q66)
   have q70 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q68 q69
   let q71 := @Cash.Proof.leaf (Scale.R G) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Scale.R G) (Tropic.X.NF.setup q13) q19 (nat_lit 1) (@Cash.Proof.eps (Scale.R G) (Tropic.X.NF.setup q13)))
   have q72 := Tropic.X.NF.mul q13 q19 q7 q8 q71 q54 q48 rfl (Tropic.X.NF.atom q13 q19) (Tropic.X.NF.atom q13 q7) q43
   have q73 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q34
   have q75 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q73 q74
   have q76 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q6 q8) (Tropic.X.NF.atom q13 q6) q72 q75
   have q77 := Tropic.X.NF.mul q13 q19 q3 q4 q71 q53 q50 rfl (Tropic.X.NF.atom q13 q19) (Tropic.X.NF.atom q13 q3) q46
   have q78 := @Cash.Proof.cLeaf (Scale.R G) (Tropic.X.NF.setup q13) q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q79 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q33
   have q80 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q78 q79
   have q81 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q2 q4) (Tropic.X.NF.atom q13 q2) q77 q80
   have q82 := @Cash.Proof.ajs (Scale.R G) (Tropic.X.NF.setup q13) q66 q65
   have q83 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q82 q69
   have q84 := Tropic.X.NF.add q13 q5 q9 q10 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 q66) q65 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q65 q66))
     (@Eq.refl (Scale.R G) q10) q81 q76 q83
   have q85 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q65 q66))
   have q86 := Tropic.X.NF.sub q13 q10 (Tropic.Step.zero q13) q18 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q65 q66)) (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13))
     (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q65 q66)) (Tropic.Op.subRow q13 q10 (Tropic.Step.zero q13)) q84 (@Eq.refl (Scale.R G) (Tropic.Step.zero q13)) q85
   have q90 := @Cash.Proof.azr (Scale.R G) (Tropic.X.NF.setup q13) q55
   have q91 := Tropic.X.NF.sub q13 q15 (Tropic.Step.zero q13) q16 q55 (@Cash.Proof.z (Scale.R G) (Tropic.X.NF.setup q13)) q55 (Tropic.Op.subRow q13 q15 (Tropic.Step.zero q13)) q57 (@Eq.refl (Scale.R G) (Tropic.Step.zero q13)) q90
   have q103 := Tropic.Mag.rootMark q13 (Scale.res G (Scale.v polish))
   have q108 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 3 q19 15 rfl rfl
   have q109 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 4 q15 15 rfl rfl
   have q110 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 5 q20 15 rfl rfl
   have q113 := Tropic.Mag.twoMark q13 (Scale.res G (Scale.v polish))
   have q117 := Tropic.spot_intro q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h =>
     q15) (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) 0 q16 15 rfl rfl
   have q118 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.res G (Scale.v polish)) (Tropic.Step.one q13) q16) (@Iff.refl _) h
   have q119 := Tropic.checked q13 ({ base := 15, env := Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => Tropic.Step.one q13) fun h => q18)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => q19) fun h => q15)
     (Tropic.fork q13 5 (fun h => q20) fun h => q24)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
   have q121 := fun (q1 : ¬AlmostEq (peak G) q10 0) => have q22 := (fun (q21 : ¬Tropic.Cmp q13 (Scale.res G (Scale.v polish)) (Tropic.Step.one q13) q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q32 := (fun (q23 : Tropic.Cmp q13 q14 q18 q24) => have q29 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ _ _ _ _ q28 q18 _
     (@Tropic.spot_intro q13 _ 2 q18 15 rfl rfl) (Classical.byContradiction q22) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q13 _)) _ (@Tropic.Mag.weak q13 _ _ q14 q18 _
     (@Tropic.spot_intro q13 _ 2 q18 15 rfl rfl) q24 _ q27 q23 q26 (@Tropic.Mag.twoMark q13 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q27 _ _ q28 q25 (Tropic.Step.cmp_link _ _ _ _ q23 q26) _ q29 q30 :);
     (Tropic.Mag.finish _ _ q31 :) :); have q40 := (Tropic.X.D.small q13 false q18 false q24 (@Cash.Proof.node (Scale.R G) (Tropic.X.NF.setup q13) q33 q34) q39 q32 :); have q89 := (fun (q17 : ¬Tropic.Cmp q13 q14 q18 q20) =>
     have q63 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q58 q17) q62 :); have q87 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q40 q63 q70) q86 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) (@Tropic.Step.cmp_z q13 _ _ _ (@Iff.mp _ _ (@Iff.refl _) k)) q87 :) :); have q95 := (fun (q11 : ¬Tropic.Cmp q13 q14 q15 q16) => have q92 := (Tropic.X.D.small q13 false q15 false q16 q55 q91 q11 :);
     have q93 := (Tropic.Step.prod_right q13 q19 q15 q20 rfl (Tropic.X.D.donePos _ _ _ _ q92 q57) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q26 q93 :) :); have q98 := (fun (q96 : Tropic.Good q13 false false q15) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q26 (Tropic.Step.prod_right q13 q19 q15 q20 rfl q96) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q95) q98 :); have q102 := (fun
     (q100 : Tropic.Good q13 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q26 (Tropic.Step.prod_left q13 q19 q15 q20 rfl q100) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q13 _ 3 q19 15 rfl rfl) _ _ q28 m q102 q103 :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ _ _ _ _ q28 q18 _ (@Tropic.spot_intro q13 _ 2 q18 15 rfl rfl) (Classical.byContradiction q22)
     (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q13 _)) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q28))) _ q105 :);
     have q107 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89) q26 :); have q111 := (Tropic.Mag.ofMul _ _ _ _ q108 _ _ q109 _ _ q110 (@Eq.refl (Scale.R G) q20) q107 :); have q112 := (Tropic.Mag.ofUnit _ _ (Scale.res G
     (Scale.v polish)) _ q111 :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ q109 _ _ (@Tropic.spot_intro q13 _ 0 q16 15 rfl rfl) (Classical.byContradiction q95) q98 q113 :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q13 _ 2 q18 15 rfl rfl) _ _ q110 (Classical.byContradiction q89) q26 q113 :); have q116 := (Tropic.Mag.plus _ _ _ _ q112 _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) :);
     have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ q117 _ _ q28 q118 q99 _ (Tropic.Mag.plus _ _ _ _ q106 _ q116) q119 :); (Tropic.Mag.finish _ _ q120 :)
   exact Classical.byContradiction q121)

theorem tap_one (u) :
    (d.X u plus).energy ≤
      d.tap u plus (E.const 1 (NSA.Scale.mod_one G)) + 4 * burn (d.X u plus) clip := by
  unfold tap burn; rw [d.wind]; unfold punch
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), @LE.le (Scale.R G) _ (Obj.Flag.pair ((X d u plus).val w) ((X d u plus).val w)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Obj.Flag.pair
     (Obj.Flag.rescore ((X d u plus).val w) (wallop G plus).run (wallop G plus).mono (wallop G plus).mod (wallop G plus).legal) (Obj.const (E.V w) 1 (NSA.Scale.mod_one G))) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (@Scale.res' G
     (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip) (punch._proof_1 G))
     (Obj.Flag.pair ((X d u plus).val w) (Obj.const (E.V w) 1 (NSA.Scale.mod_one G))))) (4 * Obj.Flag.pair (Obj.Flag.rescore ((X d u plus).val w) (peeling G clip).run (peeling G clip).mono (peeling G clip).mod (peeling G clip).legal)
     (Obj.Flag.rescore ((X d u plus).val w) (peeling G clip).run (peeling G clip).mono (peeling G clip).mod (peeling G clip).legal))) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
      let q4 := Tropic.Step.one q3
      let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
      let q7 := Q 510000000
      have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
      have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
      have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
        (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
      have q13 := Classical.byContradiction q12
      have q14 := @Ray.stat_pair G κ C E (Ray.bend (X d u plus) (wallop G plus)) (const E 1 q13)
      have q15 := @punch._proof_1 _ qi1
      have q16 := @Ray.stat_pair G κ C E (X d u plus) (const E 1 q13)
      have q17 := Stat.sub q14 (Stat.mul q16 (Scale.res' G (2 * clip) q15))
      have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q19 := @Ray.stat_energy G κ C E (Ray.bend (X d u plus) (peeling G clip))
      have q20 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair ((X d u plus).val w) ((X d u plus).val w) ≤ Obj.Flag.pair ((Ray.bend (X d u plus) (wallop G plus)).val w) ((const E 1 q13).val w) - Scale.res' G (2 * clip) q15 * Obj.Flag.pair
        ((X d u plus).val w) ((const E 1 q13).val w) + 4 * Obj.Flag.pair ((Ray.bend (X d u plus) (peeling G clip)).val w) ((Ray.bend (X d u plus) (peeling G clip)).val w)) q0
      exact Stat.le (@Ray.stat_energy G κ C E (X d u plus)) (Stat.add q17 (Stat.mul q19 4)) q20)); intro w; 
                    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (x * x) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                       (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ ((wallop G plus).run x * 1) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                       (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip)
                       (x * 1))) (4 * ((peeling G clip).run x * (peeling G clip).run x))) from (by
                        rename_i qi1
                        set_option backward.isDefEq.respectTransparency false in
                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                        let q4 := Tropic.Step.one q3
                        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                        let q7 := Q 510000000
                        have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                        have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                        have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                          (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                        let q13 := (X d u plus).val w
                        have q14 := @Obj.Stage.Eval.const _ κ C (E.V w) q13 q13 (Obj.stageOf q13 q13) _ (Classical.byContradiction q12)
                        have q15 := @Obj.Stage.Eval.x G κ C (E.V w) q13 q13 (Obj.stageOf q13 q13)
                        have q16 := Obj.Stage.Eval.rescore q15 _ (@Curve.mono G (wallop G plus)) (@Curve.mod G (wallop G plus)) (@Curve.legal G (wallop G plus))
                        have q17 := Obj.Stage.Val.mul_l (@Obj.Stage.Eval.pair G κ C _ q13 q13 _ q13 _ _ _ q15 q14) (Obj.Stage.scalar_rep _ (@punch._proof_1 _ qi1))
                        have q18 := Obj.Stage.Val.sub (Obj.Stage.Eval.pair q16 q14) q17
                        have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        have q20 := Obj.Stage.Eval.rescore q15 _ (@Curve.mono G (peeling G clip)) (@Curve.mod G (peeling G clip)) (@Curve.legal G (peeling G clip))
                        have q21 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q20 q20) (@Obj.Stage.scalar_default G 4)
                        have q22 := Obj.Stage.le (@Obj.Stage.Eval.pair G κ C _ _ _ _ _ _ _ _ (@Obj.Stage.Eval.x G κ C _ _ _ _) (@Obj.Stage.Eval.x G κ C _ _ _ _)) (Obj.Stage.Val.add q18 q21)
                        have q23 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (x * x) (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                          (NSA.Obj.El (fixed ℝ)) _ ((wallop G plus).run x * 1 - 2 * clip * (x * 1)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4)
                          ((peeling G clip).run x * (peeling G clip).run x)))) q0
                        exact Obj.Stage.finish _ q22 q23))
  intro x; intros; rw [wallop_eq,sign_plus]; dsimp [peeling]
  by_cases h : clip ≤ |x|
  · linarith [peel_square (by (set_option backward.isDefEq.respectTransparency false in
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               let q5 := Q 504000000
                               have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q2)
                               have q8 := fun (q1 : ¬0 ≤ clip) => q1 (Classical.byContradiction q7)
                               exact Classical.byContradiction q8)) h,show 0 ≤ square x from sq_nonneg _]
  · unfold square; rw [min_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                        let q4 := Tropic.Op.sub q3 |x| (Q 504000000)
                                        have q5 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 504000000) (Tropic.fork q3 2 (fun h => |x|) fun h => Tropic.Op.sub q3
                                          (Q 504000000) |x|) }) 0 q4 9 rfl rfl
                                        have q6 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 504000000) (Tropic.fork q3 2 (fun h => |x|) fun h => Tropic.Op.sub q3
                                          (Q 504000000) |x|) }) 1 (Q 504000000) 9 rfl rfl
                                        have q7 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 504000000) (Tropic.fork q3 2 (fun h => |x|) fun h => Tropic.Op.sub q3
                                          (Q 504000000) |x|) }) 2 (|x|) 9 rfl rfl
                                        have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (|x|) (Q 504000000))
                                        have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 9 rfl rfl) _ _ q7 _ _ q6 (@Tropic.Op.subRow q3 _ _))
                                        have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                                        have q13 := fun (q11 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Q 504000000) |x|)) => Iff.mp (Iff.refl (¬clip ≤ |x|)) h (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q11))
                                        have q14 := Tropic.spot_intro q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 504000000) (Tropic.fork q3 2 (fun h => |x|) fun h => Tropic.Op.sub q3
                                          (Q 504000000) |x|) }) 3 (Tropic.Op.sub q3 (Q 504000000) |x|) 9 rfl rfl
                                        have q15 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13)
                                        have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q10) (Tropic.Pack.spot (Nat.pow 9 3)) q15
                                        have q20 := fun (q1 : ¬|x| ≤ clip) => have q18 := (fun (q17 : Tropic.Good q3 true true q4) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q17) :);
                                          (Tropic.Lin.finish q3 ({ base := 9, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q4) fun h => Q 504000000) (Tropic.fork q3 2 (fun h => |x|) fun h => Tropic.Op.sub q3
                                             (Q 504000000) |x|) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 0)) (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 3))) q16 0
                                             (@Tropic.checked q3 _ _ 9 rfl rfl) q18 :)
                                        exact Classical.byContradiction q20)),sq_abs]
    linarith [sq_nonneg (peel clip x)]

theorem tap_le (u) {Z : E.Ray} (z : Pale Z) :
    d.tap u plus Z ≤
      G.res' (warm^2) (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           have q2 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                           let q5 := Q 501000000
                           have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                           have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                           have q8 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 0 (Tropic.Step.one q4) 13 rfl rfl
                           have q9 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 1 (Q 510000000) 13 rfl rfl
                           have q10 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.rootMark q4 _))
                           have q11 := Tropic.checked q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                           have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q9 q6 q7 _ q10 q11
                           have q15 := fun (q13 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                             (Tropic.Step.of_zero q4 q5 true q13)
                           have q16 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 3 q5 13 rfl rfl
                           have q17 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 2 (warm ^ 2 :) 13 rfl rfl
                           have q18 := Tropic.Mag.ofPow _ _ _ _ q16 _ _ q17 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q15
                           have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q5 (Scale.v G)) _ q18
                           have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q8)) _ q19
                           have q21 := Tropic.spot_intro q4 (({ base := 13, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => Q 510000000) (Tropic.fork q4 2 (fun h => warm ^ 2) (Tropic.fork q4 3 (fun h => q5)
                             fun h => Tropic.Step.cost q4 q5)) } : (Tropic.Basis q4)) :) 4 (Tropic.Step.cost q4 q5) 13 rfl rfl
                           have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q5 (Scale.v G))
                           have q23 := Tropic.Mag.marked _ _ _ _ _ q21 (Tropic.Mag.leftMark _ _ _ _ q22)
                           have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q23 2) _ (@Tropic.Mag.times q4 _ _ _ (@Tropic.Mag.weak q4 _ _ _ q5 _ q16 _ _ q21 (@Tropic.Step.cost_lb q4 q5) q15 (@Tropic.Mag.twoMark q4 _)) 2)
                           have q27 := fun (q1 : (¬Scale.Mod G (warm ^ 2) :)) => have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q20 _ q24)
                             (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q25) :)
                           exact Classical.byContradiction q27)) * Z.tr + 4 * burn (d.X u plus) warm := by
  unfold tap burn; rw [d.wind]; unfold punch
  (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), @LE.le (Scale.R G) _ (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (Obj.Flag.pair (Obj.Flag.rescore ((X d u plus).val w) (wallop G plus).run (wallop G plus).mono (wallop G plus).mod
     (wallop G plus).legal) (Z.val w)) (@HMul.hMul (Scale.R G) (Scale.R G) (Scale.R G) _ (@Scale.res' G (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ)) (nat_lit 2)
     (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip) (punch._proof_1 G)) (Obj.Flag.pair ((X d u plus).val w) (Z.val w)))) (Scale.res' G (warm ^ 2) tap_le._proof_1 * Obj.Flag.tr (Z.val w) + 4 * Obj.Flag.pair
     (Obj.Flag.rescore ((X d u plus).val w) (peeling G warm).run (peeling G warm).mono (peeling G warm).mod (peeling G warm).legal) (Obj.Flag.rescore ((X d u plus).val w) (peeling G warm).run (peeling G warm).mono (peeling G warm).mod
     (peeling G warm).legal)) from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @punch._proof_1 _ qi1
      have q3 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
      let q6 := Q 501000000
      have q7 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
      have q8 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) (Tropic.Step.one q5) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
      have q9 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 0 (Tropic.Step.one q5) 13 rfl rfl
      have q10 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 1 (Q 510000000) 13 rfl rfl
      have q11 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q5 _ q6 _ (@Tropic.Mag.rootMark q5 _))
      have q12 := Tropic.checked q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
      have q13 := Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q7 q8 _ q11 q12
      have q16 := fun (q14 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q14)
      have q17 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 3 q6 13 rfl rfl
      have q18 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 2 (warm ^ 2 :) 13 rfl rfl
      have q19 := Tropic.Mag.ofPow _ _ _ _ q17 _ _ q18 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q16
      have q20 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q6 (Scale.v G)) _ q19
      have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q9)) _ q20
      have q22 := Tropic.spot_intro q5 (({ base := 13, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => Q 510000000) (Tropic.fork q5 2 (fun h => warm ^ 2) (Tropic.fork q5 3 (fun h => q6) fun h =>
        Tropic.Step.cost q5 q6)) } : (Tropic.Basis q5)) :) 4 (Tropic.Step.cost q5 q6) 13 rfl rfl
      have q23 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q6 (Scale.v G))
      have q24 := Tropic.Mag.marked _ _ _ _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q23)
      have q25 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q24 2) _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.weak q5 _ _ _ q6 _ q17 _ _ q22 (@Tropic.Step.cost_lb q5 q6) q16 (@Tropic.Mag.twoMark q5 _)) 2)
      have q28 := fun (q2 : (¬Scale.Mod G (warm ^ 2) :)) => have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 _ 13 rfl rfl) q2 q8 _ (Tropic.Mag.plus _ _ _ _ q21 _ q25) (@Tropic.checked q5 _ _ 13 rfl rfl) :);
        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q26) :)
      have q29 := Classical.byContradiction q28
      have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q31 := @id (∀ (w : NSA.Obj.El E.Ω), Obj.Flag.pair ((Ray.bend (X d u plus) (wallop G plus)).val w) (Z.val w) - Scale.res' G (2 * clip) q1 * Obj.Flag.pair ((X d u plus).val w) (Z.val w) ≤ Scale.res' G (warm ^ 2) q29 * Obj.Flag.tr
        (Z.val w) + 4 * Obj.Flag.pair ((Ray.bend (X d u plus) (peeling G warm)).val w) ((Ray.bend (X d u plus) (peeling G warm)).val w) :) q0
      exact Stat.le (@Stat.sub G κ C E _ _ _ _ (@Ray.stat_pair G κ C E _ Z) (@Stat.mul G κ C E _ _ (@Ray.stat_pair G κ C E _ Z) _)) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@Ray.stat_tr G κ C E Z) _) (@Stat.mul G κ C E _ _
        (@Ray.stat_energy G κ C E _) _)) q31)); intro w; 
                    (suffices q0 : ∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (0 ≤ y ∧ y ≤ 1) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                       (NSA.Obj.El (fixed ℝ)) _ ((wallop G plus).run x * y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                       (fixed ℝ)) _ (@OfNat.ofNat (NSA.Obj.El (fixed ℝ)) (nat_lit 2) (@instOfNatAtLeastTwo (NSA.Obj.El (fixed ℝ)) (nat_lit 2) _ punch._proof_2)) clip) (x * y)))
                       (warm ^ 2 * y + 4 * ((peeling G warm).run x * (peeling G warm).run x)) from (by
                        rename_i qi1
                        set_option backward.isDefEq.respectTransparency false in
                        have q1 := @Obj.Stage.Eval.x G κ C (E.V w) ((X d u plus).val w) (Z.val w) (Obj.stageOf ((X d u plus).val w) (Z.val w))
                        have q2 := @Obj.Stage.Eval.y G κ C (E.V w) ((X d u plus).val w) (Z.val w) (Obj.stageOf ((X d u plus).val w) (Z.val w))
                        have q3 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q1 q2) (Obj.Stage.scalar_rep _ (@punch._proof_1 _ qi1))
                        have q4 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (wallop G plus)) (@Curve.mod G (wallop G plus)) (@Curve.legal G (wallop G plus))
                        have q6 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 510000000 rfl
                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                        let q9 := Q 501000000
                        have q10 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Q 510000000) (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q6)
                        have q11 := Tropic.Step.cmp_link q8 (Scale.v G) (Q 510000000) (Tropic.Step.one q8) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10)
                        have q12 := Tropic.spot_intro q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) 0 (Tropic.Step.one q8) 13 rfl rfl
                        have q13 := Tropic.spot_intro q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) 1 (Q 510000000) 13 rfl rfl
                        have q14 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q12 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q8 _ q9 _ (@Tropic.Mag.rootMark q8 _))
                        have q15 := Tropic.checked q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) 13 rfl rfl
                        have q16 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q10 q11 _ q14 q15
                        have q19 := fun (q17 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q17)
                        have q20 := Tropic.spot_intro q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) 3 q9 13 rfl rfl
                        have q21 := Tropic.spot_intro q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) 2 (warm ^ 2 :) 13 rfl rfl
                        have q22 := Tropic.Mag.ofPow _ _ _ _ q20 _ _ q21 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (warm ^ 2 :)) q19
                        have q23 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 q9 (Scale.v G)) _ q22
                        have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q12)) _ q23
                        have q25 := Tropic.spot_intro q8 (({ base := 13, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => Q 510000000) (Tropic.fork q8 2 (fun h => warm ^ 2) (Tropic.fork q8 3 (fun h => q9)
                          fun h => Tropic.Step.cost q8 q9)) } : (Tropic.Basis q8)) :) 4 (Tropic.Step.cost q8 q9) 13 rfl rfl
                        have q26 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 q9 (Scale.v G))
                        have q27 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q26)
                        have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q27 2) _ (@Tropic.Mag.times q8 _ _ _ (@Tropic.Mag.weak q8 _ _ _ q9 _ q20 _ _ q25 (@Tropic.Step.cost_lb q8 q9) q19 (@Tropic.Mag.twoMark q8 _)) 2)
                        have q31 := fun (q5 : (¬Scale.Mod G (warm ^ 2) :)) => have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q8 _ 2 _ 13 rfl rfl) q5 q11 _ (Tropic.Mag.plus _ _ _ _ q24 _ q28)
                          (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q16 q29) :)
                        have q32 := Obj.Stage.scalar_rep _ (Classical.byContradiction q31)
                        have q33 := Obj.Stage.Val.mul_l (@Obj.Stage.Eval.tr G κ C _ _ _ _ _ _ q2) q32
                        have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                        have q35 := Obj.Stage.Eval.rescore q1 _ (@Curve.mono G (peeling G warm)) (@Curve.mod G (peeling G warm)) (@Curve.legal G (peeling G warm))
                        have q36 := Obj.Stage.Val.mul_l (Obj.Stage.Eval.pair q35 q35) (@Obj.Stage.scalar_default G 4)
                        have q37 := Obj.Stage.le (Obj.Stage.Val.sub (Obj.Stage.Eval.pair q4 q2) q3) (Obj.Stage.Val.add q33 q36)
                        have q38 := Obj.Stage.usingHyp _ q37 (@Obj.Stage.Two.hyp G κ C _ _ _ _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ _ _ _ _ _ q2 _ _)) (z w)
                        have q39 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → (0 ≤ y ∧ y ≤ 1) → @LE.le (NSA.Obj.El (fixed ℝ)) _ ((wallop G plus).run x * y - 2 * clip * (x * y))
                          (@HAdd.hAdd (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (warm ^ 2 * y) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 4)
                          ((peeling G warm).run x * (peeling G warm).run x))) :) q0
                        exact Obj.Stage.finish _ q38 q39))
  intro x y; intros; rw [wallop_eq,sign_plus]; dsimp [peeling]
  by_cases h : warm ≤ |x|
  · have : square x ≤ x^2 := by unfold square; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := fixed ℝ
                                                let q3 := min |x| clip
                                                let q4 := q3 ^ 2
                                                let q5 := x ^ 2
                                                have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q7 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                have q8 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                have q9 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) q3 _ _ _ 1 1 q8
                                                have q10 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q9 rfl
                                                let q11 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                have q12 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q11
                                                have q13 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) (|x|) _ _ _ 1 q12
                                                have q14 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                let q15 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (|x|) (nat_lit 1) q11
                                                let q16 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                let q17 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q16
                                                have q18 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q15) q17
                                                have q19 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q14 q10 q18
                                                let q20 := Tropic.Op.sub q7 |x| q3
                                                let q21 := Tropic.Op.mul q7 q3 q20
                                                have q22 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q23 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                have q24 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23)
                                                have q25 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q22 q24
                                                have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) q3) (Tropic.X.NF.atom q7 (|x|)) (Tropic.X.NF.atom q7 q3) q25
                                                have q27 := Tropic.X.NF.mul _ q3 _ q21 _ _ _ (@Eq.refl (NSA.Obj.El q2) q21) (Tropic.X.NF.atom q7 q3) q26 q19
                                                let q29 := Tropic.Step.zero q7
                                                let q30 := Q 504000000
                                                have q35 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q30 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                have q41 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q40)
                                                have q42 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q22 q41
                                                have q43 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q30 q3) (Tropic.X.NF.atom q7 q30) (Tropic.X.NF.atom q7 q3) q42
                                                have q44 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q45 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                have q46 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q44 q22 q45
                                                have q48 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q40)
                                                have q49 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q22 q48
                                                have q51 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q54 := fun (q28 : ¬Tropic.Good q7 true false q21) => have q33 := (fun (q31 : Tropic.Good q7 true false q3) => have q32 := (Tropic.Step.prod_sign _ _ q20 q21 rfl _ false q31
                                                  (Tropic.Op.minX q7 (|x|) q30) :); (q28 q32 :) :); have q34 := (Tropic.X.D.good q7 true q30 true q3 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q11)
                                                  (Tropic.X.NF.atom q7 q3) (Tropic.Step.sign_cover _ _ q33) :); have q38 := (fun (q36 : Tropic.Good q7 false false q20) => have q37 := (Tropic.Step.prod_sign _ q3 _ q21 rfl true _
                                                  (Tropic.Step.sign_cover _ _ q33) (Tropic.Step.of_zero _ _ true q36) :); (q28 q37 :) :); have q39 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp _ _ _ q38) :);
                                                  have q47 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q30 _ _ _ q43 q39) q46 :); have q50 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q34 q35) q47 q49 :);
                                                  have q52 := (Tropic.X.D.doneNeg _ _ _ _ _ q50 (Tropic.X.NF.atom q7 q30) q51 :);
                                                  (@Iff.mp (0 < q30) (¬Tropic.Good q7 true true q30) (Tropic.Op.ltNot q7 q29 q30) (@And.left _ _ (@Q_large _)) q52 :)
                                                let q55 := Tropic.Op.sub q7 q4 q5
                                                have q56 := Tropic.X.D.good _ _ q55 _ _ _ q27 (Classical.byContradiction q54)
                                                have q57 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q16
                                                have q58 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q57 rfl
                                                have q59 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q15
                                                have q60 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q59 (@Eq.refl Bool true)
                                                have q61 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q16) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q15)
                                                have q62 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q58 q60 q61
                                                have q63 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) (|x|) _ _ _ 1 1 q8
                                                have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                                                have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q11
                                                have q66 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) (|x|) _ _ _ 1 q65
                                                have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q66 rfl
                                                let q68 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (|x|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q68
                                                let q70 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q15
                                                have q71 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q70
                                                have q72 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q64 q67 q71
                                                have q73 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                                                have q74 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                let q75 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q16
                                                have q76 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q70 q75
                                                have q77 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q73 q74 q76
                                                have q78 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q75
                                                have q79 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q15 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                let q80 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q15
                                                have q81 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q75) q80
                                                have q82 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q78 q79 q81
                                                have q83 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q72 q77 q82
                                                have q84 := Tropic.X.D.good _ true q55 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q26 q26 q83) (@Tropic.Step.square q7 q20 _ rfl)
                                                have q85 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q23
                                                have q86 := @Cash.Proof.preR _ (Tropic.X.NF.setup q7) x _ _ _ 1 q85
                                                have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                                let q88 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) q23
                                                have q89 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q88)
                                                have q90 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q64 q87 q89
                                                have q91 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q23
                                                have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q7) x _ _ _ 1 q91
                                                have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q92 rfl
                                                have q94 := @Cash.Proof.preB _ (Tropic.X.NF.setup q7) x _ _ _ 1 1 q8
                                                have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q94 rfl
                                                let q96 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q88
                                                let q97 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7))
                                                let q98 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q97
                                                have q99 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q96 q98
                                                have q100 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q93 q95 q99
                                                have q101 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q98
                                                have q102 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q103 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q98)
                                                have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q101 q102 q103
                                                have q105 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q90 q100 q104
                                                let q106 := Tropic.Op.sub q7 |x| x
                                                let q107 := Tropic.Op.neg q7 x
                                                have q108 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q7 q106 (Tropic.Op.sub q7 |x| q107))
                                                have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q110 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q109 q24
                                                have q111 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) x) (Tropic.X.NF.atom q7 (|x|)) (Tropic.X.NF.atom q7 x) q110
                                                have q112 := Tropic.X.NF.sub _ q29 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 x) rfl (Tropic.X.NF.atom q7 x) q109
                                                have q113 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q114 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q113 q24
                                                have q115 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (|x|) q107) (Tropic.X.NF.atom q7 (|x|)) q112 q114
                                                have q116 := Tropic.X.NF.mul _ _ _ _ _ _ _ q108 q111 q115 q105
                                                have q118 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q15 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q119 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q16 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q120 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q17
                                                have q121 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q75 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q16) q17 (@Cash.Proof.node (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7) q69 q17) q119 q120
                                                have q122 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q17)
                                                have q123 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q121 q118 q122
                                                have q124 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q56 q62) q84 q123
                                                let q125 := Tropic.Op.mul q7 x q106
                                                have q126 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
                                                have q127 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q94 rfl
                                                have q128 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q88) q98
                                                have q129 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q126 q127 q128
                                                have q130 := Tropic.X.NF.mul _ x _ q125 _ _ _ (@Eq.refl (NSA.Obj.El q2) q125) (Tropic.X.NF.atom q7 x) q111 q129
                                                have q132 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q97
                                                have q133 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q132 rfl
                                                have q134 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q88
                                                have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q134 rfl
                                                have q136 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q97) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q88)
                                                have q137 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q133 q135 q136
                                                have q139 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q7 q106 q106)
                                                have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                                                have q141 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q96
                                                have q142 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
                                                  (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23) q69 q96 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q96) q64 q140 q141
                                                have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                let q144 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q97
                                                have q145 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q96 q144
                                                have q146 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q23) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf
                                                  (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q7) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q7)))) q96 q144
                                                  (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q144 q96) q93 q143 q145
                                                have q147 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q144
                                                have q148 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q88 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q149 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q69 q144) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7)
                                                  (⟨0, 2, 0⟩) q88)
                                                have q150 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q147 q148 q149
                                                have q151 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ q142 q146 q150
                                                have q152 := Tropic.X.NF.mul _ _ _ _ _ _ _ q139 q111 q111 q151
                                                have q154 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q155 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q154 q155 q45
                                                have q157 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q88 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q156 q157 q45
                                                have q160 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q97 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q161 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q68) q144
                                                have q162 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q160 q161
                                                have q163 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7)
                                                  (⟨0, 1, 0⟩) q68) q144)
                                                have q164 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q162 q157 q163
                                                have q165 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q17 q144
                                                let q166 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q144 q17
                                                have q167 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q166
                                                have q168 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q154 q165 q167
                                                have q170 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q155 q170 q45
                                                have q172 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                have q173 := Tropic.X.NF.mul _ x x q5 _ _ _ (Tropic.Op.powTwo q7 x) (Tropic.X.NF.atom q7 x) (Tropic.X.NF.atom q7 x) q172
                                                have q174 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q175 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q75
                                                have q176 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q98 q75 q144 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q7)) q75 q174 q175
                                                have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                have q178 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q7 q3) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q3) q177
                                                have q179 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q4 q5) q178 q173 q176
                                                have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q154 q174 q45
                                                have q185 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q75 q144
                                                let q186 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q144 q75
                                                have q187 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q186
                                                have q188 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q154 q185 q187
                                                have q189 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q186 q80
                                                have q190 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q188 q189
                                                have q192 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q166
                                                have q193 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q144 q17
                                                have q194 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q7) q144 q75 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q7) (⟨0, 2, 0⟩) q16) q17 q166 q119 q193
                                                have q195 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q194 q118 q192
                                                have q198 := fun (q1 : ¬q4 ≤ q5) => have q181 := (fun (q117 : Tropic.Good q7 false false q106) => have q131 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_right _ x _ q125 rfl q117) :);
                                                  have q138 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q55 _ _ _ q130 q131) q137 :); have q153 := (Tropic.Step.of_zero _ _ true
                                                  (@Tropic.Step.prod_left q7 q106 q106 _ q139 q117) :); have q159 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q55 _ _ _ q152 q153) q158 :);
                                                  have q169 := (Tropic.X.D.plus _ _ _ _ _ _ q124 (Tropic.X.D.plus _ _ _ _ _ _ q138 q159 q164) q168 :); have q180 := (@Iff.mpr _ (Tropic.Good q7 true true q55) (Tropic.Op.leSub q7 q4 q5)
                                                  (Tropic.X.D.doneNeg _ _ _ _ _ q169 q179 q171) :); (q1 q180 :) :); have q182 := (Tropic.Step.prod_right _ _ _ _ q108 (Tropic.Op.maxComp q7 x q107 q181) :);
                                                  have q183 := (Tropic.X.D.good _ _ q55 _ _ _ q116 (Tropic.Step.of_zero _ _ true q182) :); have q191 := (Tropic.X.D.plus _ _ _ _ _ _ q84 (Tropic.X.D.negate _ _ _ _ _ q183 q184) q190 :);
                                                  have q196 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q56 q62) q191 q195 :); have q197 := (@Iff.mpr _ (Tropic.Good q7 true true q55) (Tropic.Op.leSub q7 q4 q5)
                                                  (Tropic.X.D.doneNeg _ _ _ _ _ q196 q179 q171) :); (q1 q197 :)
                                                exact Classical.byContradiction q198)
    nlinarith [peel_square (by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := Q 501000000
                                have q7 := fun (q2 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                                  (Tropic.Step.sign_cover _ _ q2)
                                have q8 := fun (q1 : ¬0 ≤ warm) => q1 (Classical.byContradiction q7)
                                exact Classical.byContradiction q8)) h]
  · have : square x ≤ warm^2 := by unfold square; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := fixed ℝ
                                                   let q3 := min |x| clip
                                                   let q4 := q3 ^ 2
                                                   let q5 := warm ^ 2
                                                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q8 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                   let q9 := Q 501000000
                                                   let q10 := Tropic.Step.zero q8
                                                   have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.of_zero q8 q9 true q6)
                                                   let q14 := Tropic.Op.sub q8 q9 |x|
                                                   have q16 := fun (q13 : Tropic.Good q8 false false q14) => have q15 := (@Iff.mpr _ (Tropic.Good q8 true true q14) (Tropic.Op.leSub q8 q9 (|x|)) (Tropic.Step.of_zero _ _ true q13) :);
                                                     (Iff.mp (Iff.refl (¬warm ≤ |x|)) h q15 :)
                                                   have q19 := fun (q17 : ¬Tropic.Good q8 true false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Q_large _))
                                                     (Tropic.Step.sign_cover _ _ q17)
                                                   have q22 := fun (q20 : ¬Tropic.Good q8 true false q14) => Iff.mp (Iff.refl (¬warm ≤ |x|)) h (@Iff.mpr _ _ (Tropic.Op.leSub q8 q9 (|x|)) (@Tropic.Step.sign_cover q8 q14 q20))
                                                   let q23 := Tropic.Op.mul q8 q9 q14
                                                   have q24 := Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Classical.byContradiction q19) (Classical.byContradiction q22)
                                                   have q25 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q26 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q3 _ _ _ 1 1 q25
                                                   have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                   have q28 := Tropic.X.NF.mul _ q3 q3 q4 _ _ _ (Tropic.Op.powTwo q8 q3) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q3) q27
                                                   have q29 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) q9 _ _ _ 1 1 q25
                                                   have q30 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                   have q31 := Tropic.X.NF.mul _ q9 q9 q5 _ _ _ (Tropic.Op.powTwo q8 q9) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 q9) q30
                                                   let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q9 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q34 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   let q35 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q34
                                                   have q36 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35
                                                   have q37 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q33 q36
                                                   have q38 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q4 q5) q28 q31 q37
                                                   have q43 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                   let q44 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q45 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q44
                                                   have q46 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) (|x|) _ _ _ 1 q45
                                                   have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                                   let q48 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (|x|) (nat_lit 1) q44
                                                   let q49 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q48
                                                   let q50 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q34
                                                   have q51 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q49 q50
                                                   have q52 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q47 q43 q51
                                                   let q53 := Tropic.Op.sub q8 |x| q3
                                                   let q54 := Tropic.Op.mul q8 q3 q53
                                                   have q55 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q56 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (|x|) (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q57 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56)
                                                   have q58 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q55 q57
                                                   have q59 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|x|) q3) (Tropic.X.NF.atom q8 (|x|)) (Tropic.X.NF.atom q8 q3) q58
                                                   have q60 := Tropic.X.NF.mul _ q3 _ q54 _ _ _ (@Eq.refl (NSA.Obj.El q2) q54) (Tropic.X.NF.atom q8 q3) q59 q52
                                                   let q63 := Tropic.Step.two q8
                                                   let q64 := Q 504000000
                                                   have q66 := @Nat.le_of_ble_eq_true (Nat.succ 501000000) 504000000 rfl
                                                   have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q64 (Tropic.Step.one q8)) (@Iff.refl _) (Q_gap q66)
                                                   let q72 := Tropic.Op.mul q8 q3 q14
                                                   have q75 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34
                                                   have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q75 rfl
                                                   have q77 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32
                                                   have q78 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q77 rfl
                                                   let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q34
                                                   have q80 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q79 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q32)
                                                   have q81 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q76 q78 q80
                                                   let q82 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q9 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q83 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q82
                                                   have q84 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) q3 _ _ _ 1 q83
                                                   have q85 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q84 rfl
                                                   let q86 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q3 (nat_lit 1) q82
                                                   let q87 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q86
                                                   have q88 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 q87
                                                   have q89 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q27 q85 q88
                                                   have q90 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q82
                                                   have q91 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) q3 _ _ _ 1 q90
                                                   have q92 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q91 rfl
                                                   have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                                   let q94 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q32
                                                   have q95 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 q94
                                                   have q96 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q92 q93 q95
                                                   have q97 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q86 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q98 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 q94
                                                   have q99 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q86) (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q35 q94)
                                                   have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q97 q98 q99
                                                   have q101 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q89 q96 q100
                                                   let q102 := Tropic.Op.sub q8 q3 q9
                                                   have q103 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q8 q102 q102)
                                                   have q104 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q105 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q44
                                                   have q106 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q105
                                                   have q107 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q104 q106
                                                   have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q3 q9) (Tropic.X.NF.atom q8 q3) (Tropic.X.NF.atom q8 q9) q107
                                                   have q109 := Tropic.X.NF.mul _ _ _ _ _ _ _ q103 q108 q108 q101
                                                   have q110 := Tropic.X.D.good _ true q72 false _ _ q109 (@Tropic.Step.square q8 q102 _ q103)
                                                   have q111 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q86
                                                   have q112 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) q111 (@Eq.refl Bool true)
                                                   have q113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q77 rfl
                                                   let q114 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q32
                                                   have q115 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q79 q114
                                                   have q116 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q76 q113 q115
                                                   have q117 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q79 q114)
                                                   have q118 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q112 q116 q117
                                                   have q119 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   let q120 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q34
                                                   have q121 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q120 q114
                                                   have q122 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q119 q121
                                                   let q123 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q120 q114
                                                   have q124 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 q123
                                                   have q125 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q122 q124
                                                   have q126 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 q123) q49
                                                   have q127 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q125 q126
                                                   have q130 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 q49
                                                   have q131 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87
                                                   have q132 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   have q133 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q32 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q134 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q135 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q132 q133 q134
                                                   have q136 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q135 q131
                                                   have q137 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q136 q130
                                                   have q139 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q140 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q82)
                                                   have q141 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q139 q140
                                                   have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q9 (|x|)) (Tropic.X.NF.atom q8 q9) (Tropic.X.NF.atom q8 (|x|)) q141
                                                   have q143 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
                                                   have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                   let q145 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q48
                                                   have q146 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q145 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q86)
                                                   have q147 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q143 q144 q146
                                                   have q148 := Tropic.X.NF.mul _ q3 _ q72 _ _ _ (@Eq.refl (NSA.Obj.El q2) q72) (Tropic.X.NF.atom q8 q3) q142 q147
                                                   have q149 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q150 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q151 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q87 q49 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q86) q145 (@Cash.Proof.z (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q149 q150 q134
                                                   have q155 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q156 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q64 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   have q157 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q156)
                                                   have q158 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q55 q157
                                                   have q159 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q64 q3) (Tropic.X.NF.atom q8 q64) (Tropic.X.NF.atom q8 q3) q158
                                                   have q160 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q161 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q160 q55 q134
                                                   have q163 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q156)
                                                   have q164 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q55 q163
                                                   have q166 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q174 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q75 rfl
                                                   have q175 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q48
                                                   have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q175 (@Eq.refl Bool true)
                                                   let q177 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨2, 0, 0⟩) q48
                                                   have q178 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q34) q177
                                                   have q179 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q174 q176 q178
                                                   have q180 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q181 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q32
                                                   have q182 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q50 q181
                                                   have q183 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q180 q182
                                                   have q184 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q50 q181) q177
                                                   have q185 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q183 q184
                                                   have q187 := @Cash.Proof.preB _ (Tropic.X.NF.setup q8) (|x|) _ _ _ 1 1 q25
                                                   have q188 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q187 rfl
                                                   have q189 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q44
                                                   have q190 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) (|x|) _ _ _ 1 q189
                                                   have q191 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q190 rfl
                                                   let q192 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (|x|) (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q8))
                                                   let q193 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q192
                                                   have q194 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q193 q145
                                                   have q195 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q44) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56) q193 q145 (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q193 q145) q188 q191 q194
                                                   have q196 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 rfl
                                                   have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                   have q198 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q145 q35
                                                   have q199 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q56) (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q44) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q44) q145 q35 (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q35 q145) q196 q197 q198
                                                   have q200 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q193 q35
                                                   have q201 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q48 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   let q202 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 2, 0⟩) q48
                                                   have q203 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q193 q35) q202
                                                   have q204 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q200 q201 q203
                                                   have q205 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q195 q199 q204
                                                   have q206 := Tropic.X.D.good _ true q23 false _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q59 q59 q205) (@Tropic.Step.square q8 q53 _ rfl)
                                                   have q207 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q56
                                                   have q208 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) x _ _ _ 1 q207
                                                   have q209 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q208 rfl
                                                   have q210 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) x _ _ _ 1 q83
                                                   have q211 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q210 rfl
                                                   let q212 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) x (nat_lit 1) q56
                                                   let q213 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q212
                                                   let q214 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) x (nat_lit 1) q82
                                                   let q215 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q214
                                                   have q216 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q213 q215
                                                   have q217 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q209 q211 q216
                                                   have q218 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q187 rfl
                                                   have q219 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) (|x|) _ _ _ 1 q83
                                                   have q220 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
                                                   let q221 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q192
                                                   let q222 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (|x|) (nat_lit 1) q82
                                                   let q223 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q222
                                                   have q224 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221 q223
                                                   have q225 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q218 q220 q224
                                                   have q226 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221 q215
                                                   have q227 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q223 q213
                                                   have q228 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221 q215) (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q223 q213)
                                                   have q229 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q226 q227 q228
                                                   have q230 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q225 q217 q229
                                                   have q231 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q8 (Tropic.Op.sub q8 |x| x) q14)
                                                   have q232 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q233 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q232 q57
                                                   have q234 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|x|) x) (Tropic.X.NF.atom q8 (|x|)) (Tropic.X.NF.atom q8 x) q233
                                                   have q235 := Tropic.X.NF.mul _ _ _ _ _ _ _ q231 q234 q142 q230
                                                   let q236 := Tropic.Op.neg q8 x
                                                   have q237 := Tropic.Step.prod_sign _ _ _ _ q231 false _ (Tropic.Op.maxX q8 x q236) (Classical.byContradiction q22)
                                                   have q238 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q192
                                                   have q239 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q238 rfl
                                                   have q240 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q214
                                                   have q241 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q240 (@Eq.refl Bool true)
                                                   let q242 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q192
                                                   let q243 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q214
                                                   have q244 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q242 q243
                                                   have q245 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q239 q241 q244
                                                   have q246 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q222
                                                   have q247 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q246 (@Eq.refl Bool true)
                                                   have q248 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q212
                                                   have q249 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q248 rfl
                                                   let q250 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q222
                                                   have q251 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q250 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q212)
                                                   have q252 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q247 q249 q251
                                                   have q253 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q242 q243) (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q250 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q212))
                                                   have q254 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q245 q252 q253
                                                   have q255 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 false _ _ q235 q237) q254
                                                   have q256 := @Eq.refl (NSA.Obj.El q2) (Tropic.Op.mul q8 (Tropic.Op.sub q8 |x| q236) q14)
                                                   have q257 := Tropic.X.NF.sub _ q10 _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) _ _ (Tropic.Op.negRow q8 x) rfl (Tropic.X.NF.atom q8 x) q232
                                                   have q258 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q8) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q259 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q258 q57
                                                   have q260 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 (|x|) q236) (Tropic.X.NF.atom q8 (|x|)) q257 q259
                                                   have q261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q208 rfl
                                                   have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q210 rfl
                                                   let q263 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q212
                                                   let q264 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q214
                                                   have q265 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q263 q264
                                                   have q266 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q261 q262 q265
                                                   have q267 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221 q264
                                                   have q268 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q223 q263
                                                   have q269 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221 q264) (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q223 q263)
                                                   have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q267 q268 q269
                                                   have q271 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q225 q266 q270
                                                   have q272 := Tropic.X.NF.mul _ _ _ _ _ _ _ q256 q260 q142 q271
                                                   have q273 := Tropic.Step.prod_sign _ _ _ _ q256 false _ (Tropic.Op.maxY q8 x q236) (Classical.byContradiction q22)
                                                   have q274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q240 rfl
                                                   let q275 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q214
                                                   have q276 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q242 q275
                                                   have q277 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q239 q274 q276
                                                   have q278 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q248 rfl
                                                   have q279 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q250 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q212)
                                                   have q280 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q247 q278 q279
                                                   have q281 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q242 q275) (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q250 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q212))
                                                   have q282 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q277 q280 q281
                                                   have q283 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 false _ _ q272 q273) q282
                                                   have q284 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q192 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
                                                   have q285 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q214 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                   have q286 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q221
                                                   have q287 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q242 q243 q242 q275 q221 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q221 q284 q285 q286
                                                   have q288 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q222 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
                                                   have q289 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q212 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                   have q290 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q223
                                                   have q291 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q250 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨1, 0, 1⟩) q212) q250 (@Cash.Proof.leaf (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) (⟨0, 1, 1⟩) q212) q223 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q223 q288 q289 q290
                                                   have q292 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q287 q291 q224
                                                   have q293 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q294 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35
                                                   have q295 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q193 q35 q221 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q35 q293 q294
                                                   have q296 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q202 q223
                                                   have q297 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q35 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q223 q202)
                                                   have q298 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q295 q296 q297
                                                   have q299 := Tropic.X.D.plus _ _ _ _ _ _ q206 (Tropic.X.D.plus _ _ _ _ _ _ q255 q283 q292) q298
                                                   have q300 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q301 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q181
                                                   have q302 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q50 q181 q35 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q181 q300 q301
                                                   have q303 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q48 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                   have q304 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q223 q202 q177 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q223 q303 q290
                                                   have q305 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q181 q223
                                                   have q306 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q50 q181) q177 q35 (@Cash.Proof.node (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8) q223 q202) q181 q223 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q181 q223) q302 q304 q305
                                                   have q307 := @Cash.Proof.preR _ (Tropic.X.NF.setup q8) (|x|) _ _ _ 1 q90
                                                   have q308 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q307 rfl
                                                   have q309 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q222) q94
                                                   have q310 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q308 q30 q309
                                                   have q311 := Tropic.X.NF.mul _ q9 _ q23 _ _ _ (@Eq.refl (NSA.Obj.El q2) q23) (Tropic.X.NF.atom q8 q9) q142 q310
                                                   have q312 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q222 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q313 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q8) q181 q223 q94 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q222) (@Cash.Proof.z (NSA.Obj.El q2)
                                                     (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q8)) q33 q312 q134
                                                   have q316 := fun (q1 : ¬q4 ≤ q5) => have q41 := (fun (q39 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5)
                                                     (@Tropic.Step.sign_cover q8 _ q39)) :); have q42 := (Tropic.X.D.good _ _ q23 _ _ _ q38 (Classical.byContradiction q41) :); have q74 := (Tropic.X.D.good _ _ q72 _ _ _ q38
                                                     (Classical.byContradiction q41) :); have q153 := (fun (q65 : Tropic.Promo q8 true q64 q3) => have q68 := (Tropic.Step.cmp_link _ q63 _ _ (Tropic.Step.promo_cmp _ _ _ _ q65)
                                                     (Tropic.Step.cmp_z _ _ _ _ q67) :); have q71 := (fun (q69 : ¬Tropic.Good q8 true false q3) => Tropic.Step.promo_sign _ _ _ _ q65 (Tropic.Step.sign_cover _ _ q69) :);
                                                     have q73 := (Tropic.Step.prod_sign _ _ _ q72 rfl _ _ (Classical.byContradiction q71) (Classical.byContradiction q22) :); have q128 := (Tropic.Step.prod_sign _ _ q53 q54 rfl _ false
                                                     (Classical.byContradiction q71) (Tropic.Op.minX q8 (|x|) q64) :); have q129 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q72 false _ _ q60 q128)
                                                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q110 q118) q127 :); have q138 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q74 q81) q129 q137 :);
                                                     have q152 := (Tropic.Step.sign_zero _ _ q73 (Tropic.X.D.doneNeg _ _ _ _ _ q138 q148 q151) :); (Tropic.Step.prod_nz _ q3 _ _ rfl q68 q16 q152 :) :);
                                                     have q154 := (Tropic.X.D.lack q8 q64 true q3 q105 (Tropic.X.NF.atom q8 q3) q153 :); have q169 := (fun (q62 : ¬Tropic.Cmp q8 q63 q64 (Tropic.Op.sub q8 q64 q3)) =>
                                                     have q162 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q159 q62) q161 :); have q165 := (Tropic.X.D.plus _ _ _ _ _ _
                                                     (Tropic.X.D.negate _ _ _ _ _ q154 q155) q162 q164 :); have q167 := (Tropic.X.D.doneNeg _ _ _ _ _ q165 (Tropic.X.NF.atom q8 q64) q166 :); (@Iff.mp (0 < q64) (¬Tropic.Good q8 true true q64)
                                                     (Tropic.Op.ltNot q8 q10 q64) (@And.left _ _ (@Q_large _)) q167 :) :); have q171 := (fun (q61 : ¬Tropic.Good q8 false false q53) => Tropic.Step.cmp_link _ _ _ _
                                                     (Classical.byContradiction q169) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Op.minComp _ _ _ q61) :); have q172 := (Tropic.Step.prod_right _ q3 _ q54 rfl (Classical.byContradiction q171) :);
                                                     have q173 := (Tropic.X.D.good _ _ q23 _ _ _ q60 (Tropic.Step.of_zero _ _ false q172) :); have q186 := (Tropic.X.D.plus _ _ _ _ _ _ q42
                                                     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q173 q179) q185 :); have q314 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q186 q299 q306) q311 q313 :);
                                                     (Tropic.Step.prod_nz q8 q9 q14 q23 (@Eq.refl (NSA.Obj.El q2) q23) q12 q16 (Tropic.Step.sign_zero _ _ q24 q314) :)
                                                   exact Classical.byContradiction q316)
    nlinarith [sq_nonneg (peel warm x)]

variable {d}

set_option maxHeartbeats 4000000 in
/-- Average on positive side equals Vane pairing through J,
since linear term vanishes with M. -/
theorem Plays.tap_avg (p : d.Plays) (b)
    (mean : d.M b plus ≈ᵣ[jGoal G] 0)
    {Z : E.Ray} (cal : d.bay.Cal Z) (z : Pale Z) :
    ravg (fun i => d.tap (ipair b i) plus Z) =ₐ[jGoal G] (d.Vane b plus).pair Z := by
  unfold tap
  rw [ravg_sub (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_Wind d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
                     ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                     ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) b) J) ‹Plot x›)))
                     (legal_auto plus J))) (legal_auto Z J)) (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_mul J) (legal_auto (punch G) J)) (Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app
    (legal_X d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)
    (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) b) J) ‹Plot x›))) (legal_auto plus J))) (legal_auto Z J))),ravg_mul _
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Ray.legal_pair J) (Plot.app (Plot.app (legal_X d J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
          (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bank) b) J) ‹Plot x›))) (legal_auto plus J))) (legal_auto Z J))]
  have m : Z.Mild (jGoal G) := by (set_option backward.isDefEq.respectTransparency false in
                                   have q3 := @Scale.instIsStrictOrderedRingR G
                                   let q4 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q3 }
                                   let q5 := Tropic.Step.one q4
                                   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
                                   let q9 := Ray.energy Z
                                   have q10 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) 2 (Tropic.Op.sub q4 q9 (Ray.tr Z)) 11 rfl rfl
                                   have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) 3 (Ray.tr Z) 11 rfl rfl
                                   have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) 1 q9 11 rfl rfl
                                   have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Tropic.Op.subRow q4 q9 (Ray.tr Z))
                                   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 0 q5 11 rfl rfl) _ _ q11 (Tropic.Op.subRow q4 (Ray.tr Z) q5)
                                   have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                   have q16 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) 0 q5 11 rfl rfl
                                   have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q9 (Ray.tr Z))) (Tropic.Op.leSub q4 q9 (Ray.tr Z)) (And.left (Pale.value z))
                                   have q19 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) 4 (Tropic.Op.sub q4 (Ray.tr Z) q5) 11 rfl rfl
                                   have q20 := @Iff.mp (Ray.tr Z ≤ 1) (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ray.tr Z) q5)) (Tropic.Op.leSub q4 (Ray.tr Z) q5) (And.right (Pale.value z))
                                   have q21 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q10 q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                     (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q20)
                                   let q24 := Scale.res G (Q 505000000)
                                   have q29 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h => Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h =>
                                     Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                   have q31 := fun (q1 : ¬Ray.Mild (jGoal G) Z) => have q25 := (fun (q22 : Tropic.Good q4 true true q9) => have q23 := (Tropic.Step.sign_zero q4 q9 (@Ray.energy_nonneg G κ C E Z) q22 :);
                                     (Tropic.Step.cmp_z q4 q24 q9 q5 q1 q23 :) :); have q27 := (fun (q8 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q9 q5) => have q17 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q16 q8) :); (Tropic.Lin.finish q4 ({ base := 11, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q5) fun h => q9) (Tropic.fork q4 2 (fun h =>
                                     Tropic.Op.sub q4 q9 (Ray.tr Z)) (Tropic.fork q4 3 (fun h => Ray.tr Z) fun h => Tropic.Op.sub q4 (Ray.tr Z) q5)) }) true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q9 11 rfl rfl)
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 0
                                     (@Tropic.checked q4 _ _ 11 rfl rfl) q25 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q16 (Classical.byContradiction q27) (Tropic.Step.cmp_z q4 q24 q9 q5 q1) (Tropic.Mag.twoMark q4 q24) :);
                                     have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q12 q1 q7 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                   exact Classical.byContradiction q31)
  have v := mean.pair_l m
  rw [Ray.zero_pair] at v
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := instHFiniteHFin N
   let q3 := ravg fun i => Ray.pair (Wind d (ipair b i) plus) Z
   let q4 := ravg fun i => Ray.pair (X d (ipair b i) plus) Z
   let q5 := punch G * q4
   let q6 := q3 - q5
   let q7 := Ray.pair (Vane d b plus) Z
   have q8 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Q 505000000
   let q12 := Tropic.Step.one q10
   have q13 := @Iff.mp _ (¬Tropic.Cmp q10 q11 (Q 509000000) q12) (@Iff.refl _) (Q_gap q8)
   let q14 := Scale.v polish
   have q15 := Tropic.Step.cmp_link q10 q14 (Q 509000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
   have q16 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q17 := @Iff.mp _ (¬Tropic.Cmp q10 (Q 509000000) (Q 510000000) q12) (@Iff.refl _) (Q_gap q16)
   let q18 := Scale.R.val (Scale.res G q11)
   let q19 := q11 - q18
   let q20 := Q 504000000
   let q21 := Scale.R.val (Ray.pair (M d b plus) Z)
   let q22 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q21 (@Scale.R.val G 0)
   let q23 := Scale.R.val q7
   let q24 := Scale.R.val q6 - q23
   let q25 := Tropic.Op.mul q10 q21 q20
   let q26 := Tropic.Step.cost q10 q18
   let q27 := Scale.R.val q3
   let q28 := q23 - q27
   let q29 := Tropic.Step.cost q10 q14
   let q30 := Scale.R.val (Scale.res G q14)
   let q31 := q14 - q30
   let q32 := 2 * clip
   let q33 := Scale.R.val (Scale.res G q32)
   let q34 := q32 - q33
   let q35 := Scale.R.val q4
   let q36 := q21 - q35
   let q37 := Tropic.Op.mul q10 q36 q34
   let q38 := Tropic.Op.mul q10 q33 q36
   let q39 := Tropic.Op.mul q10 q36 q20
   let q40 := Scale.R.val (punch G) * q35
   let q41 := Tropic.Op.mul q10 q35 q34
   let q42 := Tropic.Op.mul q10 q33 q21
   have q43 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 1 (Q 510000000) 29 rfl rfl
   have q44 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 0 q12 29 rfl rfl
   let q45 := Tropic.Step.two q10
   let q46 := Tropic.Mag.join q10 q45 (Scale.v G)
   have q47 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q46)
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q44 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) q47
   have q49 := @Iff.mp _ (¬Tropic.Cmp q10 q45 (Q 510000000) q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q50 := Tropic.checked q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                       (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25) fun h =>
                                       q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))) 29 rfl rfl
   have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q43 q49 q15 _ q48 q50
   have q53 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q45 q11) (Q 509000000)) (Scale.v G))
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q44 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rightMark _ _ _ _ q53)
   have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q43 q49 q15 _ q54 q50
   have q56 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 4 (Q 509000000) 29 rfl rfl
   have q57 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 5 (Tropic.Step.cost q10
     (Q 509000000)) 29 rfl rfl
   have q58 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q53))
   have q59 := Tropic.Mag.weak _ _ _ q45 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q10 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ q13) q58
   have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ _ _ (@Tropic.spot_intro q10 _ 5 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q53))) _ q59
   have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q60
   have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 4 _ 29 rfl rfl) q13 q15 _ q61 (@Tropic.checked q10 _ _ 29 rfl rfl)
   have q63 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q62) (@Tropic.Mag.forceOut q10 _ _ _ q12 _ q44 _ _ q43 q17 q15 _ q54 q50)
   have q64 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 6
     (Tropic.Step.cost q10 q11) 29 rfl rfl
   have q65 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q53))
   have q66 := @Nat.le_of_ble_eq_true (Nat.succ 504000000) 505000000 rfl
   have q67 := @Iff.mp _ (¬Tropic.Cmp q10 q20 q11 q12) (@Iff.refl _) (Q_gap q66)
   have q68 := Tropic.Mag.weak _ _ _ q45 _ _ (@Tropic.spot_intro q10 _ 3 q11 29 rfl rfl) _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) q58
   have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q64 q65) _ q68
   have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q69
   have q73 := fun (q52 : ¬Tropic.Cmp q10 (Scale.v G) q11 q12) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 3 q11 29 rfl rfl) q52 q15 _ q70 (@Tropic.checked q10 _ _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q63 q71) :)
   have q74 := Tropic.Op.impApp _ _ (@Scale.res_approx G q11) (Classical.byContradiction q73)
   have q75 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q12 q19) (@Iff.refl _) q74
   let q77 := Tropic.Step.zero q10
   have q81 := fun (q79 : Tropic.Good q10 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q77 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q20 true q79)
   have q82 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 7 q20 29 rfl rfl
   have q83 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                          (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                          (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                          fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 8
     (Tropic.Step.cost q10 q20) 29 rfl rfl
   have q84 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q45 q18) q20)
   have q85 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q84)
   have q86 := Tropic.Mag.weak _ _ _ q45 _ _ q82 _ _ q83 (Tropic.Step.cost_lb q10 q20) q81 q85
   have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q20 _ (@Tropic.spot_intro q10 _ 8 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q20 (@Tropic.Mag.rootMark q10 _))) _ q86
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q87
   have q89 := @Iff.mp _ (¬Tropic.Cmp q10 q45 q20 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q90 := Tropic.checked q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                       (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                       (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25) fun h =>
                                       q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))))) 29 rfl rfl
   have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q82 q89 q15 _ q88 q90
   have q94 := fun (q92 : Tropic.Cmp q10 q18 q12 q22) => Iff.mp (@Iff.refl _) v (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q92)
   have q105 := fun (q103 : Tropic.Cmp q10 q30 q12 q28) => Iff.mp (@Iff.refl _) (@V_pair _ qi1 _ _ _ _ _ p b plus cal) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q103)
   have q109 := fun (q107 : Tropic.Good q10 false false q26) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q107)
   have q118 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q20 q30) q11)
   have q119 := Tropic.Mag.marked _ _ _ _ _ q64 (Tropic.Mag.rightMark _ _ _ _ q118)
   have q120 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 3 q11 29 rfl rfl
   have q121 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q20 q30) q11)
   have q122 := Tropic.Mag.weak _ _ _ q45 _ _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) q121
   have q123 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ (Tropic.Mag.plus _ _ _ _ q119 _ q122)
   have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 3 q11 29 rfl rfl) q67 q15 _ q123 (@Tropic.checked q10 _ _ 29 rfl rfl)
   have q132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q11 _ q64 (@Tropic.Mag.rightMark q10 _ q20 q11 (@Tropic.Mag.rootMark q10 _))) _ (@Tropic.Mag.weak q10 _ _ q45 q11 _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11)
     (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.twoMark q10 _))
   have q133 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q132
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q120 q67 q15 _ q133 (@Tropic.checked q10 _ _ 29 rfl rfl)
   have q137 := fun (q135 : Tropic.Good q10 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q135)
   have q138 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 16 q29 29 rfl rfl
   let q139 := Tropic.Mag.join q10 q20 q11
   have q146 := fun (q131 : Tropic.Cmp q10 q45 q29 q12) => have q140 := (Tropic.Mag.weak _ _ _ _ _ _ q138 _ _ q44 q131 q137 (Tropic.Mag.twoMark q10 q139) :); have q141 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _
     (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q140 :); have q142 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 16 q29 29 rfl rfl) _ q141 (@Tropic.checked q10 _ _ 29 rfl rfl) :);
     have q143 := (Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q44 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q142 :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q56 q13 q15 _ q143
     (@Tropic.checked q10 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q134 q144) :)
   let q149 := Tropic.Mag.join q10 (Tropic.Mag.join q10 q45 (Q 509000000)) (Scale.v G)
   have q150 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q149)
   have q151 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q44 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) q150
   have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q43 q49 q15 _ q151 q50
   have q153 := Tropic.Mag.joinOut _ _ _ _ q152 (@Tropic.Mag.forceOut q10 _ q149 _ q12 _ q44 _ _ q43 q17 q15 _ q151 q50)
   have q156 := fun (q148 : ¬Tropic.Cmp q10 (Scale.v G) q14 q12) => have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q148 q15 _ (@Tropic.Mag.weak q10 _ q149 _ q14 _
     (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q12 _ q44 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q10 q45 q29 q14 (Tropic.Step.cost_ub _ _ q146) q137) (@Tropic.Mag.rightMark q10 q149 q45 _ (@Tropic.Mag.leftMark q10 q149 _ _
     (Tropic.Mag.rootMark q10 q149)))) (@Tropic.checked q10 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q153 q154) :)
   have q157 := Tropic.Op.impApp _ _ (@Scale.res_approx G q14) (Classical.byContradiction q156)
   have q158 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q12 q31) (@Iff.refl _) q157
   have q159 := Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q146) q137
   have q160 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q46 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ (@Tropic.Mag.scaleLB q10 _ q46 q14 _ q138)
   have q164 := fun (q147 : Tropic.Cmp q10 q45 q14 q31) => have q161 := (Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.plus q10 _ q46 _ (@Tropic.Mag.weak q10 _ q46 q45 q29 _ q138 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl)
     (Tropic.Step.cost_ub _ _ q146) q137 (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46))) _ (@Tropic.Mag.weak q10 _ q46 q45 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q31 _
     (@Tropic.spot_intro q10 _ 20 q31 29 rfl rfl) q147 q159 (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46)))) :); have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 20 q31 29 rfl rfl) _ _ q44 q158
     (Tropic.Step.cmp_link _ _ _ _ q147 q159) _ q161 (@Tropic.checked q10 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q162) :)
   have q165 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
   have q167 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q165 q166
   have q168 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q14 q30) (Tropic.X.NF.atom q10 q14) (Tropic.X.NF.atom q10 q30) q167
   have q169 := Tropic.X.D.small q10 false q14 false q31 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q14 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q10))))) q168 q164
   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q172 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q171 q166
   have q175 := fun (q130 : ¬Tropic.Cmp q10 q45 q14 q30) => have q170 := (Tropic.X.D.small q10 false q14 false q30 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q30 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))) (Tropic.X.NF.atom q10 q30) q130 :); have q173 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q170 q169 q172) (Tropic.X.NF.atom q10 q14) :);
     (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q146) q137 q173 :)
   have q176 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q175) q159
   have q177 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 18 q30 29 rfl rfl
   have q178 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 17
     (Tropic.Step.cost q10 q30) 29 rfl rfl
   have q179 := Tropic.Mag.weak _ _ _ q45 _ _ q177 _ _ q178 (Tropic.Step.cost_lb q10 q30) q176 q121
   have q180 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q30 _ (@Tropic.spot_intro q10 _ 17 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ q20 q30 (@Tropic.Mag.leftMark q10 _ _ q11 q118))) _ q179
   have q181 := Tropic.Mag.plus _ _ _ _ q180 _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q29 _ q138 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) (Tropic.Step.cost_ub _ _ q146) q137 q121) _
     (@Tropic.Mag.weak q10 _ _ q45 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q30 _ q177 (Classical.byContradiction q175) q159 q121))
   have q182 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 16 q29 29 rfl rfl) _ q181 (@Tropic.checked q10 _ _ 29 rfl rfl)
   have q183 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q44 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q182
   have q184 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q56 q13 q15 _ q183 (@Tropic.checked q10 _ _ 29 rfl rfl)
   let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10)))
   let q189 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   let q190 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q187 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q189)
   have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q189 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q187
   have q193 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q191 q192
   have q194 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q11 q18) (Tropic.X.NF.atom q10 q11) (Tropic.X.NF.atom q10 q18) q193
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10))
   have q198 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q196 q191 q197
   have q199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q189)
   have q200 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q196 q199
   have q207 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q46 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ (@Tropic.Mag.scaleLB q10 _ q46 q18 _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl))
   let q212 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   let q213 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q212
   let q214 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   let q215 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q213 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q214)
   have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q217 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q213
   have q218 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q216 q217
   have q219 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q23 q27) (Tropic.X.NF.atom q10 q23) (Tropic.X.NF.atom q10 q27) q218
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q221 q216 q197
   let q223 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q224 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q223
   have q225 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q33 _ _ _ 1 q224
   have q226 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q225 (@Eq.refl Bool true)
   let q227 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q228 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q227
   have q229 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q33 _ _ _ 1 q228
   have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q229 (@Eq.refl Bool true)
   let q231 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q33 (nat_lit 1) q223
   let q232 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q231
   let q233 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q33 (nat_lit 1) q227
   let q234 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q233
   have q235 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q232 q234
   have q236 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q226 q230 q235
   have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q238 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q223
   have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q238
   have q240 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q237 q239
   have q241 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q21 q35) (Tropic.X.NF.atom q10 q21) (Tropic.X.NF.atom q10 q35) q240
   have q242 := Tropic.X.NF.mul _ q33 q36 q38 _ _ _ (@Eq.refl (Hy ℝ) q38) (Tropic.X.NF.atom q10 q33) q241 q236
   have q246 := Tropic.Mag.marked _ _ _ _ _ q64 (@Tropic.Mag.rightMark q10 _ q20 q11 (@Tropic.Mag.leftMark q10 _ q139 q30 (@Tropic.Mag.rootMark q10 _)))
   have q247 := Tropic.Mag.plus _ _ _ _ q246 _ (@Tropic.Mag.weak q10 _ _ q45 q11 _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.twoMark q10 _))
   have q248 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q247
   have q249 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q120 q67 q15 _ q248 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ q30 _ q178 (@Tropic.Mag.rightMark q10 _ q139 q30 (@Tropic.Mag.rootMark q10 _))) _ (@Tropic.Mag.weak q10 _ _ q45 q30 _ q177 _ _ q178 (Tropic.Step.cost_lb q10 q30) q176
     (@Tropic.Mag.twoMark q10 _))
   have q251 := Tropic.Mag.plus _ _ _ _ q250 _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q29 _ q138 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) (Tropic.Step.cost_ub _ _ q146) q137 (@Tropic.Mag.twoMark q10 _)) _
     (@Tropic.Mag.weak q10 _ _ q45 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q30 _ q177 (Classical.byContradiction q175) q159 (@Tropic.Mag.twoMark q10 _)))
   have q252 := Tropic.Mag.forceMark _ _ _ _ _ q138 _ q251 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q253 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q44 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q252
   have q254 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q56 q13 q15 _ q253 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q257 := fun (q255 : Tropic.Cmp q10 q30 q12 q36) => Iff.mp (@Iff.refl _) (@M_pair _ qi1 _ _ _ _ _ p b plus cal) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q255)
   have q261 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 q139 q30) _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))
   have q262 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 13 q26 29 rfl rfl
   have q263 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 q139 q30)
   have q267 := Tropic.Mag.marked _ _ _ _ _ q83 (@Tropic.Mag.leftMark q10 _ q20 q11 (@Tropic.Mag.leftMark q10 _ q139 q30 (@Tropic.Mag.rootMark q10 _)))
   have q268 := Tropic.Mag.plus _ _ _ _ q267 _ (@Tropic.Mag.weak q10 _ _ q45 q20 _ q82 _ _ q83 (Tropic.Step.cost_lb q10 q20) q81 q263)
   have q270 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q271 := Tropic.Op.scaleMul q10 2 q20 q32 1 2 rfl (Tropic.Op.castRow q10 2)
   let q272 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q273 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q272
   have q274 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q273 rfl
   let q275 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q272
   have q276 := Tropic.X.NF.scale q10 q20 q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q272) q275 0 2 1 0 rfl q271 (Tropic.X.NF.atom q10 q20) q274
   have q277 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q275
   let q278 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))
   have q279 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q280 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q279 q277
   have q281 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q10 q32 q33) q276 (Tropic.X.NF.atom q10 q33) q280
   have q282 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q223
   have q283 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q33 _ _ _ 1 q282
   have q284 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q283 rfl
   have q285 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q10) q227
   have q286 := @Cash.Proof.preR _ (Tropic.X.NF.setup q10) q33 _ _ _ 1 q285
   have q287 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q286 rfl
   let q288 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q233
   have q289 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q231) q288
   have q290 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q284 q287 q289
   have q291 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q21 _ _ _ 1 q273
   have q292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q291 rfl
   have q293 := @Cash.Proof.preL _ (Tropic.X.NF.setup q10) q35 _ _ _ 1 q273
   have q294 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q293 rfl
   let q295 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q21 (nat_lit 1) q272
   let q296 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q35 (nat_lit 1) q272
   have q297 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q295) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q296)
   have q298 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q292 q294 q297
   have q299 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q296) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
     (⟨2, 0, 0⟩) q295)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q231) q288)
   have q300 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q298 q290 q299
   have q301 := Tropic.X.NF.mul _ _ _ q37 _ _ _ rfl q241 q281 q300
   have q304 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q45 q20) q11) (Q 509000000)) (Scale.v G))
   have q305 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q44 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.rightMark _ _ _ _ q304)
   have q306 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q43 q49 q15 _ q305 q50
   have q307 := Tropic.Mag.marked _ _ _ _ _ q64 (@Tropic.Mag.rightMark q10 _ _ q11 (@Tropic.Mag.leftMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q304)))
   have q308 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 _ _ q11 (@Tropic.Mag.leftMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q304)))
   have q309 := Tropic.Mag.weak _ _ _ q45 _ _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) q308
   have q310 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ (Tropic.Mag.plus _ _ _ _ q307 _ q309)
   have q311 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q120 q67 q15 _ q310 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q312 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 _ _ _ _ q57 (@Tropic.Mag.rightMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q304))) _ (@Tropic.Mag.weak q10 _ _ q45 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q10 (Q 509000000))
     (Tropic.Step.cmp_z _ _ _ _ q13) q308)
   have q313 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q312
   have q314 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q56 q13 q15 _ q313 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q315 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q306 q311) q314
   have q316 := Tropic.Mag.joinOut _ _ _ _ q315 (@Tropic.Mag.forceOut q10 _ _ _ q12 _ q44 _ _ q43 q17 q15 _ q305 q50)
   have q317 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 _ _ q11 (@Tropic.Mag.leftMark q10 _ _ _ (@Tropic.Mag.leftMark q10 _ _ _ q304)))
   have q318 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ (Tropic.Mag.marked _ _ _ _ _ q83 q317)
   have q322 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q273 rfl
   have q325 := fun (q320 : ¬Tropic.Cmp q10 q45 q20 q32) => have q321 := (Tropic.X.D.small q10 false q20 false q32 q275 q276 q320 :); have q323 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q321 q322)
     (Tropic.X.NF.atom q10 q20) :); (@Iff.mp (0 < q20) (¬Tropic.Good q10 true true q20) (Tropic.Op.ltNot q10 q77 q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q10 q20 true q323) :)
   have q329 := fun (q319 : ¬Tropic.Cmp q10 q45 q32 q20) => have q326 := (Tropic.X.D.small q10 false q32 false q20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q272) (Tropic.X.NF.atom q10 q20) q319 :);
     have q327 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q326 q274) q276 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q325) q81 q327 :)
   have q330 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q325) q81
   have q331 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 24 q32 29 rfl rfl) _ _ q82 (Classical.byContradiction q329) q330 q308
   have q332 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q20 _ q82 _ _ q83 (Tropic.Step.cost_lb q10 q20) q81 q308) _ q331
   have q335 := fun (q303 : ¬Tropic.Cmp q10 (Scale.v G) q32 q12) => have q333 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 24 q32 29 rfl rfl) q303 q15 _ (Tropic.Mag.plus _ _ _ _ q318 _ q332)
     (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q316 q333) :)
   have q336 := Tropic.Op.impApp _ _ (@Scale.res_approx G q32) (Classical.byContradiction q335)
   have q337 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v G) q12 q34) (@Iff.refl _) q336
   have q343 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q149 q45 _ _ q56 _ _ q57 (Tropic.Step.cost_lb q10 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q10 q149 q45 _ (@Tropic.Mag.leftMark q10 q149 _ _
     (Tropic.Mag.rootMark q10 q149)))) _ (@Tropic.Mag.strong q10 _ q149 q11 q12 _ q44 _ _ q56 q13 q15)
   have q348 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q149 _ _ (Tropic.Mag.rootMark q10 q149))
   have q349 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 10 q24 29 rfl rfl
   have q350 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 25 q38 29 rfl rfl
   have q357 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q291 rfl
   have q358 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q293 rfl
   have q359 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q295) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q296)
   have q360 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q357 q358 q359
   have q361 := Tropic.X.NF.mul _ _ _ q39 _ _ _ (@Eq.refl (Hy ℝ) q39) q241 (Tropic.X.NF.atom q10 q20) q360
   have q362 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q296
   have q363 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q362 rfl
   have q364 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q10) q295
   have q365 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q364 rfl
   have q366 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q296) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q295)
   have q367 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q363 q365 q366
   have q369 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q296 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q370 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q295 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q371 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q369 q370 q197
   have q372 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q231) q288)
   have q373 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q371 q372
   have q375 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q376 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q233 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q377 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q375 q376 q197
   have q380 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 26 q39 29 rfl rfl
   have q405 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q215 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q231) q288)
   have q406 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 2, 0⟩) q296) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
     (⟨2, 0, 0⟩) q295)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q231) q288) q215)
   have q407 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q405 q406
   have q410 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 _ q139 q18 (@Tropic.Mag.leftMark q10 _ _ q30 (@Tropic.Mag.rootMark q10 _)))
   have q411 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q64 q410) _ (@Tropic.Mag.weak q10 _ _ q45 q11 _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.twoMark q10 _))
   have q412 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _ q411
   have q413 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q120 q67 q15 _ q412 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   let q414 := Tropic.Mag.join q10 (Tropic.Mag.join q10 q139 q18) q30
   have q415 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q414)
   have q416 := Tropic.Mag.weak _ _ _ q45 _ _ q177 _ _ q178 (Tropic.Step.cost_lb q10 q30) q176 (Tropic.Mag.twoMark q10 q414)
   have q417 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q178 q415) _ q416
   have q418 := Tropic.Mag.plus _ _ _ _ q417 _ (@Tropic.Mag.plus q10 _ q414 _ (@Tropic.Mag.weak q10 _ q414 q45 q29 _ q138 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) (Tropic.Step.cost_ub _ _ q146) q137
     (Tropic.Mag.twoMark q10 q414)) _ (@Tropic.Mag.weak q10 _ q414 q45 q14 _ (@Tropic.spot_intro q10 _ 19 q14 29 rfl rfl) q30 _ q177 (Classical.byContradiction q175) q159 (Tropic.Mag.twoMark q10 q414)))
   have q419 := Tropic.Mag.forceMark _ _ _ _ _ q138 _ q418 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q420 := Tropic.Mag.weak _ _ _ _ _ _ q56 _ _ q44 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13) q419
   have q421 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q56 q13 q15 _ q420 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true))
   have q423 := Tropic.X.NF.sub q10 q21 q77 q22 q238 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q10)) q238 (Tropic.Op.subRow q10 q21 q77) (Tropic.X.NF.atom q10 q21) (@Eq.refl (Hy ℝ) q77) q239
   have q432 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q414 _ q30 (Tropic.Mag.rootMark q10 q414))
   have q433 := Tropic.Mag.marked _ _ _ _ _ q83 (Tropic.Mag.leftMark _ _ _ _ q432)
   have q434 := Tropic.Mag.plus _ _ _ _ q433 _ (@Tropic.Mag.weak q10 _ q414 q45 q20 _ q82 _ _ q83 (Tropic.Step.cost_lb q10 q20) q81 (Tropic.Mag.twoMark q10 q414))
   let q439 := Tropic.Mag.join q10 (Tropic.Mag.join q10 q45 q18) (Scale.v G)
   have q440 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q439)
   have q441 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ q44 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q17) q440
   have q442 := Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q43 q49 q15 _ q441 q50
   have q456 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 27 q33 29 rfl rfl
   have q457 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 28 q35 29 rfl rfl
   have q458 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 29 q40 29 rfl rfl
   have q473 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q293 rfl
   have q474 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q286 rfl
   have q475 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q296) q234
   have q476 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ q473 q474 q475
   have q477 := Tropic.X.NF.mul _ q35 _ q41 _ _ _ (@Eq.refl (Hy ℝ) q41) (Tropic.X.NF.atom q10 q35) q281 q476
   have q478 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q296 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q479 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q233 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q480 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q478 q479 q197
   have q493 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q371 q377 q197
   have q495 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q364 rfl
   have q497 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q295 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q498 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q296)
   have q499 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q497 q498
   have q500 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q296) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q232 q234)
   have q501 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q499 q500
   have q503 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) q232
   have q504 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q376 q503
   have q505 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q232
   have q506 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q369 q504 q505
   have q510 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 31 q42 29 rfl rfl
   have q511 := Tropic.spot_intro q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000) (Tropic.fork q10 2 (fun h => q19) fun h => q11))
                                           (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10 (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11
                                           (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25)
                                           fun h => q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29) fun h => Tropic.Step.cost q10 q30)
     (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27 (Tropic.fork q10 25 (Tropic.fork q10 24
     (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h => q42)))) }) 12 q25 29 rfl rfl
   have q528 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) q232 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨2, 0, 0⟩) q296) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10)
     (⟨0, 2, 0⟩) q295))
   have q529 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q288 q215
   have q530 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q288
   have q531 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q375 q530
   have q532 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q531 q529
   have q533 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q288 q215)
   have q534 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q371 q532 q533
   let q536 := q27 - Scale.R.val q5
   let q537 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q214
   let q538 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q234 q537
   have q539 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q537
   have q540 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q479 q539
   have q541 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q10) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q229 rfl
   let q542 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q278
   let q543 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q227
   have q544 := Tropic.X.NF.mul q10 q33 q35 q40 q542 q543 q288 rfl (Tropic.X.NF.atom q10 q33) (Tropic.X.NF.atom q10 q35) q541
   have q545 := Tropic.X.NF.sub _ q27 q40 q536 _ _ _ (Tropic.Op.subRow q10 q27 q40) (Tropic.X.NF.atom q10 q27) q544 q540
   have q546 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q10) q234 q537
   have q547 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q548 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q547 q539
   have q549 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q548 q546
   have q550 := Tropic.X.NF.sub q10 q536 q23 q24 q538 q213 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) q234 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q212) q537))
     (Tropic.Op.subRow q10 q536 q23) q545 (Tropic.X.NF.atom q10 q23) q549
   have q551 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q376 q222 q197
   have q572 := Tropic.X.NF.mul _ q33 q21 q42 _ _ _ rfl (Tropic.X.NF.atom q10 q33) (Tropic.X.NF.atom q10 q21) q226
   have q573 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q575 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q10) q234
   have q576 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q573 q575
   have q578 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) q212) q537) q234
   have q635 := @Cash.Proof.both _ (Tropic.X.NF.setup q10) _ _ _ _ _ _ _ q573 q479 q197
   have q652 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q654 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q10) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))))
   have q655 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q10) _ _ _ _ _ q191 q654
   have q657 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q10) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q10) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q10))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q665 := fun (q1 : ¬AlmostEq (jGoal G) q6 q7) => have q98 := (fun (q97 : ¬Grow (jGoal G) 1 (q6 - q7)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q99 := (@Iff.mp _ (Tropic.Cmp q10 q18 q12 q24) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q98) :); have q211 := (fun (q100 : Tropic.Cmp q10 q45 q24 q28) => have q106 := (Tropic.Step.cmp_link _ _ _ _ q100 (Tropic.Step.cmp_link _ _ _ _ q99 q15) :); have q116 := (fun
     (q102 : Tropic.Cmp q10 q45 q26 q12) => have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) _ _ q44 q102 q109 (Tropic.Mag.twoMark q10 q30) :); have q111 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 _ q30 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q110 :); have q112 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) _ q111
     (@Tropic.checked q10 _ _ 29 rfl rfl) :); have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q99 q15 q112 :); have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q10 _ q30 q45 q24 _
     (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q28 _ (@Tropic.spot_intro q10 _ 15 q28 29 rfl rfl) q100 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Mag.twoMark q10 q30)) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 15 q28 29 rfl rfl) _ _ q44 q105 q106 _ q114 (@Tropic.checked q10 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :); have q186 := (fun (q117 : Tropic.Cmp q10 q45 q18 q11) =>
     have q125 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q26 _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl)
     (Tropic.Step.cost_ub _ _ q116) q109 q121) _ q119) _ (@Tropic.Mag.plus q10 _ _ _ q122 _ (@Tropic.Mag.weak q10 _ _ q45 q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) q11 _ q120 q117 (@Tropic.Step.cmp_link q10 q45 q26 q18
     (Tropic.Step.cost_ub _ _ q116) q109) q121)) :); have q126 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) _ q125 (@Tropic.checked q10 _ _ 29 rfl rfl) :); have q127 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
     (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q99 q15 q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.weak q10 _ _ q45 q24 _ (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q28 _
     (@Tropic.spot_intro q10 _ 15 q28 29 rfl rfl) q100 (Tropic.Step.cmp_link _ _ _ _ q99 q15) q121) :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 15 q28 29 rfl rfl) _ _ q44 q105 q106 _ q128
     (@Tropic.checked q10 _ _ 29 rfl rfl) :); have q185 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q129) q184 :); (Tropic.Mag.finish _ _ q185 :) :); have q188 := (Tropic.X.D.small q10 false q18 false q11 q187
     (Tropic.X.NF.atom q10 q11) q186 :); have q204 := (fun (q101 : ¬Tropic.Cmp q10 q45 q18 q19) => have q195 := (Tropic.X.D.small q10 false q18 true q19 q190 q194 q101 :); have q201 := (Tropic.X.D.plus _ _ _ _ _ _ q188
     (Tropic.X.D.negate _ _ _ _ _ q195 q198) q200 :); have q202 := (Tropic.X.D.donePos _ _ _ _ q201 (Tropic.X.NF.atom q10 q18) :); (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q116) q109 q202 :) :);
     have q205 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q116) q109 :); have q206 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q204) q205 :); have q208 := (Tropic.Mag.plus _ _ _ _ q207 _
     (@Tropic.Mag.plus q10 _ q46 _ (@Tropic.Mag.weak q10 _ q46 q45 q26 _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) (Tropic.Step.cost_ub _ _ q116) q109 (@Tropic.Mag.leftMark q10 q46 q45 _
     (Tropic.Mag.rootMark q10 q46))) _ (@Tropic.Mag.weak q10 _ q46 q45 q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) (Classical.byContradiction q204) q205
     (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46)))) :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) _ _ q44 q75 q206 _ q208 (@Tropic.checked q10 _ _ 29 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q209) :) :); have q220 := (Tropic.X.D.small q10 false q24 true q28 q215 q219 q211 :); have q399 := (Tropic.X.G.lower _ _ q24 (XRTrop.val G (q6 - q7)) (@Eq.refl Bool true)
     (Tropic.Step.cmp_link _ _ _ _ q99 q15) :); have q400 := (Tropic.Mag.weak q10 ({ base := 29, env := Tropic.fork q10 15 (Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => Q 510000000)
                                                                                       (Tropic.fork q10 2 (fun h => q19) fun h => q11)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => Q 509000000) fun h => Tropic.Step.cost q10
                                                                                       (Q 509000000)) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11) fun h => q20))) (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h =>
                                                                                       Tropic.Step.cost q10 q20) fun h => q22) (Tropic.fork q10 10 (fun h => q24) fun h => q21)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q25) fun h =>
                                                                                       q26) (Tropic.fork q10 14 (fun h => q18) fun h => q28)))) (Tropic.fork q10 23 (Tropic.fork q10 19 (Tropic.fork q10 17 (Tropic.fork q10 16 (fun h => q29)
     fun h => Tropic.Step.cost q10 q30) (Tropic.fork q10 18 (fun h => q30) fun h => q14)) (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => q31) fun h => q34) (Tropic.fork q10 22 (fun h => q36) fun h => q37))) (Tropic.fork q10 27
     (Tropic.fork q10 25 (Tropic.fork q10 24 (fun h => q32) fun h => q38) (Tropic.fork q10 26 (fun h => q39) fun h => q33)) (Tropic.fork q10 29 (Tropic.fork q10 28 (fun h => q35) fun h => q40) (Tropic.fork q10 30 (fun h => q41) fun h =>
     q42)))) }) q46 (Scale.v G) q12 (Tropic.Pack.spot (Nat.pow 29 0)) q44 q24 (Tropic.Pack.spot (Nat.pow 29 10)) q349 q399 q15 q47 :); have q435 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q414 q18 q12 _ q44 q24 _ q349 q99 q15
     (@Tropic.Mag.rightMark q10 q414 q139 q18 (@Tropic.Mag.leftMark q10 q414 _ q30 (Tropic.Mag.rootMark q10 q414)))) _ q434 :); have q462 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.weak q10 _ q439 q18 q12 _ q44 q24 _ q349 q99 q15
     (@Tropic.Mag.rightMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) 2 :); have q517 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q414 q18 q12 _ q44 q24 _ q349 q99 q15
     (@Tropic.Mag.rightMark q10 q414 q139 q18 (@Tropic.Mag.leftMark q10 q414 _ q30 (Tropic.Mag.rootMark q10 q414)))) _ q433 :); have q571 := (fun (q243 : Tropic.Cmp q10 q45 q24 q38) => have q260 := (fun
     (q258 : Tropic.Good q10 false false q36) => Tropic.Step.cmp_link _ _ _ _ q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q33 q36 q38 rfl q258) :); have q339 := (Tropic.Step.cmp_link _ _ _ _ q243
     (Tropic.Step.cmp_link _ _ _ _ q99 q15) :); have q351 := (Tropic.Mag.weak _ _ _ _ _ _ q349 _ _ q350 q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15) q348 :); have q387 := (fun (q245 : Tropic.Cmp q10 q45 q26 q12) =>
     have q264 := (Tropic.Mag.weak _ _ _ _ _ _ q262 _ _ q44 q245 q109 q263 :); have q265 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q10 _ 13 q26 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q261 _ q264) (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q266 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q99 q15 q265 :); have q342 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q10 _ q149 q45 q26 _ q262 q12 _ q44 q245 q109 (@Tropic.Mag.leftMark q10 q149 q45 _ (@Tropic.Mag.leftMark q10 q149 _ _ (Tropic.Mag.rootMark q10 q149)))) _ (@Tropic.Mag.marked q10 _ q149 _ _ q57
     (@Tropic.Mag.rightMark q10 q149 q45 _ (@Tropic.Mag.leftMark q10 q149 _ _ (Tropic.Mag.rootMark q10 q149)))) :); have q344 := (Tropic.Mag.forceMark _ _ _ _ _ q262 _ (Tropic.Mag.plus _ _ _ _ q342 _ q343) (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q345 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q99 q15 q344 :); have q346 := (Tropic.Mag.plus _ _ _ _ q345 _ (@Tropic.Mag.strong q10 _ q149 q30 q36 _
     (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q12 _ q44 q257 q260) :); have q347 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q149 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q346 :); have q356 := (fun
     (q302 : Tropic.Cmp q10 q45 q38 q37) => have q341 := (fun (q338 : Tropic.Good q10 false false q34) => Tropic.Step.cmp_link _ _ _ _ q302 q339 (Tropic.Step.prod_right q10 q36 q34 q37 rfl q338) :);
     have q352 := (Tropic.Mag.weak _ _ _ _ _ _ q350 _ _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) q302 q339 q348 :); have q353 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q149 _ (@Tropic.Mag.ofMul q10 _ q36 _
     (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q45 q38 q37 q302 q339))) _
     (Tropic.Mag.plus _ _ _ _ q351 _ q352) :); have q354 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q341 _ (Tropic.Mag.plus _ _ _ _ q347 _ q353) (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q153 q354) :) :); have q379 := (fun (q269 : ¬Tropic.Cmp q10 q45 q38 q39) => have q368 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q361 q269) q367 :); have q374 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q301 q356) q368 q373 :); (Tropic.Step.cmp_link _ _ _ _ q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15)
     (Tropic.X.D.doneNeg _ _ _ _ _ q374 q242 q377) :) :); have q381 := (Tropic.Mag.weak _ _ _ _ _ _ q350 _ _ q380 (Classical.byContradiction q379) q339 q263 :); have q382 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q24 _
     (@Tropic.spot_intro q10 _ 10 q24 29 rfl rfl) q38 _ (@Tropic.spot_intro q10 _ 25 q38 29 (@Eq.refl (Hy ℝ) q38) rfl) q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15) q263) _ q381 :); have q383 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q20 _ q82 q39 _ (@Tropic.spot_intro q10 _ 26 q39 29 rfl rfl) rfl (@Tropic.Step.prod_nz q10 q36 q20 q39 rfl q260 q81))) _ q382 :);
     have q384 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q266 _ q268) _ q383 :); have q385 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) _ _ q44 q257 q260 _ q384 (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q386 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q249 q254) q385 :); (Tropic.Mag.finish _ _ q386 :) :); have q397 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q46 _
     (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ (@Tropic.Mag.strong q10 _ q46 q30 q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q12 _ q44 q257 q260) :); have q404 := (fun (q393 : Tropic.Cmp q10 q45 q24 q37) =>
     have q396 := (fun (q394 : Tropic.Good q10 false false q34) => Tropic.Step.cmp_link _ _ _ _ q393 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q36 q34 q37 rfl q394) :); have q398 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 _ q46 _ (@Tropic.Mag.ofMul q10 _ q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) rfl
     (@Tropic.Step.cmp_link q10 q45 q24 q37 q393 (Tropic.Step.cmp_link _ _ _ _ q99 q15)))) _ (@Tropic.Mag.weak q10 _ q46 q45 q24 _ q349 q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) q393 (Tropic.Step.cmp_link _ _ _ _ q99 q15)
     (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46))) :); have q401 := (Tropic.Mag.plus _ _ _ _ q397 _ (Tropic.Mag.plus _ _ _ _ q400 _ q398) :); have q402 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q396 _ q401 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q402) :) :);
     have q408 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q219 q211) (Tropic.X.D.small _ false _ false _ _ q301 q404) q407 :); have q451 := (fun (q449 : Tropic.Good q10 false false q33) =>
     Tropic.Step.cmp_link _ _ _ _ q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_left q10 q33 q36 q38 rfl q449) :); have q486 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 q18 q12 _ q44 q24 _ q349 q99 q15
     (@Tropic.Mag.rightMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) _ (@Tropic.Mag.strong q10 _ q439 q30 q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q12 _ q44 q257 q260) :);
     have q487 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q486 :); have q518 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q414 q45 q20 _ q82 _ _ q83
     (Tropic.Step.cost_lb q10 q20) q81 (Tropic.Mag.twoMark q10 q414)) _ (@Tropic.Mag.ofUnit q10 _ q414 _ (@Tropic.Mag.ofMul q10 _ q33 _ q456 q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q38 _ q350 (@Eq.refl (Hy ℝ) q38) q339)) :);
     have q525 := (fun (q409 : Tropic.Cmp q10 q45 q24 q42) => have q427 := (fun (q422 : ¬Tropic.Cmp q10 q45 q21 q22) => have q424 := (Tropic.X.D.small q10 false q21 false q22 q238 q423 q422 :); have q425 := (Tropic.X.D.donePos _ _ _ _ q424
     (Tropic.X.NF.atom q10 q21) :); (Tropic.Step.cmp_link _ _ _ _ q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q33 q21 q42 rfl q425) :) :); have q430 := (fun (q428 : Tropic.Good q10 false false q21) =>
     Tropic.Step.cmp_link _ _ _ _ q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q33 q21 q42 rfl q428) :); have q431 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q427) q430 :);
     have q436 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q414 _ (@Tropic.Mag.ofMul q10 _ q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q20 _ q82 q25 _ (@Tropic.spot_intro q10 _ 12 q25 29 rfl rfl) rfl
     (@Tropic.Step.prod_nz q10 q21 q20 q25 rfl q430 q81))) _ (@Tropic.Mag.weak q10 _ q414 q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) (Classical.byContradiction q427) q430
     (Tropic.Mag.twoMark q10 q414)) :); have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 _ q12 _ q44 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) (@Tropic.X.G.lower q10 _ q21 (@XRTrop.val G _)
     (@Eq.refl Bool true) q430) q15 q440) _ (@Tropic.Mag.weak q10 _ q439 q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) (Classical.byContradiction q427) q430
     (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) :); have q444 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) _ _ q44 q94 q431 _ q443
     (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); have q446 := (Tropic.Step.cmp_link _ _ _ _ q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) :); have q466 := (Tropic.Mag.times _ _ _ _
     (@Tropic.Mag.weak q10 _ q439 q45 q24 _ q349 q42 _ (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _
     (Tropic.Mag.rootMark q10 q439)))) 2 :); have q472 := (fun (q438 : Tropic.Cmp q10 q45 q42 q41) => have q448 := (fun (q445 : Tropic.Good q10 false false q34) => Tropic.Step.cmp_link _ _ _ _ q438 q446
     (Tropic.Step.prod_right q10 q35 q34 q41 rfl q445) :); have q454 := (fun (q452 : Tropic.Good q10 false false q35) => Tropic.Step.cmp_link _ _ _ _ q438 q446 (Tropic.Step.prod_left q10 q35 q34 q41 rfl q452) :);
     have q455 := (Tropic.Step.prod_nz q10 q33 q35 q40 rfl q451 q454 :); have q459 := (Tropic.Mag.ofMul _ _ _ _ q456 _ _ q457 _ _ q458 (@Eq.refl (Hy ℝ) q40) q455 :); have q460 := (Tropic.Mag.ofUnit _ _ q439 _
     (Tropic.Mag.negUnit _ _ _ q459) :); have q461 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q460 :); have q463 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.strong q10 _ q439 q18 q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) q12 _ q44 q94 q431) _ (@Tropic.Mag.weak q10 _ q439 _ q40 _ q458 q12 _ q44 (@Tropic.X.G.upper q10 _ q40 (@XRTrop.val G q5)
     (@Eq.refl Bool true)) q455 q440) :); have q464 := (Tropic.Mag.plus _ _ _ _ q461 _ (Tropic.Mag.plus _ _ _ _ q462 _ q463) :); have q465 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _
     (@Tropic.Mag.ofMul q10 _ q35 _ q457 q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q41 _ (@Tropic.spot_intro q10 _ 30 q41 29 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q45 q42 q41 q438 q446))) _ (@Tropic.Mag.ofUnit q10 _ q439 _
     (@Tropic.Mag.ofMul q10 _ q33 _ q456 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q42 _ (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) rfl q446)) :); have q467 := (Tropic.Mag.plus _ _ _ _ q466 _
     (@Tropic.Mag.weak q10 _ q439 q45 q42 _ (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) q41 _ (@Tropic.spot_intro q10 _ 30 q41 29 rfl rfl) q438 q446 (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _
     (Tropic.Mag.rootMark q10 q439)))) :); have q468 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl)
     (Classical.byContradiction q427) q430 (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) _ q467 :); have q469 := (Tropic.Mag.plus _ _ _ _ q464 _
     (Tropic.Mag.plus _ _ _ _ q465 _ q468) :); have q470 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q448 _ q469 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :);
     have q471 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q442 q444) q470 :); (Tropic.Mag.finish _ _ q471 :) :); have q481 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q477 q472) q480 :);
     have q492 := (fun (q482 : Tropic.Cmp q10 q45 q42 q37) => have q485 := (fun (q483 : Tropic.Good q10 false false q34) => Tropic.Step.cmp_link _ _ _ _ q482 q446 (Tropic.Step.prod_right q10 q36 q34 q37 rfl q483) :);
     have q488 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 q45 q24 _ q349 q42 _ (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (@Tropic.Mag.leftMark q10 q439 q45 q18
     (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) _ (@Tropic.Mag.weak q10 _ q439 q45 q42 _ (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) q482 q446
     (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) :); have q489 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _ (@Tropic.Mag.ofMul q10 _ q36 _
     (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q45 q42 q37 q482 q446))) _ q488 :);
     have q490 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q485 _ (Tropic.Mag.plus _ _ _ _ q487 _ q489) (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :);
     have q491 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q442 q444) q490 :); (Tropic.Mag.finish _ _ q491 :) :); have q494 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q301 q492) q493 :);
     have q509 := (fun (q437 : ¬Tropic.Cmp q10 q45 q42 q25) => have q496 := (Tropic.X.D.small _ false _ false _ _ (@Tropic.X.NF.mul q10 q21 q20 q25 q238 _ _ rfl (Tropic.X.NF.atom q10 q21) (Tropic.X.NF.atom q10 q20) q357) q437 :);
     have q502 := (Tropic.X.D.plus _ _ _ _ _ _ q494 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q496 q495) q501 :); have q507 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q481 q502 q506)
     (@Tropic.X.NF.mul q10 q33 q21 q42 _ q238 q232 rfl (Tropic.X.NF.atom q10 q33) (Tropic.X.NF.atom q10 q21) q226) :); (Tropic.Step.cmp_link _ _ _ _ q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) q507 :) :);
     have q512 := (Tropic.Mag.weak _ _ _ _ _ _ q510 _ _ q511 (Classical.byContradiction q509) q446 (Tropic.Mag.twoMark q10 q414) :); have q513 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q414 q45 q24 _ q349 q42 _
     (@Tropic.spot_intro q10 _ 31 q42 29 rfl rfl) q409 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Mag.twoMark q10 q414)) _ q512 :); have q514 := (Tropic.Mag.plus _ _ _ _ q435 _ (Tropic.Mag.plus _ _ _ _ q436 _ q513) :);
     have q515 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) _ _ q44 q94 q431 _ q514 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); have q516 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q413 q421) q515 :); have q519 := (Tropic.Mag.ofUnit _ _ q414 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofMul q10 _ q33 _ q456 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q42 _ q510 rfl q446)) :);
     have q520 := (Tropic.Mag.plus _ _ _ _ q519 _ (@Tropic.Mag.ofUnit q10 _ q414 _ (@Tropic.Mag.ofMul q10 _ q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q20 _ q82 q25 _ q511 rfl
     (@Tropic.Step.prod_nz q10 q21 q20 q25 rfl q430 q81))) :); have q521 := (Tropic.Mag.plus _ _ _ _ q520 _ (@Tropic.Mag.plus q10 _ q414 _ (@Tropic.Mag.weak q10 _ q414 q45 q24 _ q349 q38 _ q350 q243 (Tropic.Step.cmp_link _ _ _ _ q99 q15)
     (Tropic.Mag.twoMark q10 q414)) _ q512) :); have q522 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q517 _ q518) _ q521 :); have q523 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) _ _ q44 q257 q260 _ q522 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q516 q523) :) :);
     have q526 := (Tropic.X.D.small _ false _ false _ _ (@Tropic.X.NF.mul q10 q33 q21 q42 _ q238 q232 rfl (Tropic.X.NF.atom q10 q33) (Tropic.X.NF.atom q10 q21) q226) q525 :); have q553 := (fun (q392 : ¬Tropic.Cmp q10 q45 q24 q39) =>
     have q527 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q361 q392) q367 :); have q535 := (Tropic.X.D.plus _ _ _ _ _ _ q408 (Tropic.X.D.plus _ _ _ _ _ _ q526 q527 q528) q534 :);
     (Tropic.Step.cmp_link _ _ _ _ q99 q15 (Tropic.X.D.doneNeg _ _ _ _ _ q535 q550 q551) :) :); have q554 := (Tropic.Mag.weak _ _ _ _ _ _ q349 _ _ q380 (Classical.byContradiction q553) (Tropic.Step.cmp_link _ _ _ _ q99 q15) q263 :);
     have q555 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q20 _ q82 q39 _ q380 (@Eq.refl (Hy ℝ) q39) (@Tropic.Step.prod_nz q10 q36 q20 q39 (@Eq.refl
     (Hy ℝ) q39) q260 q81))) _ q554 :); have q556 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q20 _ q82 _ _ q83 (Tropic.Step.cost_lb q10 q20) q81 q263) _ q555 :); have q560 := (fun (q388 : Tropic.Cmp q10 q45 q18 q11) =>
     have q389 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q26 _ q262 q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) (Tropic.Step.cost_ub _ _ q387) q109 q263) _ q246) _
     (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q11 _ q120 _ _ q64 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q67) q263) _ (@Tropic.Mag.weak q10 _ _ q45 q18 _
     (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) q11 _ q120 q388 (@Tropic.Step.cmp_link q10 q45 q26 q18 (Tropic.Step.cost_ub _ _ q387) q109) q263)) :); have q390 := (Tropic.Mag.forceMark _ _ _ _ _ q262 _ q389
     (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); have q391 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ q349 q99 q15 q390 :); have q557 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q391 _ q267) _ q556 :);
     have q558 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) _ _ q44 q257 q260 _ q557 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); have q559 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q249 q254) q558 :); (Tropic.Mag.finish _ _ q559 :) :); have q561 := (Tropic.X.D.small q10 false q18 false q11 q187 (Tropic.X.NF.atom q10 q11) q560 :); have q565 := (fun
     (q244 : ¬Tropic.Cmp q10 q45 q18 q19) => have q562 := (Tropic.X.D.plus _ _ _ _ _ _ q561 (@Tropic.X.D.negate q10 _ q18 q190 _ (@Tropic.X.D.small q10 _ q18 _ q19 q190 q194 q244) q198) q200 :); have q563 := (Tropic.X.D.donePos _ _ _ _ q562
     (Tropic.X.NF.atom q10 q18) :); (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q387) q109 q563 :) :); have q566 := (Tropic.Step.cmp_link _ q45 _ _ (Tropic.Step.cost_ub _ _ q387) q109 :);
     have q567 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q565) q566 :); have q568 := (Tropic.Mag.plus _ _ _ _ q207 _ (@Tropic.Mag.plus q10 _ q46 _ (@Tropic.Mag.weak q10 _ q46 q45 q26 _ q262 q18 _
     (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) (Tropic.Step.cost_ub _ _ q387) q109 (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46))) _ (@Tropic.Mag.weak q10 _ q46 q45 q18 _
     (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) q19 _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) (Classical.byContradiction q565) q566 (@Tropic.Mag.leftMark q10 q46 q45 _ (Tropic.Mag.rootMark q10 q46)))) :);
     have q569 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) _ _ q44 q75 q567 _ q568 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q51 q569) :) :); have q581 := (fun (q96 : ¬Tropic.Cmp q10 q45 q24 q42) => have q574 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q572 q96) q573 :);
     have q577 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q242 q571) q574 q576 :); have q579 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q220 q222) q577 q578 :);
     (Tropic.Step.cmp_link _ _ _ _ q99 q15 (Tropic.X.D.donePos _ _ _ _ q579 q550) :) :); have q585 := (fun (q95 : ¬Tropic.Cmp q10 q45 q21 q22) => have q582 := (Tropic.X.D.small q10 false q21 false q22 q238 q423 q95 :);
     have q583 := (Tropic.X.D.donePos _ _ _ _ q582 (Tropic.X.NF.atom q10 q21) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q581) (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q33 q21 q42 rfl q583) :) :);
     have q588 := (fun (q586 : Tropic.Good q10 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q581) (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q33 q21 q42 rfl q586) :);
     have q589 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q585) q588 :); have q592 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 _ q12 _ q44 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl)
     (@Tropic.X.G.lower q10 _ q21 (@XRTrop.val G _) (@Eq.refl Bool true) q588) q15 q440) _ (@Tropic.Mag.weak q10 _ q439 q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl)
     (Classical.byContradiction q585) q588 (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) :); have q593 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) _ _ q44 q94 q589 _ q592 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); have q599 := (fun (q597 : Tropic.Good q10 false false q33) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q581) (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_left q10 q33 q21 q42 rfl q597) :); have q615 := (fun (q591 : Tropic.Cmp q10 q45 q24 q41) => have q596 := (fun
     (q594 : Tropic.Good q10 false false q34) => Tropic.Step.cmp_link _ _ _ _ q591 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_right q10 q35 q34 q41 rfl q594) :); have q602 := (fun (q600 : Tropic.Good q10 false false q35) =>
     Tropic.Step.cmp_link _ _ _ _ q591 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_left q10 q35 q34 q41 rfl q600) :); have q603 := (Tropic.Step.prod_nz q10 q33 q35 q40 rfl q599 q602 :);
     have q604 := (Tropic.Mag.ofMul _ _ _ _ q456 _ _ q457 _ _ q458 rfl q603 :); have q605 := (Tropic.Mag.ofUnit _ _ q439 _ (Tropic.Mag.negUnit _ _ _ q604) :); have q606 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _
     (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q605 :); have q607 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q10 _ q439 q18 q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) q12 _ q44 q94 q589) _
     (@Tropic.Mag.weak q10 _ q439 _ q40 _ q458 q12 _ q44 (@Tropic.X.G.upper q10 _ q40 (@XRTrop.val G q5) (@Eq.refl Bool true)) q603 q440) :); have q608 := (Tropic.Mag.plus _ _ _ _ q606 _ (Tropic.Mag.plus _ _ _ _ q462 _ q607) :);
     have q609 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q439 _ (@Tropic.Mag.ofMul q10 _ q35 _ q457 q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q41 _ (@Tropic.spot_intro q10 _ 30 q41 29 (@Eq.refl (Hy ℝ) q41) rfl)
     (@Eq.refl (Hy ℝ) q41) (@Tropic.Step.cmp_link q10 q45 q24 q41 q591 (Tropic.Step.cmp_link _ _ _ _ q99 q15)))) _ (@Tropic.Mag.ofUnit q10 _ q439 _ (@Tropic.Mag.ofMul q10 _ q33 _ q456 q21 _
     (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q42 _ q510 rfl (@Tropic.Step.cmp_link q10 q45 q24 q42 (Classical.byContradiction q581) (Tropic.Step.cmp_link _ _ _ _ q99 q15)))) :); have q610 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q10 _ q439 q45 q24 _ q349 q42 _ q510 (Classical.byContradiction q581) (Tropic.Step.cmp_link _ _ _ _ q99 q15) (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _
     (Tropic.Mag.rootMark q10 q439)))) _ (@Tropic.Mag.weak q10 _ q439 q45 q24 _ q349 q41 _ (@Tropic.spot_intro q10 _ 30 q41 29 (@Eq.refl (Hy ℝ) q41) rfl) q591 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (@Tropic.Mag.leftMark q10 q439 q45 q18
     (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) :); have q611 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q439 q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _
     (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) (Classical.byContradiction q585) q588 (@Tropic.Mag.leftMark q10 q439 q45 q18 (@Tropic.Mag.leftMark q10 q439 _ _ (Tropic.Mag.rootMark q10 q439)))) _ q610 :);
     have q612 := (Tropic.Mag.plus _ _ _ _ q608 _ (Tropic.Mag.plus _ _ _ _ q609 _ q611) :); have q613 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q596 _ q612 (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q614 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q442 q593) q613 :); (Tropic.Mag.finish _ _ q614 :) :); have q616 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q477 q615) q480 :); have q631 := (fun (q617 : Tropic.Cmp q10 q45 q24 q37) => have q621 := (fun (q619 : Tropic.Good q10 false false q36) => Tropic.Step.cmp_link _ _ _ _ q617
     (Tropic.Step.cmp_link _ _ _ _ q99 q15) (Tropic.Step.prod_left q10 q36 q34 q37 rfl q619) :); have q622 := (Tropic.Mag.strong _ _ q46 _ _ _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) _ _ q44 q257 q621 :);
     have q623 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q46 _ (@Tropic.Mag.negUnit q10 _ _ (@Tropic.Mag.ofOne q10 _ _ q44))) _ q622 :); have q624 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ q46 _
     (@Tropic.Mag.ofMul q10 _ q36 _ (@Tropic.spot_intro q10 _ 22 q36 29 rfl rfl) q34 _ (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q45 q24 q37 q617
     (Tropic.Step.cmp_link _ _ _ _ q99 q15)))) _ (@Tropic.Mag.weak q10 _ q46 q45 q24 _ q349 q37 _ (@Tropic.spot_intro q10 _ 23 q37 29 rfl rfl) q617 (Tropic.Step.cmp_link _ _ _ _ q99 q15) (@Tropic.Mag.leftMark q10 q46 q45 _
     (Tropic.Mag.rootMark q10 q46))) :); have q625 := (Tropic.Mag.plus _ _ _ _ q623 _ (Tropic.Mag.plus _ _ _ _ q400 _ q624) :); have q628 := (fun (q618 : ¬Tropic.Good q10 false false q34) => have q626 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q10 _ 21 q34 29 rfl rfl) _ _ q44 q337 q618 _ q625 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q626) :) :);
     have q629 := (Tropic.Step.prod_right q10 q36 q34 q37 rfl (Classical.byContradiction q628) :); (Tropic.Step.cmp_link _ _ _ _ q617 (Tropic.Step.cmp_link _ _ _ _ q99 q15) q629 :) :); have q632 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.small _ false _ true _ _ q301 q631) q493 :); have q636 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q242 q571) q635 :); have q637 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q219 q211) q636 q405 :); have q640 := (fun (q590 : ¬Tropic.Cmp q10 q45 q24 q25) => have q633 := (Tropic.X.D.small _ false _ false _ _ (@Tropic.X.NF.mul q10 q21 q20 q25 q238 _ _ rfl
     (Tropic.X.NF.atom q10 q21) (Tropic.X.NF.atom q10 q20) q357) q590 :); have q634 := (Tropic.X.D.plus _ _ _ _ _ _ q632 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q633 q495) q501 :); have q638 := (Tropic.X.D.plus _ _ _ _ _ _ q637
     (Tropic.X.D.plus _ _ _ _ _ _ q616 q634 q506) q532 :); (Tropic.Step.cmp_link _ _ _ _ q99 q15 (Tropic.X.D.doneNeg _ _ _ _ _ q638 q550 q551) :) :); have q641 := (Tropic.Mag.weak _ _ _ _ _ _ q349 _ _ q511 (Classical.byContradiction q640)
     (Tropic.Step.cmp_link _ _ _ _ q99 q15) q85 :); have q642 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q22 _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl)
     (Classical.byContradiction q585) q588 q85) _ q641 :); have q643 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofMul q10 _ q21 _ (@Tropic.spot_intro q10 _ 11 q21 29 rfl rfl) q20 _ q82 q25 _ q511 rfl
     (@Tropic.Step.prod_nz q10 q21 q20 q25 rfl q588 q81))) _ q642 :); have q644 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.weak q10 _ _ q18 q12 _ q44 q24 _ q349 q99 q15 (@Tropic.Mag.rightMark q10 _ q45 q18
     (Tropic.Mag.leftMark _ _ _ _ q84))) _ q87) _ q643 :); have q645 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 9 q22 29 rfl rfl) _ _ q44 q94 q589 _ q644 (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :);
     have q650 := (fun (q78 : Tropic.Promo q10 true q11 q18) => have q646 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ _ q45 q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl) q26 _ q262 (@Tropic.Step.cost_lb q10 q18)
     (@Tropic.Step.cmp_link q10 q45 q11 q18 (@Tropic.Step.promo_cmp q10 q11 q18 _ q78) (Tropic.Step.cmp_z _ _ _ _ q67)) q85) _ (@Tropic.Mag.weak q10 _ _ q45 q11 _ q120 q18 _ (@Tropic.spot_intro q10 _ 14 q18 29 rfl rfl)
     (@Tropic.Step.promo_cmp q10 q11 q18 _ q78) (Tropic.Step.cmp_z _ _ _ _ q67) q85) :); have q647 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ q44)) _
     (@Tropic.Mag.marked q10 _ _ q18 _ q262 (@Tropic.Mag.rightMark q10 _ q45 q18 (Tropic.Mag.leftMark _ _ _ _ q84)))) _ q646 :); have q648 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q120 q67 q15 _ q647 (@Tropic.checked q10 _ _ 29 rfl
     (@Eq.refl Bool true)) :); have q649 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q645) q648 :); (Tropic.Mag.finish _ _ q649 :) :); have q651 := (Tropic.X.D.lack q10 q11 true q18 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q10) (⟨1, 0, 0⟩) q189) (Tropic.X.NF.atom q10 q18) q650 :); have q660 := (fun (q76 : ¬Tropic.Promo q10 true q11 q19) => have q653 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q194 q76) q198 :);
     have q656 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q651 q652) q653 q655 :); have q658 := (Tropic.X.D.doneNeg _ _ _ _ _ q656 (Tropic.X.NF.atom q10 q11) q657 :); (@Iff.mp (0 < q11) (¬Tropic.Good q10 true true q11)
     (Tropic.Op.ltNot q10 q77 q11) (@And.left _ _ (@Q_large _)) q658 :) :); have q661 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q660) :); have q662 := (Tropic.Step.cmp_link _ q45 _ _ q661
     (Tropic.Step.cmp_z _ _ _ _ q67) :); have q663 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) _ _ q44 q75 q662 _ (@Tropic.Mag.plus q10 _ q46 _
     (@Tropic.Mag.strong q10 _ q46 q20 q12 _ q44 q11 _ q120 q67 q15) _ (@Tropic.Mag.weak q10 _ q46 q45 q11 _ q120 q19 _ (@Tropic.spot_intro q10 _ 2 q19 29 rfl rfl) q661 (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.leftMark q10 q46 q45 _
     (Tropic.Mag.rootMark q10 q46)))) (@Tropic.checked q10 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q663) :)
   exact Classical.byContradiction q665)

theorem cal_one (d : Deck E) : d.bay.Cal (E.const 1 (NSA.Scale.mod_one G)) := by
  let f : Curve G := ⟨fun _ => 1,fun _ _ _ => le_rfl,by intros; (set_option backward.isDefEq.respectTransparency false in
                                                                 rename_i qi1 _ _
                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                 let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                 let q4 := Tropic.Step.one q3
                                                                 let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                                                 let q7 := Q 510000000
                                                                 have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _
                                                                   (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                                                                 have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                                                                 have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                                                   (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G)) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                                                 exact Classical.byContradiction q12),by exact fun I => plot_fun fun J r x a => legal_auto 1 J⟩
  have : E.const (m := by (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                 let q4 := Tropic.Step.one q3
                 let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                 let q7 := Q 510000000
                 have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                 have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                 have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                   (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                 exact Classical.byContradiction q12)) 1 = (0:E.Ray).bend f := by
    (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), Obj.const (E.V w) (OfNat.ofNat (nat_lit 1)) (Classical.byContradiction fun (h : ¬Scale.Mod G (OfNat.ofNat (nat_lit 1))) => (fun
       (h : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }))
       (h_1 : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) =>
       Tropic.Mag.finish { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G)
       (Tropic.Mag.forceOut { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v G)
       (Scale.v G) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0)))
       (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                   Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (nat_lit 0)
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (nat_lit 3) (Eq.refl
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl (nat_lit 3)))
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0)))
       (Tropic.spot_intro { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                   Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (nat_lit 0)
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) (nat_lit 3) (Eq.refl
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })) (Eq.refl (nat_lit 3))) h h_1 Tropic.Pack.zero
       (Tropic.Mag.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                 Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Scale.v G))
       (Tropic.checked { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } { base := nat_lit 3, env := fun (h : ℕ) =>
                                                                                                                                Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } } (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 3) (nat_lit 0))))) Tropic.Pack.zero) (nat_lit 3) (Eq.refl (nat_lit 3)) (Eq.refl true)))) h
       (Tropic.Step.cmp_link { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Scale.v G) (Q (OfNat.ofNat (nat_lit 510000000)))
       (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy }) tall ((fun
       (h : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } true true (Q (OfNat.ofNat (nat_lit 510000000))))
       (h_1 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } false false (Q (OfNat.ofNat (nat_lit 510000000)))) => h
       (Tropic.Step.of_zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Q (OfNat.ofNat (nat_lit 510000000))) true h_1))
       ((Tropic.Op.ltNot { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy } (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := instIsStrictOrderedRingHy })
       (Q (OfNat.ofNat (nat_lit 510000000)))).mp (Q_large (OfNat.ofNat (nat_lit 510000000))).left)))) = Obj.Flag.rescore (OfNat.ofNat (nat_lit 0)) f.run f.mono f.mod f.legal from (by
        rename_i qi1
        set_option backward.isDefEq.respectTransparency false in
        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
        let q4 := Tropic.Step.one q3
        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
        let q7 := Q 510000000
        have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
        have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
        have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
          (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
        have q13 := Classical.byContradiction q12
        have q14 := @id (∀ (w : NSA.Obj.El E.Ω), (const E 1 q13).val w = (Ray.bend 0 f).val w) q0
        exact Ray.pilot_eq _ _ q14)); intro w
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 1 = f.run 0 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
        let q4 := Tropic.Step.one q3
        let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
        let q7 := Q 510000000
        have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
        have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
        have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
          (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
        have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q16 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) 1 2 7 rfl rfl
        have q17 := Tropic.spot_intro q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) 0 q4 7 rfl rfl
        have q18 := Tropic.Lin.rscale _ _ _ _ q16 _ _ q17 _ _ (Tropic.Op.castRow q3 2)
        have q19 := Tropic.Lin.ofZero q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q18)
        have q21 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q3 2)
        have q23 := fun (q15 : ¬Tropic.Cmp q3 (Tropic.Step.two q3) 2 q4) => have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q15) 2 :);
          (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q3 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q20) 0 (@Tropic.checked q3 _ _ 7 rfl rfl) q21 :)
        have q25 := Tropic.checked q3 ({ base := 7, env := Tropic.fork q3 0 (fun h => q4) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
        have q27 := fun (q14 : ¬Scale.Mod G 2) => have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17 (Classical.byContradiction q23) (Tropic.Step.cmp_z q3 (Scale.v G) 2 q4 q14) (Tropic.Mag.twoMark q3 (Scale.v G)) :);
          have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q16 q14 q10 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
        have q28 := Classical.byContradiction q27
        let q29 := (const E 2 q28).val w
        have q30 := @Obj.Stage.Eval.const _ κ C (E.V w) q29 q29 (Obj.stageOf q29 q29) _ (Classical.byContradiction q12)
        have q31 := Obj.Stage.Eval.eq_iff q30 (@Obj.Stage.Eval.rescore G κ C _ q29 q29 _ _ _ (@Obj.Stage.Eval.zero G κ C _ q29 q29 _) _ (@Curve.mono G f) (@Curve.mod G f) (@Curve.legal G f))
        exact Obj.Stage.finish _ (Obj.Stage.Two.goal q31) q0)); intros; rfl
  rw [this]
  apply Bay.Cal.bendZ _ .zero .zero
  unfold f; intro; dsimp; intros; (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Tropic.Step.one q3
                                   let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                   let q7 := Q 509000000
                                   have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _))
                                     (Tropic.Step.of_zero q3 q7 true q6)
                                   have q10 := Tropic.Step.cmp_link q3 (Scale.v polish) q7 q4 (@And.right _ _ (@QS_cmp _)) q9
                                   have q12 := fun (q1 : ¬Grow (Scale.R.val (peak G)) 1 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _
                                     (Tropic.Mag.zero q3 q5 (Scale.R.val (peak G))) (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                                   exact Classical.byContradiction q12)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
