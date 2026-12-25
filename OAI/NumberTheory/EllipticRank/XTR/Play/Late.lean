-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Pay
public import OAI.NumberTheory.EllipticRank.XTR.Play.Watch
public import OAI.NumberTheory.EllipticRank.XTR.Play.Dance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain
namespace Deck

/-- Program deck ready for CLT (active exchangeability supplied separately):
variance stabilized in addition to tails, tiny mean and binary sums. -/
structure Late (d : Deck E) (f : Fuel) : Prop where
  plays : d.Plays
  melt : d.Melt
  mild (u s) : (d.X u s).Mild (dGoal G)
  tail (u s) : burn (d.X u s) clip ≺ₐ[dGoal G] 1
  mean (s) : d.M live s ≈ᵣ[jGoal G] 0
  vane : d.Vane live plus ≈ᵣ[aim G] f.constant E

set_option maxHeartbeats 4000000 in
theorem Band.inside {d : Deck E} (b : d.Band) :
    (Deck.slice b.slice).Vane spare plus ≈ᵣ[aim G] b.fuel.constant _ := by
  let S := b.slice.tray.lab
  let R : S.Ray := b.slice.tray.see (d.raw plus)
  have m : G.Mod (divisor.val*b.j - b.fuel.val) := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
                                                       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                       have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 507000000) (Q 509000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                                                       have q6 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) (Tropic.Step.one q4) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
                                                       have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => divisor.val * hintCast b.j - b.fuel.val }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                       have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => divisor.val * hintCast b.j - b.fuel.val }) 1
                                                         (divisor.val * hintCast b.j - b.fuel.val) 5 rfl rfl
                                                       have q10 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) fun h => divisor.val * hintCast b.j - b.fuel.val }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 5 1))))) 5 rfl rfl
                                                       have q12 := fun (q1 : ¬Scale.Mod G (divisor.val * hintCast b.j - b.fuel.val)) => have q9 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q7 (@Iff.mp _ _ (@Iff.refl _)
                                                         (@narrow G qi1 κ C E d b)) (@Tropic.Step.cmp_z q4 _ _ _ q1) :); have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q9 q10 :); (Tropic.Mag.finish _ _ q11 :)
                                                       exact Classical.byContradiction q12)
  change divisor.on R ≈ᵣ[aim G] b.fuel.constant S
  have dist : (divisor.on R).d2 (b.fuel.constant S) ≤
      G.res' (divisor.val*b.j - b.fuel.val) m ^ 2 := by
    unfold Fuel.constant; (suffices q0 : ∀ (w : NSA.Obj.El S.Ω), Obj.Flag.d (Obj.Flag.rescore (R.val w) (curve divisor G).run (curve divisor G).mono (curve divisor G).mod (curve divisor G).legal) (Obj.const (S.V w) b.fuel.val
                             (Fuel.constant._proof_1 b.fuel)) ^ 2 ≤ Scale.res' G (divisor.val * hintCast b.j - b.fuel.val) m ^ 2 * Obj.dim (S.V w) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              have q1 := @Fuel.constant._proof_1 _ qi1 b.fuel
                              have q2 := @id (∀ (w : NSA.Obj.El S.Ω), Obj.Flag.d ((on divisor R).val w) ((const S b.fuel.val q1).val w) ^ 2 ≤ Scale.res' G (divisor.val * hintCast b.j - b.fuel.val) m ^ 2 * Obj.dim (S.V w) :) q0
                              exact Stat.le (@Ray.stat_d2 G κ C S _ _) (@stat_const G κ C S _) q2)); intro w
    have h : (R w).Within b.i b.j := b.slice.within w
    (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → hintCast b.i ≤ x ∧ x ≤ hintCast b.j → ((curve divisor G).run x - b.fuel.val) ^ 2 ≤ (divisor.val * hintCast b.j - b.fuel.val) ^ 2 * 1 from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q1 := R.val w
        have q2 := @Obj.Stage.Eval.x G κ C (S.V w) q1 q1 (Obj.stageOf q1 q1)
        have q3 := Obj.Stage.Eval.rescore q2 _ (@Curve.mono G (curve divisor G)) (@Curve.mod G (curve divisor G)) (@Curve.legal G (curve divisor G))
        have q4 := @Obj.Stage.Eval.const _ κ C (S.V w) q1 q1 (Obj.stageOf q1 q1) _ (@Fuel.constant._proof_1 _ qi1 b.fuel)
        have q5 := @Obj.Stage.dim G κ C (S.V w) q1 q1 (Obj.stageOf q1 q1)
        have q6 := Obj.Stage.Scalar.pow (@Obj.Stage.scalar_rep G _ m) 2
        have q7 := Obj.Stage.le (Obj.Stage.Eval.d q3 q4) (Obj.Stage.Val.mul_l q5 q6)
        have q8 := Obj.Stage.usingHyp _ q7 (@Obj.Stage.Two.hyp G κ C _ q1 q1 _ _ _ (@Obj.Stage.Eval.within_iff G κ C _ q1 q1 _ q1 _ q2 _ _)) h
        exact Obj.Stage.finish _ q8 q0))
    rintro x _ _ _ ⟨lo,hi⟩
    change (divisor.val*x - b.fuel.val)^2 ≤ _; (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 _ _ _
                                                let q2 := fixed ℝ
                                                let q3 := divisor.val
                                                let q4 := q3 * x
                                                let q5 := b.fuel.val
                                                let q6 := q4 - q5
                                                let q7 := q6 ^ 2
                                                let q8 : (Hy ℝ) := hintCast b.j
                                                let q9 := q3 * q8
                                                let q10 := q9 - q5
                                                let q11 := q10 ^ 2
                                                let q12 := q11 * 1
                                                have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                let q15 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                                                have q17 := fun (q13 : Tropic.Good q15 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q15 true true q5) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q5) (@And.left _ _ (@fuel_spec _))
                                                  (Tropic.Step.of_zero q15 q5 true q13)
                                                let q19 := Tropic.Op.sub q15 q6 q10
                                                let q21 := Tropic.Op.sub q15 q7 q12
                                                let q22 := Tropic.Op.add q15 q6 q10
                                                let q23 := Tropic.Op.mul q15 q19 q22
                                                let q24 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q25 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24
                                                have q26 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q25
                                                have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                                                let q28 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)))
                                                let q29 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) q24
                                                let q30 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q29
                                                have q31 := Tropic.X.NF.mul q15 q3 x q4 q28 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q24) q30 (@Eq.refl (NSA.Obj.El q2) q4) (Tropic.X.NF.atom q15 q3)
                                                  (Tropic.X.NF.atom q15 x) q27
                                                let q32 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q5 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q33 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q34 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30
                                                have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q33 q34
                                                have q36 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q4 q5) q31 (Tropic.X.NF.atom q15 q5) q35
                                                let q37 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q38 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37
                                                have q39 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q38
                                                have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                                                let q41 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) q37
                                                let q42 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q41
                                                have q43 := Tropic.X.NF.mul q15 q3 q8 q9 q28 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q37) q42 (@Eq.refl (NSA.Obj.El q2) q9) (Tropic.X.NF.atom q15 q3)
                                                  (Tropic.X.NF.atom q15 q8) q40
                                                have q44 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q42
                                                have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q33 q44
                                                have q46 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q9 q5) q43 (Tropic.X.NF.atom q15 q5) q45
                                                have q47 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q48 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q32
                                                have q49 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48
                                                have q50 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q47 q49
                                                have q51 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 q30
                                                have q52 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q50 q51
                                                have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q6 q10) q36 q46 q52
                                                have q54 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                let q55 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q32
                                                have q56 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q55 q42
                                                have q57 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q54 q56
                                                have q58 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q55 q42) q30
                                                have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q57 q58
                                                have q60 := Tropic.X.NF.add _ _ _ q22 _ _ _ (@Eq.refl (NSA.Obj.El q2) q22) q36 q46 q59
                                                have q61 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37
                                                have q62 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q5 _ _ _ 1 q61
                                                have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q62
                                                have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) q63 (@Eq.refl Bool true)
                                                have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q66 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q8 _ _ _ 1 1 q65
                                                have q67 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 1 q66
                                                have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
                                                let q69 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q5 (nat_lit 1) q37)
                                                let q70 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q69
                                                let q71 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q8 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)))
                                                let q72 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q71
                                                have q73 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q70 q72
                                                have q74 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q64 q68 q73
                                                have q75 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q61
                                                have q76 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 1 q75
                                                have q77 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 (@Eq.refl Bool true)
                                                let q78 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q37)
                                                have q79 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 q70) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                  (⟨0, 1, 0⟩) q78)
                                                have q80 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q74 q77 q79
                                                have q81 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32
                                                have q82 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q81
                                                have q83 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q82
                                                have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q83 rfl
                                                have q85 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) x _ _ _ 1 q38
                                                have q86 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 1 q85
                                                have q87 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 (@Eq.refl Bool true)
                                                let q88 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) x (nat_lit 1) q32)
                                                let q89 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q88
                                                let q90 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q78
                                                have q91 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 q90
                                                have q92 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q84 q87 q91
                                                have q93 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) x _ _ _ 1 1 q65
                                                have q94 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 1 q93
                                                have q95 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                                let q96 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 2) (@Cash.Proof.pre (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15) x (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))))
                                                have q97 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 q90) q96
                                                have q98 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q92 q95 q97
                                                have q99 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q70 q96
                                                let q100 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q70 q96
                                                have q101 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 q100
                                                have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q99 q101
                                                have q103 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q104 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89
                                                have q105 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q89 q90 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q78) (@Cash.Proof.z (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)) q89 q103 q104
                                                have q106 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 q100) q89
                                                have q107 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q102 q105 q106
                                                have q108 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q80 q98 q107
                                                have q110 := @Cash.Proof.preB _ (Tropic.X.NF.setup q15) q5 _ _ _ 1 1 q65
                                                have q111 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q110 rfl
                                                have q112 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32
                                                have q113 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) x _ _ _ 1 q112
                                                have q114 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q113
                                                have q115 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q114 rfl
                                                let q116 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)))
                                                let q117 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q88
                                                have q118 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q117
                                                have q119 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q111 q115 q118
                                                have q120 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q83 rfl
                                                have q121 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q117 q96
                                                have q122 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 q30 q30 q117 q96 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q96 q117) q120 q95 q121
                                                have q123 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q96
                                                have q124 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q88 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                let q125 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q96
                                                have q126 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q125 q89
                                                have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q123 q124 q126
                                                have q128 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q119 q122 q127
                                                let q129 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 q30
                                                have q130 := Tropic.X.NF.mul q15 q6 q6 q7 q129 q129 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q125 q89) (Tropic.Op.powTwo q15 q6) q36 q36 q128
                                                have q131 := Tropic.Op.flipMul q15 q11 (Tropic.Step.one q15) q12 rfl
                                                have q132 := Tropic.Op.scaleMul _ _ _ _ _ _ q131 (Tropic.Op.oneRow q15)
                                                have q133 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q5 _ _ _ 1 q38
                                                have q134 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q133
                                                have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q134 (@Eq.refl Bool true)
                                                let q136 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q69
                                                have q137 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q136
                                                have q138 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q111 q135 q137
                                                have q139 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q63 rfl
                                                have q140 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                let q141 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q71
                                                have q142 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q136 q141
                                                have q143 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q139 q140 q142
                                                have q144 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q141
                                                have q145 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q69 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                                let q146 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q141
                                                let q147 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q69
                                                have q148 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q146 q147
                                                have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q144 q145 q148
                                                have q150 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q138 q143 q149
                                                let q151 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q48 q42
                                                let q152 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q146 q147
                                                have q153 := Tropic.X.NF.mul q15 q10 q10 q11 q151 q151 q152 (Tropic.Op.powTwo q15 q10) q46 q46 q150
                                                have q154 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q5 (nat_lit 2) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)))
                                                have q155 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
                                                have q156 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q71
                                                have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 (@Eq.refl Bool true)
                                                have q158 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q141 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15))) q116 q141 q146 q155 q157 q144
                                                have q159 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q69
                                                have q160 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q159 (@Eq.refl Bool true)
                                                have q161 := @Cash.Proof.mulR (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q146 q147 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15))) q146 q147 q152 q158 q160 q148
                                                have q162 := Tropic.X.NF.scale q15 q11 q12 q152 q152 0 1 0 0 rfl q132 q153 q161
                                                have q163 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q164 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116
                                                have q165 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q116 q141 q72 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q116 q163 q164
                                                have q166 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q69 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q167 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q96
                                                have q168 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q70 q96 q147 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q96 q166 q167
                                                have q169 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 q100 q146 q147 q116 q96 q125 q165 q168 q123
                                                have q170 := @Cash.Proof.left0 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q72 q100) q89 q152 q125 (@Cash.Proof.node (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15) q125 q89) q169 q126
                                                have q171 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q7 q12) q130 q162 q170
                                                have q183 := fun (q181 : ¬Tropic.Good q15 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q15 true true q5) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q5) (@And.left _ _ (@fuel_spec _))
                                                  (Tropic.Step.sign_cover _ _ q181)
                                                let q184 : (Hy ℝ) := hintCast b.i
                                                let q185 := q3 * q184
                                                let q186 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q184 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q187 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q186
                                                have q188 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q3 _ _ _ 1 q187
                                                have q189 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
                                                let q190 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q3 (nat_lit 1) q186
                                                let q191 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q190
                                                have q192 := Tropic.X.NF.mul q15 q3 q184 q185 q28 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q186) q191 (@Eq.refl (NSA.Obj.El q2) q185) (Tropic.X.NF.atom q15 q3)
                                                  (Tropic.X.NF.atom q15 q184) q189
                                                have q193 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q194 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q32)
                                                have q195 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q193 q194
                                                have q196 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q5 q185) (Tropic.X.NF.atom q15 q5) q192 q195
                                                have q197 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q5 q185) (@center G qi1 κ C E d b))
                                                have q198 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q81 rfl
                                                have q199 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q190
                                                have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q199 (@Eq.refl Bool true)
                                                have q201 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q55 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q190)
                                                have q202 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q198 q200 q201
                                                have q203 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q196 q197) q202
                                                let q210 := Tropic.Op.sub q15 x q8
                                                let q211 := Tropic.Op.mul q15 q3 q210
                                                have q212 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q213 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q24)
                                                have q214 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q212 q213
                                                have q215 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 x q8) (Tropic.X.NF.atom q15 x) (Tropic.X.NF.atom q15 q8) q214
                                                have q216 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q39 rfl
                                                let q217 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q41
                                                have q218 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q30 q217
                                                have q219 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q27 q216 q218
                                                have q220 := Tropic.X.NF.mul _ q3 _ q211 _ _ _ (@Eq.refl (NSA.Obj.El q2) q211) (Tropic.X.NF.atom q15 q3) q215 q219
                                                have q221 := @Iff.mp _ (Tropic.Good q15 true true q210) (Tropic.Op.leSub q15 x q8) hi
                                                have q222 := Tropic.Step.prod_sign _ q3 _ q211 (@Eq.refl (NSA.Obj.El q2) q211) false _ (And.left (cost (pool * dry))) q221
                                                have q223 := Tropic.X.D.good q15 true q19 true q211 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q30) q220 q222
                                                have q224 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q225 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15))
                                                have q226 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q30 q42 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q29) (@Cash.Proof.z (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q47 q224 q225
                                                have q227 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q228 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q229 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q42 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q29) q217 q30 (@Cash.Proof.z (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q15)) q227 q228 q225
                                                have q230 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q223 q226) q53 q229
                                                have q235 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q32 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                have q236 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q235 q227 q225
                                                have q237 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q236 q224 q225
                                                let q238 := Tropic.Op.sub q15 q184 x
                                                let q239 := Tropic.Op.mul q15 q3 q238
                                                have q240 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q241 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q186)
                                                have q242 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q240 q241
                                                have q243 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q184 x) (Tropic.X.NF.atom q15 q184) (Tropic.X.NF.atom q15 x) q242
                                                have q244 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q26 rfl
                                                have q245 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q29) q191
                                                have q246 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q244 q189 q245
                                                have q247 := Tropic.X.NF.mul _ q3 _ q239 _ _ _ (@Eq.refl (NSA.Obj.El q2) q239) (Tropic.X.NF.atom q15 q3) q243 q246
                                                have q248 := @Iff.mp _ (Tropic.Good q15 true true q238) (Tropic.Op.leSub q15 q184 x) lo
                                                have q249 := Tropic.Step.prod_sign _ q3 _ q239 (@Eq.refl (NSA.Obj.El q2) q239) false _ (And.left (cost (pool * dry))) q248
                                                have q250 := Tropic.X.D.good q15 true q19 true q239 (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q191 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                  (⟨0, 1, 0⟩) q29)) q247 q249
                                                have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q199 rfl
                                                have q252 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q29
                                                have q253 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q252 (@Eq.refl Bool true)
                                                let q254 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q190
                                                have q255 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q254 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q29)
                                                have q256 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q251 q253 q255
                                                have q257 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q29 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q258 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q254
                                                let q259 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q254
                                                have q260 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q32) q259
                                                have q261 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q258 q260
                                                have q262 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15)
                                                  (⟨2, 0, 0⟩) q32) q259) q30
                                                have q263 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q261 q257 q262
                                                have q265 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q30
                                                have q266 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217
                                                have q267 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q190 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                have q268 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217
                                                have q269 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q15) q217 q254 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q190) (@Cash.Proof.z (NSA.Obj.El q2)
                                                  (Tropic.X.NF.setup q15)) q217 q267 q268
                                                have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q235 q269 q266
                                                have q271 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q270 q265
                                                let q273 := Tropic.Op.mul q15 q5 q19
                                                have q275 := Tropic.Step.prod_sign _ _ _ q273 rfl _ _ (Classical.byContradiction q183) q230
                                                have q277 := fun (q1 : ¬q7 ≤ q12) => have q174 := (fun (q20 : ¬Tropic.Cmp q15 (Tropic.Step.two q15) q21 q23) => have q109 := (Tropic.X.D.small _ false _ false _ _
                                                  (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q53 q60 q108) q20 :); have q172 := (Tropic.Step.of_zero _ _ true (Tropic.X.D.donePos _ _ _ _ q109 q171) :); have q173 := (@Iff.mpr _
                                                  (Tropic.Good q15 true true q21) (Tropic.Op.leSub q15 q7 q12) q172 :); (q1 q173 :) :); have q177 := (fun (q175 : Tropic.Good q15 false false q21) => have q176 := (@Iff.mpr _
                                                  (Tropic.Good q15 true true q21) (Tropic.Op.leSub q15 q7 q12) (Tropic.Step.of_zero _ _ true q175) :); (q1 q176 :) :); have q180 := (fun (q18 : Tropic.Good q15 false false q19) =>
                                                  have q178 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (NSA.Obj.El q2) q23) q18 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) q177 q178 :) :); have q207 := (fun
                                                  (q205 : ¬Tropic.Good q15 true false q21) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q15 q7 q12) (@Tropic.Step.sign_cover q15 q21 q205)) :); have q208 := (Tropic.X.D.good _ _ q23 _ _ _ q171
                                                  (Classical.byContradiction q207) :); have q209 := (Tropic.X.D.donePos _ _ _ _ q208 (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q53 q60 q108) :); have q233 := (fun
                                                  (q204 : Tropic.Good q15 true false q22) => have q231 := (Tropic.Step.sign_zero _ _ q209 (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q230 q204) :); (Tropic.Step.cmp_link _ _ _ _
                                                  (Classical.byContradiction q174) q177 q231 :) :); have q234 := (Tropic.X.D.good _ true q19 true _ _ q60 (Tropic.Step.sign_cover _ _ q233) :); have q264 := (Tropic.X.D.plus _ _ _ _ _ _
                                                  (Tropic.X.D.negate _ _ _ _ _ q234 q237) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q250 q256) q263 :); have q272 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q203 q264 q271) q53 :);
                                                  have q274 := (Tropic.Step.prod_sign _ _ _ q273 rfl _ _ (Classical.byContradiction q183) q272 :);
                                                  (Tropic.Step.prod_nz q15 q5 q19 q273 (@Eq.refl (NSA.Obj.El q2) q273) q17 q180 (Tropic.Step.sign_zero _ _ q274 q275) :)
                                                exact Classical.byContradiction q277)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v accuracy
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Tropic.Step.one q5
   have q7 := @Nat.le_of_ble_eq_true (Nat.succ 507000000) 509000000 rfl
   have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 507000000) (Q 509000000) q6) (@Iff.refl _) (Q_gap q7)
   have q9 := Tropic.Step.cmp_link q5 (Scale.v polish) (Q 509000000) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   have q10 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509000000) (Q 510000000) q6) (@Iff.refl _) (Q_gap q10)
   let q12 := Q 503000000
   have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q12) (Q 506000000)) (Q 507000000))
   have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
   have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
   let q16 := Scale.R.val (Scale.res G q2)
   let q17 := q2 - q16
   let q18 := Tropic.Step.cost q5 q2
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 := Tropic.Op.sub q5 2 q2
   let q21 := Tropic.Step.cost q5 q16
   let q22 := Scale.R.val (Ray.d2 (on divisor R) (Fuel.constant b.fuel S))
   let q23 := divisor.val * hintCast b.j - b.fuel.val
   let q24 := Scale.R.val (Scale.res G q23)
   let q25 := q23 - q24
   let q26 := divisor.val * hintCast b.j - b.fuel.val
   let q27 : (Tropic.Basis q5) := { base := 17, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q17) fun h => q6) (Tropic.fork q5 2 (fun h => q18) (Tropic.fork q5 3 (fun h => q2) fun h => q20)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Q 510000000) (Tropic.fork q5 6 (fun h => Q 506000000) fun h => Tropic.Step.cost q5 (Q 506000000))) (Tropic.fork q5 8 (fun h => Q 507000000)
                                      (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 507000000)) fun h => Q 509000000)))) (Tropic.fork q5 15 (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Step.cost q5 (Q 509000000)) fun h =>
     q12) (Tropic.fork q5 13 (fun h => q16) (Tropic.fork q5 14 (fun h => 2) fun h => q21))) (Tropic.fork q5 18 (Tropic.fork q5 16 (fun h => Tropic.Op.sub q5 q22 (Scale.R.val (Scale.res' G q23 m) ^ 2)) (Tropic.fork q5 17 (fun h =>
     Scale.R.val (Scale.res' G q23 m) ^ 2) fun h => q22)) (Tropic.fork q5 19 (fun h => q25) (Tropic.fork q5 20 (fun h => q24) fun h => q26)))) }
   have q28 := Tropic.spot_intro q5 q27 5 (Q 510000000) 17 rfl rfl
   have q29 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q11) q15
   have q30 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 5))))) 17 rfl rfl
   have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ q28 q11 q9 _ q29 q30
   let q33 := Tropic.Step.two q5
   have q36 := fun (q34 : Tropic.Good q5 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q5 true true q12) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q12) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q12 true q34)
   have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl)
   have q38 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q37)
   have q41 := fun (q39 : Tropic.Good q5 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q39)
   have q45 := @Iff.mp _ (¬Tropic.Cmp q5 q33 q12 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q46 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 12))))) 17 rfl rfl
   have q48 := fun (q32 : Tropic.Cmp q5 q33 q18 q6) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q32 q41 (Tropic.Mag.rootMark q5 q33) :);
     have q43 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q38 _ q42) (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q27 12 q12 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@And.right _ _ (@QS_cmp _)) q36 q43 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 12 q12 17 rfl rfl) q45 q9 _ q44 q46 :); (Tropic.Mag.finish _ _ q47 :)
   have q49 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509000000) (Scale.v G)) q12) (Q 506000000)) (Q 507000000))
   have q50 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q41 q49
   have q51 := Tropic.Mag.plus _ _ _ _ q50 _ (@Tropic.Mag.weak q5 q27 _ q12 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q33 q18 q2
     (Tropic.Step.cost_ub _ _ q48) q41) (@Tropic.Mag.rightMark q5 _ _ q12 q14))
   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 _ _ (@Tropic.Mag.negUnit q5 q27 _ (@Tropic.Mag.ofOne q5 q27 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl)))) _ q51
   have q53 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ q52 (@Tropic.checked q5 q27 _ 17 rfl rfl)
   have q54 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q53
   have q55 := Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.weak q5 q27 _ q33 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q18 _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) (@Tropic.Step.cost_lb q5 q2) (@Tropic.Step.cmp_link q5 q33 q18 q2
     (Tropic.Step.cost_ub _ _ q48) q41) q49)
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 _ _ (@Tropic.Mag.ofOne q5 q27 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl))) _ q55
   have q58 := Tropic.spot_intro q5 q27 6 (Q 506000000) 17 rfl rfl
   have q59 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 506000000 rfl
   have q60 := @Iff.mp _ (¬Tropic.Cmp q5 q12 (Q 506000000) q6) (@Iff.refl _) (Q_gap q59)
   have q61 := Tropic.Mag.weak _ _ _ q33 _ _ q58 _ _ (@Tropic.spot_intro q5 q27 7 _ 17 rfl rfl) (Tropic.Step.cost_lb q5 (Q 506000000)) (Tropic.Step.cmp_z _ _ _ _ q60) q49
   have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q27 _ _ _ (@Tropic.spot_intro q5 q27 7 _ 17 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13))) _ q61
   have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 _ _ q37) _ q62
   have q64 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) 17 rfl rfl
   have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ q58 q60 q9 _ q63 q64
   have q67 := Tropic.spot_intro q5 q27 8 (Q 507000000) 17 rfl rfl
   have q68 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 507000000 rfl
   have q69 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 506000000) (Q 507000000) q6) (@Iff.refl _) (Q_gap q68)
   have q70 := Tropic.Mag.weak _ _ _ q33 _ _ q67 _ _ (@Tropic.spot_intro q5 q27 9 _ 17 rfl rfl) (Tropic.Step.cost_lb q5 (Q 507000000)) (Tropic.Step.cmp_z _ _ _ _ q69) q49
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q27 _ _ _ (@Tropic.spot_intro q5 q27 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q13)) _ q70
   have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 _ _ q37) _ q71
   have q73 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))))) 17 rfl rfl
   have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ q67 q69 q9 _ q72 q73
   have q75 := Tropic.spot_intro q5 q27 10 (Q 509000000) 17 rfl rfl
   have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q27 _ _ q37) _ (@Tropic.Mag.plus q5 q27 _ _ (@Tropic.Mag.marked q5 q27 _ _ _ (@Tropic.spot_intro q5 q27 11 _ 17 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q14))) _ (@Tropic.Mag.weak q5 q27 _ q33 _ _ q75 _ _ (@Tropic.spot_intro q5 q27 11 _ 17 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8) q49))
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ q75 q8 q9 _ q76 (@Tropic.checked q5 q27 _ 17 rfl rfl)
   have q79 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q3 q9 _ q56
     (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q66 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q57) q65 :); have q78 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q66 q74) q77 :);
     (Tropic.Mag.finish _ _ q78 :)
   have q80 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q79)
   have q81 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q80
   have q83 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) (Tropic.Op.subRow q5 q2 q16)
   have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.rscale q5 q27 _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q27 q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q87 := fun (q85 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q85)
   have q88 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (Classical.byContradiction q87)
   have q89 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 1)) q88 2
   have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q84) _ q89
   have q95 := Tropic.Lin.ofZero _ _ false q24 _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 q25 _ (@Tropic.spot_intro q5 q27 19 q25 17 rfl rfl) q24 _ (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) q26 _
     (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) (@Tropic.Op.subRow q5 q26 q24)))
   have q100 := fun (q98 : ¬Tropic.Cmp q5 (Scale.v G) q26 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q27 q2 q2 q26 _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@narrow G qi1 κ C E d b)) (@Tropic.Step.cmp_z q5 _ q26 q6 q98) _ (@Tropic.Mag.strong q5 q27 q2 _ q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q26 _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) q98 q9)
     (@Tropic.checked q5 q27 _ 17 rfl rfl))
   have q101 := Tropic.Op.impApp _ _ (@Scale.res_approx G q23) (Classical.byContradiction q100)
   have q102 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q25) (@Iff.refl _) q101
   have q105 := Tropic.spot_intro q5 q27 16 (Tropic.Op.sub q5 q22 (Scale.R.val (Scale.res' G q23 m) ^ 2) :) 17 rfl rfl
   have q106 := @Iff.mp (q22 ≤ Scale.R.val (Scale.res' G q23 m ^ 2) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q22 (Scale.R.val (Scale.res' G q23 m) ^ 2)) :) (@Tropic.Op.leSub q5 q22 _) (@Iff.mp _ _ (@RTrop.le G _ _) dist)
   have q114 := @Ray.d2_nonneg G κ C S (on divisor R) (Fuel.constant b.fuel S)
   have q115 := @Iff.mp _ (Tropic.Good q5 true false q22) (@RTrop.le G _ _) q114
   have q122 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q37)
   have q126 := fun (q124 : Tropic.Good q5 false false q21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q124)
   have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.rscale q5 q27 _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _
     (@Tropic.Lin.rzNeg q5 q27 _ (@Tropic.Lin.radd q5 q27 q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q138 := fun (q132 : Tropic.Cmp q5 q33 q2 q6) => have q133 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q5 q27 q33 _ (@Tropic.Mag.weak q5 q27 q33 q33 q18 _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q2 _
     (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q41 (Tropic.Mag.rootMark q5 q33)) _ (@Tropic.Mag.weak q5 q27 q33 q33 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q6 _
     (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q132 (@Tropic.Step.cmp_link q5 q33 q18 q2 (Tropic.Step.cost_ub _ _ q48) q41) (Tropic.Mag.rootMark q5 q33))) :); have q134 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ q133 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q135 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q134 :); have q136 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q33 _ q37) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q48 q9 _ q136
     (@Tropic.checked q5 q27 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :)
   have q139 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q138
   have q140 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q139 2
   have q145 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q27 _ (@Tropic.Lin.rscale q5 q27 _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2)) _
     (@Tropic.Lin.radd q5 q27 q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 14 _ 17 rfl rfl) (@Tropic.Op.subRow q5 _ q2)))
   have q147 := @Iff.mp _ (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 2 q2) (Scale.two_le (QS 503000000))
   have q148 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q147
   have q151 := fun (q144 : ¬Tropic.Promo q5 true q6 q2) => have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q144 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q148 :); (Tropic.Lin.finish q5 q27 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) 1 (@Tropic.checked q5 q27 _ 17 rfl rfl) (Tropic.Step.pos_one q5) :)
   have q152 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q151)
   have q154 := fun (q130 : ¬Tropic.Cmp q5 q33 q2 q20) => have q141 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q130 :); have q142 := (Tropic.Lin.plus _ _ _ _ _ q140 (Tropic.Pack.spot
     (Nat.pow 17 4)) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q131) _ q142 :);
     (Tropic.Lin.finish q5 q27 true q2 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 17 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) 2) (Tropic.Pack.spot (Nat.pow 17 4)))) q143 0
        (@Tropic.checked q5 q27 _ 17 rfl rfl) q152 :)
   have q155 := Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.cost_ub _ _ q48) q41
   have q156 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q155
   have q181 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q37)
   have q205 := fun (q203 : Tropic.Good q5 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q154) q155 (Tropic.Step.sign_zero _ _ q203 q147)
   have q209 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl)
   have q211 := Tropic.checked q5 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
   have q213 := fun (q1 : ¬Ray.Near (aim G) (on divisor R) (Fuel.constant b.fuel S)) => have q112 := (fun (q111 : ¬Grow (aim G) 1 (Ray.d2 (on divisor R) (Fuel.constant b.fuel S))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q111) :);
     have q113 := (@Iff.mp _ (Tropic.Cmp q5 q16 q6 q22) (@RTrop.grow G _ _ _) (Classical.byContradiction q112) :); have q117 := (fun (q110 : Tropic.Good q5 true true q22) => Tropic.Step.cmp_link _ _ _ _ q113 q9
     (Tropic.Step.sign_zero _ _ q115 q110) :); have q119 := (fun (q104 : (¬Tropic.Cmp q5 q33 q22 (Scale.R.val (Scale.res' G q23 m) ^ 2) :)) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) q104 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16)))
     (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q105 q106) :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q27 _ q22 _ (@Tropic.Lin.radd q5 q27 _ _ (@Tropic.spot_intro q5 q27 16 _ 17 rfl rfl) _ _
     (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) q22 _ (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) (@Tropic.Op.subRow q5 q22 _))) _ q108 :); (Tropic.Lin.finish q5 q27 true q22 true (Tropic.Pack.spot (Nat.pow 17 18))
     (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))))) q109 0 (@Tropic.checked q5 q27 _ 17 rfl rfl) q117 :) :); have q121 := (fun
     (q103 : Tropic.Good q5 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q113 q9) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q5 q24 _ 1 rfl) q103) :); have q199 := (fun
     (q91 : Tropic.Promo q5 true q20 q16) => have q157 := (Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.promo_cmp _ _ _ _ q91) q156 :); have q158 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) (Tropic.Step.cost_lb q5 q16) q157 (Tropic.Mag.rootMark q5 q33) :); have q164 := (fun (q123 : Tropic.Cmp q5 q33 q21 q6) => have q127 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q123 q126 (Tropic.Mag.rootMark q5 q33) :); have q128 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) _
     (Tropic.Mag.plus _ _ _ _ q38 _ q127) (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q129 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) q128 :); have q159 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q129 _ q158) _ (@Tropic.Mag.plus q5 q27 q33 _ (@Tropic.Mag.weak q5 q27 q33 q33 q18 _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q41
     (Tropic.Mag.rootMark q5 q33)) _ (@Tropic.Mag.plus q5 q27 q33 _ (@Tropic.Mag.weak q5 q27 q33 q33 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) (Classical.byContradiction q154) q155
     (Tropic.Mag.rootMark q5 q33)) _ (@Tropic.Mag.weak q5 q27 q33 q33 q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q16 _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q91) q156
     (Tropic.Mag.rootMark q5 q33)))) :); have q160 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) _ q159 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q161 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q160 :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q37) _ q161 :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q48 q9 _ q162 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q163 :) :); have q165 := (Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) (Tropic.Step.cost_ub _ _ q164) q126 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@Scale.R.mod G (Scale.res G q2)) q157 (Tropic.Mag.rootMark q5 (Scale.v G)) :); have q167 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q165 _ q166) :);
     have q168 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) _ q167 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) q113 q9 q168 :); have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.ofUnit q5 q27 _ _ (@Tropic.Mag.ofPow q5 q27 q24 _ (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) _ _
     (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) 2 rfl q121)) :); have q175 := (fun (q97 : Tropic.Cmp q5 q33 q24 q25) => have q171 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q27 19 q25 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q102 (Tropic.Step.cmp_link _ _ _ _ q97 q121) :); have q172 := (Tropic.Mag.plus _ _ _ _ q171 _ (@Tropic.Mag.plus q5 q27 _ _ (@Tropic.Mag.weak q5 q27 _ q33 q22 _
     (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) (Classical.byContradiction q119) (Tropic.Step.cmp_link _ _ _ _ q113 q9) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.times q5 q27 _ _
     (@Tropic.Mag.weak q5 q27 _ q33 q24 _ (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) q25 _ (Tropic.spot_intro q5 q27 19 q25 17 rfl rfl) q97 q121 (Tropic.Mag.twoMark q5 (Scale.v G))) 2)) :); have q173 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q122 _ q170) _ q172 :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 19 q25 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q102
     (Tropic.Step.cmp_link _ _ _ _ q97 q121) _ q173 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q174 :) :); have q176 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q27 19 q25 17 rfl rfl) q175 :);
     have q179 := (fun (q94 : ¬Tropic.Cmp q5 q33 q24 q26) => have q96 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) q94 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 21))) q96 (Tropic.Pack.spot (Nat.pow 17 19)) q176 :); (Tropic.Lin.finish q5 q27 false q24 true (Tropic.Pack.spot (Nat.pow 17 20)) (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 19)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21)))
     (Tropic.Pack.spot (Nat.pow 17 19)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q177) 0 (@Tropic.checked q5 q27 _ 17 rfl rfl) q121 :) :); have q180 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q179) q121 :);
     have q186 := (Tropic.Mag.strong _ _ q2 _ _ _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@narrow G qi1 κ C E d b)) q180 :);
     have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q27 q2 q33 q22 _ (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) (Classical.byContradiction q119)
     (Tropic.Step.cmp_link _ _ _ _ q113 q9) (@Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.times q5 q27 q2 _ (@Tropic.Mag.weak q5 q27 q2 q33 q24 _ (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) q26 _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl)
     (Classical.byContradiction q179) q121 (@Tropic.Mag.twoMark q5 q2)) 2) :); have q190 := (fun (q93 : Tropic.Cmp q5 q33 q16 q2) => have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q27 q2 _ (@Tropic.Mag.weak q5 q27 q2 q33 q21 _
     (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) q16 _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) (Tropic.Step.cost_ub _ _ q164) q126 (@Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.marked q5 q27 q2 q2 _
     (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) (@Tropic.Mag.rootMark q5 q2))) _ (@Tropic.Mag.plus q5 q27 q2 _ (@Tropic.Mag.weak q5 q27 q2 q33 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q18 _
     (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) (@Tropic.Step.cost_lb q5 q2) q155 (@Tropic.Mag.twoMark q5 q2)) _ (@Tropic.Mag.weak q5 q27 q2 q33 q16 _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) q2 _
     (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q93 q157 (@Tropic.Mag.twoMark q5 q2))) :); have q183 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl) _ q182 (@Tropic.checked q5 q27 _ 17 rfl rfl) :);
     have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 18 q22 17 rfl rfl) q113 q9 q183 :); have q185 := (Tropic.Mag.plus _ _ _ _ q184 _ (@Tropic.Mag.ofUnit q5 q27 q2 _
     (@Tropic.Mag.ofPow q5 q27 q24 _ (Tropic.spot_intro q5 q27 20 q24 17 rfl rfl) _ _ (@Tropic.spot_intro q5 q27 17 _ 17 rfl rfl) 2 rfl q121)) :); have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q181 _ q185) _
     (Tropic.Mag.plus _ _ _ _ q186 _ q187) :); have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 21 q26 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@narrow G qi1 κ C E d b)) q180 _ q188 (@Tropic.checked q5 q27 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :) :); have q191 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q190 :);
     have q196 := (fun (q92 : ¬Tropic.Promo q5 false q16 q17) => have q192 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) q92 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q191 (Tropic.Pack.spot (Nat.pow 17 0)) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q27 _ q16 _ (@Tropic.Lin.rzNeg q5 q27 _ q83)) _ q193 :); (Tropic.Lin.finish q5 q27 true q16 true
     (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 0)))) q194 0 (@Tropic.checked q5 q27 _ 17 rfl rfl)
     (Tropic.Step.promo_sign _ _ _ _ q91) :) :); have q197 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196) :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) _ _
     (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q81 (Tropic.Step.cmp_link _ q33 _ _ q197 q157) _ (@Tropic.Mag.plus q5 q27 _ _ (@Tropic.Mag.plus q5 q27 _ _ q122 _ (@Tropic.Mag.scaleLB q5 q27 _ q16 _
     (Tropic.spot_intro q5 q27 15 q21 17 rfl rfl))) _ (@Tropic.Mag.plus q5 q27 _ _ q165 _ (@Tropic.Mag.weak q5 q27 _ q33 q16 _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) q17 _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) q197 q157
     (Tropic.Mag.twoMark q5 (Scale.v G))))) (@Tropic.checked q5 q27 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q27 13 q16 17 rfl rfl) q199 :); have q207 := (fun
     (q82 : ¬Tropic.Promo q5 true q20 q17) => have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) q82 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 13))) q200 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q201 :); (Tropic.Lin.finish q5 q27 true q20 false (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q202) 0 (@Tropic.checked q5 q27 _ 17 rfl rfl) q205 :) :); have q208 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q207) :);
     have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q122 _ q209) _ (@Tropic.Mag.plus q5 q27 _ _ (@Tropic.Mag.weak q5 q27 _ q33 q18 _ (Tropic.spot_intro q5 q27 2 q18 17 rfl rfl) q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl)
     (Tropic.Step.cost_ub _ _ q48) q41 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.plus q5 q27 _ _ (@Tropic.Mag.weak q5 q27 _ q33 q2 _ (Tropic.spot_intro q5 q27 3 q2 17 rfl rfl) q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl)
     (Classical.byContradiction q154) q155 (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q27 _ q33 q20 _ (Tropic.spot_intro q5 q27 4 q20 17 rfl rfl) q17 _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) q208 q156
     (Tropic.Mag.twoMark q5 (Scale.v G))))) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q27 0 q17 17 rfl rfl) _ _ (Tropic.spot_intro q5 q27 1 q6 17 rfl rfl) q81
     (Tropic.Step.cmp_link _ q33 _ _ q208 q156) _ q210 q211 :); (Tropic.Mag.finish _ _ q212 :)
   exact Classical.byContradiction q213)

variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {e : Deck D} {L : ℝˢ}

theorem Band.sent {d : Deck E} (b : d.Band) (k : (Deck.slice b.slice).Expense e L)
    (m : accuracy.Mod L) :
    e.Vane spare plus ≈ᵣ[aim H] b.fuel.constant D := by
  have h : ((e.Vane spare plus).d2 (b.fuel.constant D)).val ≤ₐ[polish.v]
      L * (((Deck.slice b.slice).Vane spare plus).d2 (b.fuel.constant _)).val :=
    k.center _ _ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 503000000
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
   let q8 := Scale.v accuracy
   let q9 := Tropic.Step.one q4
   have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@And.right _ _ (@QS_cmp _)) q7
   let q11 := Tropic.Step.two q4
   let q12 := Tropic.Step.cost q4 q8
   let q13 := Scale.R.val (Scale.res H q8)
   let q14 := Tropic.Step.cost q4 q13
   let q15 := Ray.d2 (Vane e spare plus) (Fuel.constant b.fuel D)
   let q16 := Scale.R.val q15
   have q17 := @slice _ qi1 κ C E d b
   let q18 := Scale.R.val (Ray.d2 (Vane (Deck.slice q17) spare plus) (Fuel.constant b.fuel (Tray.lab (Slice.tray q17))))
   let q19 := L * q18
   let q20 := Q 509000000
   let q21 := q8 - q13
   let q22 := Scale.R.val (Scale.res G q8)
   let q23 := q8 - q22
   have q24 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 5 q5 13 rfl rfl
   have q25 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 6 (Tropic.Step.cost q4 q5) 13 rfl rfl
   have q26 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 (Scale.v polish)) q5)
   have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
   have q28 := Tropic.Mag.weak _ _ _ q11 _ _ q24 _ _ q25 (Tropic.Step.cost_lb q4 q5) q7 q27
   have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ (@Tropic.spot_intro q4 _ 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q5 (@Tropic.Mag.rootMark q4 _))) _ q28
   have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q9 13 rfl rfl))) _ q29
   have q31 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 1 q9 13 rfl rfl
   have q32 := @Iff.mp _ (¬Tropic.Cmp q4 q11 q5 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q33 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
   have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q24 q32 q10 _ q30 q33
   let q37 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) q16
   let q47 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q48 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q47)
   have q49 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q47
   have q50 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) L _ _ _ 1 q49
   have q51 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
   have q52 := Tropic.X.NF.mul q4 L q18 q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q47) q48 (@Eq.refl (Hy ℝ) q19) (Tropic.X.NF.atom q4 L) (Tropic.X.NF.atom q4 q18) q51
   have q54 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 12 (Tropic.Step.cost q4 q20) 13 rfl rfl
   have q55 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q20) (Scale.v G))
   have q56 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q55)
   have q57 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509000000 rfl
   have q58 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q20 q9) (@Iff.refl _) (Q_gap q57)
   have q59 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 9 q20 13 rfl rfl
   have q60 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q20) (Scale.v G))
   have q61 := Tropic.Mag.weak _ _ _ q11 _ _ q59 _ _ q54 (Tropic.Step.cost_lb q4 q20) (Tropic.Step.cmp_z _ _ _ _ q58) q60
   have q62 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q54 q56) _ q61
   have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ q62
   have q64 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))))) 13 rfl rfl
   have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q59 q58 q10 _ q63 q64
   have q66 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q67 := @Iff.mp _ (¬Tropic.Cmp q4 q20 (Q 510000000) q9) (@Iff.refl _) (Q_gap q66)
   have q68 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl) _ _ q31 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q4 _ _ _ q55)
   have q69 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 10 (Q 510000000) 13 rfl rfl
   have q70 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) 13 rfl rfl
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q69 q67 q10 _ q68 q70
   have q73 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Scale.v G)) q20)
   have q74 := Tropic.Mag.marked _ _ _ _ _ q54 (Tropic.Mag.rightMark _ _ _ _ q73)
   have q75 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 (Scale.v G)) q20)
   have q76 := Tropic.Mag.weak _ _ _ q11 _ _ q59 _ _ q54 (Tropic.Step.cost_lb q4 q20) (Tropic.Step.cmp_z _ _ _ _ q58) q75
   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ (Tropic.Mag.plus _ _ _ _ q74 _ q76)
   have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q59 q58 q10 _ q77 q64
   have q82 := fun (q80 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q80)
   have q88 := fun (q79 : Tropic.Cmp q4 q11 q12 q9) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 13 rfl rfl) _ _ q31 q79 q82 (Tropic.Mag.rootMark q4 q11) :); have q84 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q83 :); have q85 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 13 rfl rfl) _ q84 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     have q86 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q31 (@And.right _ _ (@QS_cmp _)) q7 q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q24 q32 q10 _ q86 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
   have q89 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 0 q12 13 rfl rfl
   have q90 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                         (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9
     (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19) (Tropic.fork q4 16 (fun h =>
     Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 2 q8 13 rfl rfl
   have q91 := Tropic.Mag.weak _ _ _ q11 _ _ q89 _ _ q90 (Tropic.Step.cost_ub _ _ q88) q82 q75
   have q92 := Tropic.Mag.plus _ _ _ _ q91 _ (@Tropic.Mag.weak q4 _ _ q5 q8 _ q90 q9 _ q31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q4 q11 q12 q8 (Tropic.Step.cost_ub _ _ q88) q82) (@Tropic.Mag.leftMark q4 _ q5 _
     (@Tropic.Mag.leftMark q4 _ _ q20 q73)))
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q92
   have q94 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q12 13 rfl rfl) _ q93 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q95 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q89 q94) _ (@Tropic.Mag.weak q4 _ _ q11 q8 _ q90 q12 _ q89 (@Tropic.Step.cost_lb q4 q8) (@Tropic.Step.cmp_link q4 q11 q12 q8 (Tropic.Step.cost_ub _ _ q88) q82) q75)
   have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ q95
   have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q69 q67 q10 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q69 q9 _ q31 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q4 _ q5 _ (@Tropic.Mag.leftMark q4 _ _ q20 q73))) q70
   have q100 := fun (q72 : ¬Tropic.Cmp q4 (Scale.v G) q8 q9) => have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q4 _ 2 q8 13 rfl rfl) q72 q10 _ q96 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     have q99 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q97) q98 :); (Tropic.Mag.finish _ _ q99 :)
   have q101 := Tropic.Op.impApp _ _ (@Scale.res_approx G q8) (Classical.byContradiction q100)
   have q102 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q9 q23) (@Iff.refl _) q101
   have q106 := @Iff.mp _ (¬Tropic.Cmp q4 q11 (Q 510000000) q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q107 := Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ q31 (@tall _ qi2) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q4 _ q11 _ (@Tropic.Mag.rootMark q4 _))
   have q108 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q69 q106 q10 _ q107 q70
   have q110 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q11 q5) q20) (Scale.v H))
   have q111 := Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ q31 (@tall _ qi2) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.rightMark _ _ _ _ q110)
   have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q69 q106 q10 _ q111 q70
   have q113 := Tropic.Mag.weak _ _ _ q11 _ _ q59 _ _ q54 (Tropic.Step.cost_lb q4 q20) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.leftMark q4 _ q11 q5 (@Tropic.Mag.leftMark q4 _ _ q20 (@Tropic.Mag.leftMark q4 _ _ _ q110)))
   have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q20 _ q54 (@Tropic.Mag.rightMark q4 _ _ q20 (@Tropic.Mag.leftMark q4 _ _ _ q110))) _ q113
   have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ q114
   have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q59 q58 q10 _ q115 q64
   have q117 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q116) (@Tropic.Mag.forceOut q4 _ _ q20 q9 _ q31 _ _ q69 q67 q10 _ q111 q70)
   have q118 := Tropic.Mag.weak _ _ _ q11 _ _ q89 _ _ q90 (Tropic.Step.cost_ub _ _ q88) q82 (@Tropic.Mag.leftMark q4 _ q11 q5 (@Tropic.Mag.leftMark q4 _ _ q20 (@Tropic.Mag.leftMark q4 _ _ _ q110)))
   have q119 := Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.cost_ub _ _ q88) q82
   have q120 := Tropic.Mag.weak _ _ _ _ _ _ q90 _ _ q31 (@And.left _ _ (@QS_cmp _)) q119 (@Tropic.Mag.rightMark q4 _ q11 q5 (@Tropic.Mag.leftMark q4 _ _ q20 (@Tropic.Mag.leftMark q4 _ _ _ q110)))
   have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ (Tropic.Mag.plus _ _ _ _ q118 _ q120)
   have q122 := Tropic.Mag.forceMark _ _ _ _ _ q89 _ q121 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q123 := Tropic.Mag.weak _ _ _ q11 _ _ q90 _ _ q89 (Tropic.Step.cost_lb q4 q8) q119 (@Tropic.Mag.leftMark q4 _ q11 q5 (@Tropic.Mag.leftMark q4 _ _ q20 (@Tropic.Mag.leftMark q4 _ _ _ q110)))
   have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q89 q122) _ q123
   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q31)) _ q124
   have q128 := fun (q109 : ¬Tropic.Cmp q4 (Scale.v H) q8 q9) => have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q90 q109 q10 _ q125 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q126) :)
   have q129 := Tropic.Op.impApp _ _ (@Scale.res_approx H q8) (Classical.byContradiction q128)
   have q130 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q9 q21) (@Iff.refl _) q129
   have q131 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q11 (Scale.v H)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))
   have q132 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 q11 (Scale.v H)) _ _ q89
   have q133 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q11 (Scale.v H))
   have q134 := Tropic.Mag.weak _ _ _ q11 _ _ q89 _ _ q90 (Tropic.Step.cost_ub _ _ q88) q82 (Tropic.Mag.leftMark _ _ _ _ q133)
   have q139 := fun (q105 : Tropic.Cmp q4 q11 q8 q21) => have q135 := (Tropic.Mag.weak _ _ _ _ _ _ q90 _ _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) q105 q119 (Tropic.Mag.leftMark _ _ _ _ q133) :); have q136 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q131 _ q132) _ (Tropic.Mag.plus _ _ _ _ q134 _ q135) :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) _ _ q31 q130 (Tropic.Step.cmp_link _ _ _ _ q105 q119) _ q136
     (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q137) :)
   let q140 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q142 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q143 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q141 q142
   have q144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q8 q13) (Tropic.X.NF.atom q4 q8) (Tropic.X.NF.atom q4 q13) q143
   have q145 := Tropic.X.D.small q4 false q8 false q21 q140 q144 q139
   have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q147 q142
   have q151 := fun (q104 : ¬Tropic.Cmp q4 q11 q8 q13) => have q146 := (Tropic.X.D.small q4 false q8 false q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q13) q104 :); have q149 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q146 q145 q148) (Tropic.X.NF.atom q4 q8) :);
     (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.cost_ub _ _ q88) q82 q149 :)
   have q155 := fun (q153 : Tropic.Cmp q4 q22 q9 q18) => Iff.mp (@Iff.refl _) (@inside _ qi1 κ C E d b) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q153)
   have q162 := fun (q160 : Tropic.Good q4 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q160)
   have q178 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                          (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19)
     (Tropic.fork q4 16 (fun h => Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 3 q14 13 rfl rfl
   have q179 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                          (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19)
     (Tropic.fork q4 16 (fun h => Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 4 q13 13 rfl rfl
   have q184 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q20) (Scale.v G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))
   have q185 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q20) (Scale.v G)) _ _ q89
   have q189 := fun (q183 : Tropic.Cmp q4 q11 q8 q23) => have q186 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q184 _ q185) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q11 q12 _ q89 q8 _ q90
     (Tropic.Step.cost_ub _ _ q88) q82 q60) _ (@Tropic.Mag.weak q4 _ _ q11 q8 _ q90 q23 _ (@Tropic.spot_intro q4 _ 18 q23 13 rfl rfl) q183 q119 q60)) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 18 q23 13 rfl rfl) _ _ q31 q102 (Tropic.Step.cmp_link _ _ _ _ q183 q119) _ q186 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q188 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q71) q187 :);
     (Tropic.Mag.finish _ _ q188 :)
   let q190 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q192 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q191 q142
   have q193 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q8 q22) (Tropic.X.NF.atom q4 q8) (Tropic.X.NF.atom q4 q22) q192
   have q194 := Tropic.X.D.small q4 false q8 false q23 q190 q193 q189
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q196 q142
   have q200 := fun (q182 : ¬Tropic.Cmp q4 q11 q8 q22) => have q195 := (Tropic.X.D.small q4 false q8 false q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q22) q182 :); have q198 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q195 q194 q197) (Tropic.X.NF.atom q4 q8) :);
     (Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.cost_ub _ _ q88) q82 q198 :)
   have q201 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q200) q119
   have q202 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                          (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19)
     (Tropic.fork q4 16 (fun h => Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 17 q22 13 rfl rfl
   have q203 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q9) (Tropic.fork q4 2 (fun h => q8) fun h => q14)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                          (fun h => q13) fun h => q5) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q5) (Tropic.fork q4 7 (fun h => max (q16 - q19) 0) fun h => q16)))) (Tropic.fork q4 13 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => q20) fun h => Q 510000000) (Tropic.fork q4 11 (fun h => q21) (Tropic.fork q4 12 (fun h => Tropic.Step.cost q4 q20) fun h => q18))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => L) fun h => q19)
     (Tropic.fork q4 16 (fun h => Tropic.Step.cost q4 q22) (Tropic.fork q4 17 (fun h => q22) fun h => q23)))) }) 16 (Tropic.Step.cost q4 q22) 13 rfl rfl
   have q204 := Tropic.Mag.weak _ _ _ q11 _ _ q202 _ _ q203 (Tropic.Step.cost_lb q4 q22) q201 (Tropic.Mag.twoMark q4 q22)
   have q209 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q22 _ (@Tropic.Mag.marked q4 _ q22 q22 _ q203 (@Tropic.Mag.rootMark q4 q22)) _ q204) _ (@Tropic.Mag.plus q4 _ q22 _ (@Tropic.Mag.weak q4 _ q22 q11 q12 _ q89 q8 _ q90
     (Tropic.Step.cost_ub _ _ q88) q82 (Tropic.Mag.twoMark q4 q22)) _ (@Tropic.Mag.weak q4 _ q22 q11 q8 _ q90 q22 _ q202 (Classical.byContradiction q200) q119 (Tropic.Mag.twoMark q4 q22)))
   have q210 := Tropic.Mag.forceMark _ _ _ _ _ q89 _ q209 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q218 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q119
   have q223 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q224 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q141 q223 q224
   have q227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q228 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q229 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q227 q228
   have q230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q231 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q229 q230
   have q233 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q234 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q196 q233
   have q243 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q47) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q245 := Tropic.Op.subRow q4 (max (q16 - q19) 0) (q16 - q19)
   have q246 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q47) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q248 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q246 q247
   have q249 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q16 q19) (Tropic.X.NF.atom q4 q16) q52 q248
   have q250 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q16 - q19) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q251 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q243 q250
   have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q253 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q16 - q19) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q251 q252 q253
   have q255 := Tropic.X.NF.sub _ _ _ _ _ _ _ q245 (Tropic.X.NF.atom q4 (max (q16 - q19) 0)) q249 q254
   have q256 := Tropic.X.D.good _ true q16 false _ _ q255 (@Tropic.Op.maxX q4 _ _)
   have q258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q16 - q19) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q259 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q48
   have q260 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q16 - q19) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q261 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q260 q259
   have q262 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q48 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q263 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q261 q262
   have q265 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q266 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q246 q265
   have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q271 := Tropic.X.D.good q4 true q37 false q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (Tropic.X.NF.atom q4 q16) (@Iff.mp _ _ (@RTrop.le H _ q15) (@Ray.d2_nonneg H μ B D _ _))
   have q272 := Tropic.X.NF.sub q4 (Tropic.Step.zero q4) q16 q37 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (Tropic.Op.subRow q4 (Tropic.Step.zero q4) q16) rfl (Tropic.X.NF.atom q4 q16) q252
   have q285 := fun (q277 : Tropic.Cmp q4 q11 q14 q9) => have q278 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q11 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _
     (@Tropic.Mag.weak q4 _ q11 q11 q14 _ q178 q9 _ q31 q277 q162 (Tropic.Mag.rootMark q4 q11)) :); have q279 := (Tropic.Mag.forceMark _ _ _ _ _ q178 _ q278 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q280 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.marked _ _ _ _ _ q178 q279) _ (@Tropic.Mag.weak q4 _ q11 q11 q13 _ q179 q14 _ q178 (@Tropic.Step.cost_lb q4 q13) q218 (Tropic.Mag.rootMark q4 q11)) :); have q281 := (Tropic.Mag.plus _ _ _ _ q280 _
     (@Tropic.Mag.plus q4 _ q11 _ (@Tropic.Mag.weak q4 _ q11 q11 q12 _ q89 q8 _ q90 (Tropic.Step.cost_ub _ _ q88) q82 (Tropic.Mag.rootMark q4 q11)) _ (@Tropic.Mag.weak q4 _ q11 q11 q8 _ q90 q13 _ q179 (Classical.byContradiction q151) q119
     (Tropic.Mag.rootMark q4 q11))) :); have q282 := (Tropic.Mag.forceMark _ _ _ _ _ q89 _ q281 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q283 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q31 (@And.right _ _ (@QS_cmp _)) q7 q282 :);
     have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q24 q32 q10 _ q283 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q284 :)
   have q286 := Tropic.Mag.weak _ _ _ q11 _ _ q178 _ _ q179 (Tropic.Step.cost_ub _ _ q285) q162 q27
   have q287 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ q11 q12 _ q89 q8 _ q90 (Tropic.Step.cost_ub _ _ q88) q82 q27) _ (@Tropic.Mag.weak q4 _ _ q5 q8 _ q90 q9 _ q31 (@And.left _ _ (@QS_cmp _)) q119
     (@Tropic.Mag.rightMark q4 _ _ q5 q26))
   have q288 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q287
   have q289 := Tropic.Mag.forceMark _ _ _ _ _ q89 _ q288 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q290 := Tropic.Mag.plus _ _ _ _ q286 _ (Tropic.Mag.marked _ _ _ _ _ q89 q289)
   have q296 := fun (q292 : Tropic.Cmp q4 q11 q13 q21) => have q293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ _ _ q131 _ (@Tropic.Mag.scaleLB q4 _ _ q13 _ q178)) _ (@Tropic.Mag.plus q4 _ _ _
     (@Tropic.Mag.weak q4 _ _ q11 q14 _ q178 q13 _ q179 (Tropic.Step.cost_ub _ _ q285) q162 (Tropic.Mag.leftMark _ _ _ _ q133)) _ (@Tropic.Mag.weak q4 _ _ q11 q13 _ q179 q21 _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) q292 q218
     (Tropic.Mag.leftMark _ _ _ _ q133))) :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) _ _ q31 q130 (Tropic.Step.cmp_link _ _ _ _ q292 q218) _ q293 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q108 q294) :)
   have q297 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q144 q296) q225
   have q299 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q223 q228
   have q302 := fun (q291 : ¬Tropic.Cmp q4 q11 q13 q8) => have q298 := (Tropic.X.D.small q4 false q13 false q8 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q8 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q8) q291 :); have q300 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q298 q297 q299) (Tropic.X.NF.atom q4 q13) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q119 q300 :)
   have q303 := Tropic.Mag.weak _ _ _ _ _ _ q179 _ _ q90 (Classical.byContradiction q302) q218 q27
   have q304 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ q11 q8 _ q90 q12 _ q89 (Tropic.Step.cost_lb q4 q8) q119 q27) _ q303
   have q305 := Tropic.Mag.forceMark _ _ _ _ _ q178 _ (Tropic.Mag.plus _ _ _ _ q290 _ q304) (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q309 := Tropic.Mag.forceOut _ _ _ _ _ _ q31 _ _ q59 q58 q10 _ (@Tropic.Mag.weak q4 _ _ _ q20 _ q59 q9 _ q31 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q58) (@Tropic.Mag.rightMark q4 _ q11 _
     (Tropic.Mag.leftMark _ _ _ _ q26))) (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q311 := fun (q1 : ¬Ray.Near (aim H) (Vane e spare plus) (Fuel.constant b.fuel D)) => have q40 := (fun (q39 : ¬Grow (aim H) 1 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q41 := (@Iff.mp _ (Tropic.Cmp q4 q13 q9 q16)
     (@RTrop.grow H (aim H) 1 q15) (Classical.byContradiction q40) :); have q43 := (fun (q38 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) q16) => Tropic.Step.cmp_link _ _ _ _ q41 q10 (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q16) q38) :);
     have q44 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 q15) (Iff.mpr (@Iff.refl _) q43) :); have q46 := (fun (q36 : ¬Tropic.Cmp q4 (Scale.v H) q9 q37) => @Iff.mp _ (¬¬Grow (Scale.v H) 1 q37) (@Iff.refl _) q44 (@Iff.mpr _ _
     (@Iff.refl _) q36) :); have q242 := (fun (q53 : Tropic.Promo q4 true q16 q19) => have q158 := (fun (q156 : Tropic.Good q4 false false q18) => Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q53)
     (Tropic.Step.cmp_link _ _ _ _ q41 q10) (Tropic.Step.prod_right q4 L q18 q19 rfl q156) :); have q170 := (fun (q168 : Tropic.Good q4 false false L) => Tropic.Step.cmp_link _ q11 _ _ (Tropic.Step.promo_cmp _ _ _ _ q53)
     (Tropic.Step.cmp_link _ _ _ _ q41 q10) (Tropic.Step.prod_left q4 L q18 q19 rfl q168) :); have q177 := (fun (q159 : Tropic.Cmp q4 q11 q14 q9) => have q163 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 3 q14 13 rfl rfl) _ _ q31 q159 q162 (Tropic.Mag.twoMark q4 q22) :); have q164 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q163 :);
     have q165 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 q14 13 rfl rfl) _ q164 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q166 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _
     (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) q41 q10 q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q166 :);
     have q171 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q22 _ (@Tropic.Mag.marked q4 _ q22 q13 _ (@Tropic.spot_intro q4 _ 3 q14 13 rfl rfl) q165) _ (@Tropic.Mag.weak q4 _ q22 q11 q13 _
     (@Tropic.spot_intro q4 _ 4 q13 13 rfl rfl) q14 _ (@Tropic.spot_intro q4 _ 3 q14 13 rfl rfl) (@Tropic.Step.cost_lb q4 q13) (@Tropic.Step.cmp_link q4 q11 q8 q13 (Classical.byContradiction q151) q119) (Tropic.Mag.twoMark q4 q22))) _
     (@Tropic.Mag.plus q4 _ q22 _ (@Tropic.Mag.weak q4 _ q22 q11 q12 _ q89 q8 _ q90 (Tropic.Step.cost_ub _ _ q88) q82 (Tropic.Mag.twoMark q4 q22)) _ (@Tropic.Mag.weak q4 _ q22 q11 q8 _ q90 q13 _ (@Tropic.spot_intro q4 _ 4 q13 13 rfl rfl)
     (Classical.byContradiction q151) q119 (Tropic.Mag.twoMark q4 q22))) :); have q172 := (Tropic.Mag.forceMark _ _ _ _ _ q89 _ q171 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q173 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 14 L 13 rfl rfl) _ _ q31 m q170 q172 :); have q174 := (Tropic.Mag.plus _ _ _ _ q173 _ (@Tropic.Mag.weak q4 _ q22 q11 q16 _ (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 15 q19 13
     (@Eq.refl (Hy ℝ) q19) rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) (Tropic.Step.cmp_link _ _ _ _ q41 q10) (Tropic.Mag.twoMark q4 q22)) :); have q175 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.ofMul q4 _ L _
     (@Tropic.spot_intro q4 _ 14 L 13 rfl rfl) q18 _ (@Tropic.spot_intro q4 _ 13 q18 13 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 15 q19 13 (@Eq.refl (Hy ℝ) q19) rfl) (@Eq.refl (Hy ℝ) q19) (@Tropic.Step.cmp_link q4 q11 q16 q19
     (Tropic.Step.promo_cmp _ _ _ _ q53) (Tropic.Step.cmp_link _ _ _ _ q41 q10)))) _ q174 :); have q176 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 13 q18 13 rfl rfl) _ _ q31 q155 q158 _
     (Tropic.Mag.plus _ _ _ _ q167 _ q175) (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q176 :) :); have q180 := (Tropic.Mag.weak _ _ _ q11 _ _ q178 _ _ q179 (Tropic.Step.cost_ub _ _ q177) q162
     (Tropic.Mag.twoMark q4 q22) :); have q181 := (Tropic.Mag.plus _ _ _ _ q180 _ (@Tropic.Mag.marked q4 _ q22 q22 _ (@Tropic.spot_intro q4 _ 16 _ 13 rfl rfl) (@Tropic.Mag.rootMark q4 q22)) :); have q211 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 14 L 13 rfl rfl) _ _ q31 m q170 q210 :); have q212 := (Tropic.Mag.plus _ _ _ _ q211 _ (@Tropic.Mag.weak q4 _ q22 q11 q16 _ (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 15 q19 13
     (@Eq.refl (Hy ℝ) q19) rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) (Tropic.Step.cmp_link _ _ _ _ q41 q10) (Tropic.Mag.twoMark q4 q22)) :); have q213 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.ofMul q4 _ L _
     (@Tropic.spot_intro q4 _ 14 L 13 rfl rfl) q18 _ (@Tropic.spot_intro q4 _ 13 q18 13 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 15 q19 13 (@Eq.refl (Hy ℝ) q19) rfl) (@Eq.refl (Hy ℝ) q19) (@Tropic.Step.cmp_link q4 q11 q16 q19
     (Tropic.Step.promo_cmp _ _ _ _ q53) (Tropic.Step.cmp_link _ _ _ _ q41 q10)))) _ q212 :); have q215 := (fun (q152 : Tropic.Cmp q4 q11 q13 q22) => have q205 := (Tropic.Mag.plus _ _ _ _ q204 _
     (@Tropic.Mag.weak q4 _ q22 q11 q13 _ q179 q22 _ q202 q152 (@Tropic.Step.cmp_link q4 q11 q8 q13 (Classical.byContradiction q151) q119) (Tropic.Mag.twoMark q4 q22)) :); have q206 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q4 _ 3 q14 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q181 _ q205) (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q207 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) q41 q10 q206 :);
     have q208 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q22 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q31))) _ q207 :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 13 q18 13 rfl rfl) _ _ q31 q155 q158 _ (Tropic.Mag.plus _ _ _ _ q208 _ q213) (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q214 :) :); have q216 := (Tropic.X.D.small q4 false q13 false q22
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q22) q215 :); have q222 := (fun
     (q217 : Tropic.Cmp q4 q11 q13 q21) => have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ _ _ q131 _ (@Tropic.Mag.scaleLB q4 _ _ q13 _ q178)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q11 q14 _ q178 q13 _ q179
     (Tropic.Step.cost_ub _ _ q177) q162 (Tropic.Mag.leftMark _ _ _ _ q133)) _ (@Tropic.Mag.weak q4 _ _ q11 q13 _ q179 q21 _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) q217 q218 (Tropic.Mag.leftMark _ _ _ _ q133))) :);
     have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 11 q21 13 rfl rfl) _ _ q31 q130 (Tropic.Step.cmp_link _ _ _ _ q217 q218) _ q219 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q108 q220) :) :); have q226 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q144 q222) q225 :); have q237 := (fun (q103 : ¬Tropic.Cmp q4 q11 q13 q23) =>
     have q232 := (Tropic.X.D.plus _ _ _ _ _ _ q226 (Tropic.X.D.small _ false _ false _ _ q193 q103) q231 :); have q235 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q216 q232 q234) (Tropic.X.NF.atom q4 q13) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q151) q119 q235 :) :); have q238 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q237) q218 :); have q239 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q4 _ _ _ q184 _ (@Tropic.Mag.scaleLB q4 _ _ q13 _ q178)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q11 q14 _ q178 q13 _ q179 (Tropic.Step.cost_ub _ _ q177) q162 q60) _
     (@Tropic.Mag.weak q4 _ _ q11 q13 _ q179 q23 _ (@Tropic.spot_intro q4 _ 18 q23 13 rfl rfl) (Classical.byContradiction q237) q218 q60)) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 18 q23 13 rfl rfl) _ _ q31 q102 q238 _ q239 (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q241 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q71) q240 :); (Tropic.Mag.finish _ _ q241 :) :);
     have q244 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q16 true q19 q48 q52 q242) q243 :); have q275 := (fun (q35 : ¬Tropic.Cmp q4 q11 q16 (max (q16 - q19) 0)) => have q257 := (Tropic.X.D.small _ true _ true _ _
     (Tropic.X.NF.atom q4 (max (q16 - q19) 0)) q35 :); have q264 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q257 q258) q256 q263 :); have q267 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q244 q264 q266)
     (Tropic.X.NF.atom q4 q16) q252 :); have q268 := (Tropic.X.D.good q4 true q37 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q16) q267 :); have q270 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q268 q269) (@Tropic.X.NF.sub q4 _ q16 q37 _ _ _ (@Tropic.Op.subRow q4 _ q16) rfl
     (Tropic.X.NF.atom q4 q16) q252) :); have q273 := (Tropic.Step.sign_zero _ _ q270 (Tropic.X.D.doneNeg _ _ _ _ _ q271 q272 q269) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q10 q273 :) :);
     have q276 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q41 q10) :); have q306 := (Tropic.Mag.weak _ _ _ _ _ _ q31 _ _ (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) q41 q10 q305 :);
     have q307 := (Tropic.Mag.plus _ _ _ _ q306 _ (@Tropic.Mag.weak q4 _ _ q11 q16 _ (@Tropic.spot_intro q4 _ 8 q16 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) (Classical.byContradiction q275)
     (Tropic.Step.cmp_link _ _ _ _ q41 q10) q27) :); have q308 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) _ _ q31 (@Iff.mp _ _ (@Iff.refl _) h) q276 _ q307 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     have q310 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q308) q309 :); (Tropic.Mag.finish _ _ q310 :)
   exact Classical.byContradiction q311)

theorem Expense.melt {d : Deck E} (k : d.Expense e L) (n : L ≼ₐ[δ] 1)
    (u : d.Melt) : e.Melt := by
  intro b v h
  have dist : ((e.run b v plus N).d2 (e.Y (marks b v N) plus)).val ≤ₐ[polish.v]
      L * ((d.run b v plus N).d2 (d.Y (marks b v N) plus)).val :=
    k.distance _ _ _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Q 506000000
   let q6 := Scale.R.val (Scale.res H q5)
   let q7 := Tropic.Step.zero q4
   let q9 := q5 - q6
   have q10 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509000000 rfl
   let q11 := Tropic.Step.one q4
   have q12 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 509000000) q11) (@Iff.refl _) (Q_gap q10)
   have q13 := Tropic.Step.cmp_link q4 (Scale.v polish) (Q 509000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Tropic.Step.two q4
   let q15 := Q 503500000
   let q16 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q15) q5) (Q 509000000)
   let q17 := Tropic.Mag.join q4 q16 (Scale.v H)
   have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
   let q20 := Tropic.Step.cost q4 q6
   let q21 := Ray.d2 (run e b v plus N) (Y e (marks b v N) plus)
   let q22 := Scale.R.val q21
   let q23 := Scale.R.val (Ray.d2 (run d b v plus N) (Y d (marks b v N) plus))
   let q24 := L * q23
   let q25 := Scale.R.val (Scale.res G q5)
   let q26 := q5 - q25
   have q27 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 6 (Tropic.Step.cost q4 q15) 13 rfl rfl
   have q28 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rightMark _ _ _ _ q19)
   have q31 := fun (q29 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q4 true true q15) (Tropic.Op.ltNot q4 q7 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q15 true q29)
   have q32 := Tropic.Mag.weak _ _ _ q14 _ _ (@Tropic.spot_intro q4 _ 5 q15 13 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q4 q15) q31 (Tropic.Mag.leftMark _ _ _ _ q19)
   have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 4 q11 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q32)
   have q34 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 4 q11 13 rfl rfl
   have q35 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 5 q15 13 rfl rfl
   have q36 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q15 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q37 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q13 _ q33 q37
   have q39 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 506000000 rfl
   have q40 := @Iff.mp _ (¬Tropic.Cmp q4 q15 q5 q11) (@Iff.refl _) (Q_gap q39)
   have q41 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 3 q5 13 rfl rfl
   have q42 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 2 (Tropic.Step.cost q4 q5) 13 rfl rfl
   have q43 := Tropic.Mag.weak _ _ _ q14 _ _ q41 _ _ q42 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.leftMark _ _ _ _ q19)
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ q17 q5 _ (@Tropic.spot_intro q4 _ 2 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 q17 _ q5 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q43
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q17 _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ q44
   have q46 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
   have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q40 q13 _ q45 q46
   have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q17 _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ q17 _ (@Tropic.Mag.marked q4 _ q17 _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
     (@Tropic.Mag.rightMark q4 q17 _ _ q18)) _ (@Tropic.Mag.weak q4 _ q17 q14 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q12)
     (Tropic.Mag.leftMark _ _ _ _ q19)))
   have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) q12 q13 _ q48 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q50 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q47) q49
   have q51 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
   have q52 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509000000) (Q 510000000) q11) (@Iff.refl _) (Q_gap q51)
   have q53 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
   have q54 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 11 _ 13 rfl rfl) _ _ q34 (@tall _ qi2) (Tropic.Step.cmp_z _ _ _ _ q52) q53
   have q55 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                         (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 11 (Q 510000000) 13 rfl rfl
   have q56 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) 13 rfl rfl
   have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q55 q52 q13 _ q54 q56
   have q60 := fun (q58 : ¬Tropic.Cmp q4 (Scale.v H) q5 q11) => have q59 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q57) (@Tropic.Mag.forceOut q4 _ q17 _ q11 _ q34 q5 _ q41 q58 q13 _ q45 q46) :);
     (Tropic.Mag.finish _ _ q59 :)
   have q61 := Tropic.Op.impApp _ _ (@Scale.res_approx H q5) (Classical.byContradiction q60)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v H) q11 q9) (@Iff.refl _) q61
   have q66 := fun (q8 : Tropic.Promo q4 true q5 q9) => have q63 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q8) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 12 q9 13 rfl rfl) _ _ q34 q62 q63 _ (@Tropic.Mag.plus q4 _ q17 _ (@Tropic.Mag.strong q4 _ q17 q15 q11 _ q34 q5 _ q41 q40 q13) _ (@Tropic.Mag.weak q4 _ q17 q14 q5 _ q41 q9 _
     (@Tropic.spot_intro q4 _ 12 q9 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q8) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.leftMark _ _ _ _ q19))) (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q65 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q50 q57) q64 :); (Tropic.Mag.finish _ _ q65 :)
   let q67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q67
   let q69 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q70 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q68
   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q70
   have q73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q6) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q6) q72
   have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
   have q76 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q74 q71 q75
   have q77 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q5 true q9 q69 q73 q66) q76
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q67)
   have q81 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q80
   have q83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := fun (q2 : ¬Tropic.Promo q4 true q5 q6) => have q78 := (Tropic.X.D.lack q4 q5 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q6) q2 :); have q82 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q78 q79) q77 q81 :); have q84 := (Tropic.X.D.doneNeg _ _ _ _ _ q82 (Tropic.X.NF.atom q4 q5) q83 :);
     (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q7 q5) (@And.left _ _ (@Q_large _)) q84 :)
   have q88 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q15) q5) (Scale.v polish))
   have q89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q88)
   have q90 := Tropic.Mag.marked _ _ _ _ _ q27 (Tropic.Mag.rightMark _ _ _ _ q89)
   have q91 := Tropic.Mag.plus _ _ _ _ q90 _ (@Tropic.Mag.weak q4 _ _ q14 q15 _ q35 _ _ q27 (Tropic.Step.cost_lb q4 q15) q31 (@Tropic.Mag.leftMark q4 _ q14 q15 q89))
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ q91
   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q13 _ q92 q37
   have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ q42 (@Tropic.Mag.rightMark q4 _ _ q5 (Tropic.Mag.leftMark _ _ _ _ q88))) _
     (@Tropic.Mag.weak q4 _ _ q14 q5 _ q41 _ _ q42 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q4 _ q14 q15 q89)))
   have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q40 q13 _ q94 q46
   have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) q12 q13 _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) q11 _ q34 (@And.right _ _ (@QS_cmp _))
     (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q4 _ _ _ q88)) (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q97 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q95) q96
   let q100 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) q22
   let q110 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
   let q111 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q110)
   have q112 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q110
   have q113 := @Cash.Proof.preL _ (Tropic.X.NF.setup q4) L _ _ _ 1 q112
   have q114 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 rfl
   have q115 := Tropic.X.NF.mul q4 L q23 q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q110) q111 (@Eq.refl (Hy ℝ) q24) (Tropic.X.NF.atom q4 L) (Tropic.X.NF.atom q4 q23) q114
   have q117 := Tropic.Mag.weak _ _ _ q14 _ _ q35 _ _ q27 (Tropic.Step.cost_lb q4 q15) q31 (@Tropic.Mag.leftMark q4 _ q14 q25 (@Tropic.Mag.leftMark q4 _ _ q15 (@Tropic.Mag.rootMark q4 _)))
   have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q15 _ q27 (@Tropic.Mag.rightMark q4 _ _ q15 (@Tropic.Mag.rootMark q4 _))) _ q117
   have q119 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ q118
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q13 _ q119 q37
   have q123 := fun (q121 : Tropic.Cmp q4 q25 q11 q23) => Iff.mp (@Iff.refl _) (u b _ h) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q121)
   have q130 := fun (q128 : Tropic.Good q4 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q128)
   have q134 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5))
                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0))))
                                          (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h =>
     Tropic.Step.cost q4 q25))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 0 q20 13 rfl rfl
   have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ q14 q14 q6 _ (@Tropic.spot_intro q4 _ 1 q6 13 rfl rfl) q20 _ q134 (@Tropic.Step.cost_lb q4 q6) (@Tropic.Step.cmp_link q4 q14 q5 q6 (@Tropic.Step.promo_cmp q4 q5 q6 _
     (Classical.byContradiction q86)) (Tropic.Step.cmp_z _ _ _ _ q40)) (Tropic.Mag.rootMark q4 q14)) _ (@Tropic.Mag.weak q4 _ q14 q14 q5 _ q41 q6 _ (@Tropic.spot_intro q4 _ 1 q6 13 rfl rfl) (@Tropic.Step.promo_cmp q4 q5 q6 _
     (Classical.byContradiction q86)) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q4 q14))
   have q137 := @Iff.mp _ (¬Tropic.Cmp q4 q14 q5 q11) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q138 := Tropic.checked q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5)) (Tropic.fork q4 5
                                       (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0)))) (Tropic.fork q4 13
     (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h => Tropic.Step.cost q4 q25))) (Tropic.fork q4 15
     (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
   have q140 := fun (q127 : Tropic.Cmp q4 q14 q20 q11) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q20 13 rfl rfl) _ _ q34 q127 q130 (Tropic.Mag.rootMark q4 q14) :); have q132 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 _ q14 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q34))) _ q131 :); have q133 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q20 13 rfl rfl) _ q132
     (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q14 _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (Tropic.Mag.marked _ _ _ _ _ q134 q133) :);
     have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q137 q13 _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) q138 :); (Tropic.Mag.finish _ _ q139 :)
   have q141 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5))
                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0))))
                                          (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h =>
     Tropic.Step.cost q4 q25))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 1 q6 13 rfl rfl
   let q142 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q25) q15
   have q143 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q142)
   have q144 := Tropic.Mag.weak _ _ _ q14 _ _ q134 _ _ q141 (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.leftMark _ _ _ _ q143)
   have q145 := Tropic.Mag.plus _ _ _ _ q144 _ (@Tropic.Mag.marked q4 _ q142 q25 _ (@Tropic.spot_intro q4 _ 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 q142 q14 q25 q143))
   have q148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
   have q149 := Tropic.Step.cmp_link _ q14 _ _ q148 (Tropic.Step.cmp_z _ _ _ _ q40)
   have q151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q17 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q34))) _ (@Tropic.Mag.scaleLB q4 _ q17 q6 _ q134)
   have q155 := fun (q147 : Tropic.Promo q4 false q6 q9) => have q150 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q147) q149 :); have q152 := (Tropic.Mag.plus _ _ _ _ q151 _ (@Tropic.Mag.plus q4 _ q17 _
     (@Tropic.Mag.weak q4 _ q17 q14 q20 _ q134 q6 _ q141 (Tropic.Step.cost_ub _ _ q140) q130 (Tropic.Mag.leftMark _ _ _ _ q19)) _ (@Tropic.Mag.weak q4 _ q17 q14 q6 _ q141 q9 _ (@Tropic.spot_intro q4 _ 12 q9 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q147) q149 (Tropic.Mag.leftMark _ _ _ _ q19))) :); have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 12 q9 13 rfl rfl) _ _ q34 q62 q150 _ q152 (@Tropic.checked q4 _ _ 13 rfl rfl) :);
     have q154 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q57) q153 :); (Tropic.Mag.finish _ _ q154 :)
   have q157 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q16 (Scale.v G))
   have q158 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q157)
   have q159 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q158)
   have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q159) _ (@Tropic.Mag.weak q4 _ _ q14 q15 _ q35 _ _ q27 (Tropic.Step.cost_lb q4 q15) q31 (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q158)))
   have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ q160
   have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q13 _ q161 q37
   have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ q42 (@Tropic.Mag.rightMark q4 _ _ q5 q158)) _
     (@Tropic.Mag.weak q4 _ _ q14 q5 _ q41 _ _ q42 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q158))))
   have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q40 q13 _ q163 q46
   have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _
     (Tropic.Mag.leftMark _ _ _ _ q157))) _ (@Tropic.Mag.weak q4 _ _ q14 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q12)
     (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q158))))
   have q166 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) q12 q13 _ q165 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q167 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q164) q166
   have q168 := Tropic.Mag.joinOut _ _ _ _ q167 (@Tropic.Mag.forceOut q4 _ _ _ q11 _ q34 _ _ q55 q52 q13 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q55 q11 _ q34 (@tall G qi1) (Tropic.Step.cmp_z _ _ _ _ q52)
     (@Tropic.Mag.rightMark q4 _ q16 _ q157)) q56)
   have q170 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q14 q15) q5) (Scale.v G)) (Q 509000000))
   have q171 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q170)
   have q172 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q171)
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q27 q172) _ (@Tropic.Mag.weak q4 _ _ q14 q15 _ q35 _ _ q27 (Tropic.Step.cost_lb q4 q15) q31 (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q171)))
   have q174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ q173
   have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q35 q36 q13 _ q174 q37
   have q176 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ q5 _ q42 (@Tropic.Mag.rightMark q4 _ _ q5 q171)) _
     (@Tropic.Mag.weak q4 _ _ q14 q5 _ q41 _ _ q42 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q40) (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q171))))
   have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q40 q13 _ q176 q46
   have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl)
     (@Tropic.Mag.rightMark q4 _ _ _ q170)) _ (@Tropic.Mag.weak q4 _ _ q14 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 _ 13 rfl rfl) (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q12)
     (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q171))))
   have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 7 _ 13 rfl rfl) q12 q13 _ q178 (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q180 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q175 q177) q179
   have q183 := fun (q169 : ¬Tropic.Cmp q4 (Scale.v G) q5 q11) => have q181 := (Tropic.Mag.joinOut _ _ _ _ q180 (@Tropic.Mag.forceOut q4 _ _ _ q11 _ q34 q5 _ q41 q169 q13 _ q176 q46) :); have q182 := (Tropic.Mag.joinOut _ _ _ _ q181
     (@Tropic.Mag.forceOut q4 _ _ _ q11 _ q34 _ _ q55 q52 q13 _ (@Tropic.Mag.weak q4 _ _ _ _ _ q55 q11 _ q34 (@tall G qi1) (Tropic.Step.cmp_z _ _ _ _ q52) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q170))) q56) :);
     (Tropic.Mag.finish _ _ q182 :)
   have q184 := Tropic.Op.impApp _ _ (@Scale.res_approx G q5) (Classical.byContradiction q183)
   have q185 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) q11 q26) (@Iff.refl _) q184
   have q187 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 q16 (Scale.v G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q34))
   have q188 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 q16 (Scale.v G)) _ _ q134
   have q192 := fun (q156 : Tropic.Promo q4 true q6 q26) => have q186 := (Tropic.Step.cmp_link _ q14 _ _ (Tropic.Step.promo_cmp _ _ _ _ q156) q149 :); have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q187 _ q188) _
     (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q14 q20 _ q134 q6 _ q141 (Tropic.Step.cost_ub _ _ q140) q130 (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q158))) _ (@Tropic.Mag.weak q4 _ _ q14 q6 _ q141 q26 _
     (@Tropic.spot_intro q4 _ 18 q26 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q156) q149 (@Tropic.Mag.leftMark q4 _ q14 q15 (Tropic.Mag.leftMark _ _ _ _ q158)))) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 18 q26 13 rfl rfl) _ _ q34 q185 q186 _ q189 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q190) :)
   have q193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q194 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q193 q70
   have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q25) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q25) q194
   have q196 := Tropic.X.D.lack q4 q6 true q26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) q68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q4))))) q195 q192
   have q197 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q74 q193 q75
   have q198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))))
   have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q74 q198 q199
   have q201 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q73 q155) (Tropic.X.D.negate _ _ _ _ _ q196 q197) q200
   have q203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q204 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q193 q204
   have q209 := fun (q146 : ¬Tropic.Promo q4 true q6 q25) => have q202 := (Tropic.X.D.lack q4 q6 true q25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q25 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q25) q146 :); have q206 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q202 q203) q201 q205 :); have q207 := (Tropic.X.D.doneNeg _ _ _ _ _ q206
     (Tropic.X.NF.atom q4 q6) q71 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q86) q207 :)
   have q210 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q209)
   have q211 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5))
                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0))))
                                          (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h =>
     Tropic.Step.cost q4 q25))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 14 q25 13 rfl rfl
   have q212 := Tropic.spot_intro q4 ({ base := 13, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q20) fun h => q6) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 q5) fun h => q5))
                                          (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q11) fun h => q15) (Tropic.fork q4 6 (fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 7 (fun h => Q 509000000) fun h => max (q22 - q24) 0))))
                                          (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q22) fun h => Tropic.Step.cost q4 (Q 509000000)) (Tropic.fork q4 11 (fun h => Q 510000000) (Tropic.fork q4 12 (fun h => q9) fun h =>
     Tropic.Step.cost q4 q25))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => q25) fun h => q23) (Tropic.fork q4 16 (fun h => L) (Tropic.fork q4 17 (fun h => q24) fun h => q26)))) }) 13 (Tropic.Step.cost q4 q25) 13 rfl rfl
   have q213 := Tropic.Mag.weak _ _ _ q14 _ _ q211 _ _ q212 (Tropic.Step.cost_lb q4 q25) (Tropic.Step.cmp_link _ q14 _ _ q210 q149) (Tropic.Mag.leftMark _ _ _ _ q143)
   have q214 := Tropic.Mag.plus _ _ _ _ q213 _ (@Tropic.Mag.weak q4 _ q142 q14 q6 _ q141 q25 _ q211 q210 q149 (Tropic.Mag.leftMark _ _ _ _ q143))
   have q215 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q20 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q145 _ q214) (@Tropic.checked q4 _ _ 13 rfl rfl)
   have q225 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ q142 _ (@Tropic.Mag.ofUnit q4 _ q142 _ (@Tropic.Mag.ofOne q4 _ _ q34)) _ (@Tropic.Mag.marked q4 _ q142 q6 _ q134 q215)) _ (@Tropic.Mag.plus q4 _ q142 _
     (@Tropic.Mag.weak q4 _ q142 q14 q6 _ q141 q20 _ q134 (@Tropic.Step.cost_lb q4 q6) q149 (Tropic.Mag.leftMark _ _ _ _ q143)) _ (@Tropic.Mag.weak q4 _ q142 q14 q5 _ q41 q6 _ q141 q148 (Tropic.Step.cmp_z _ _ _ _ q40)
     (Tropic.Mag.leftMark _ _ _ _ q143)))
   have q226 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ q41 q40 q13 _ q225 q138
   have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q110) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q231 := Tropic.Op.subRow q4 (max (q22 - q24) 0) (q22 - q24)
   have q232 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) L (nat_lit 1) q110) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q233 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q234 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q232 q233
   have q235 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q22 q24) (Tropic.X.NF.atom q4 q22) q115 q234
   have q236 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q22 - q24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q237 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q229 q236
   have q238 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q22 - q24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4))))
   have q240 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q237 q238 q239
   have q241 := Tropic.X.NF.sub _ _ _ _ _ _ _ q231 (Tropic.X.NF.atom q4 (max (q22 - q24) 0)) q235 q240
   have q242 := Tropic.X.D.good _ true q22 false _ _ q241 (@Tropic.Op.maxX q4 _ q7)
   have q244 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q22 - q24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q245 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) q111
   have q246 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (max (q22 - q24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q247 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q246 q245
   have q248 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) q111 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q249 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q247 q248
   have q251 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q252 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q232 q251
   have q255 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q257 := Tropic.X.D.good q4 true q100 false q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     (Tropic.X.NF.atom q4 q22) (@Iff.mp _ _ (@RTrop.le H _ q21) (@Ray.d2_nonneg H μ B D _ _))
   have q258 := Tropic.X.NF.sub q4 q7 q22 q100 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.Op.subRow q4 q7 q22) rfl
     (Tropic.X.NF.atom q4 q22) q238
   have q271 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
   have q272 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q83 q271
   have q276 := fun (q1 : ¬Ray.Near (nGoal H) (run e b v plus N) (Y e (marks b v N) plus)) => have q103 := (fun (q102 : ¬Grow (nGoal H) 1 q21) => q1 (@Iff.mpr _ _ (@Iff.refl _) q102) :); have q104 := (@Iff.mp _ (Tropic.Cmp q4 q6 q11 q22)
     (@RTrop.grow H (nGoal H) 1 q21) (Classical.byContradiction q103) :); have q106 := (fun (q101 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) q22) => Tropic.Step.cmp_link _ _ _ _ q104 q13 (@Iff.mp _ _
     (@Tropic.Op.eqZero q4 q22) q101) :); have q107 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 q21) (Iff.mpr (@Iff.refl _) q106) :); have q109 := (fun (q99 : ¬Tropic.Cmp q4 (Scale.v H) q11 q100) => @Iff.mp _ (¬¬Grow (Scale.v H) 1 q100)
     (@Iff.refl _) q107 (@Iff.mpr _ _ (@Iff.refl _) q99) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 9 q22 13 rfl rfl) q104 q13 q215 :); have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
     (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q34))) _ q216 :); have q228 := (fun (q116 : Tropic.Promo q4 true q22 q24) => have q126 := (fun (q124 : Tropic.Good q4 false false q23) => Tropic.Step.cmp_link _ q14 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q104 q13) (Tropic.Step.prod_right q4 L q23 q24 rfl q124) :); have q220 := (fun (q218 : Tropic.Good q4 false false L) => Tropic.Step.cmp_link _ q14 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q104 q13) (Tropic.Step.prod_left q4 L q23 q24 rfl q218) :); have q221 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 16 L 13 rfl rfl) _ _ q34 n q220
     (@Tropic.Mag.rightMark q4 q142 _ q15 (Tropic.Mag.rootMark q4 q142)) :); have q222 := (Tropic.Mag.plus _ _ _ _ q221 _ (@Tropic.Mag.weak q4 _ q142 q14 q22 _ (@Tropic.spot_intro q4 _ 9 q22 13 rfl rfl) q24 _
     (@Tropic.spot_intro q4 _ 17 q24 13 (@Eq.refl (Hy ℝ) q24) rfl) (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q104 q13) (Tropic.Mag.leftMark _ _ _ _ q143)) :); have q223 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q4 _ q142 _ (@Tropic.Mag.ofMul q4 _ L _ (@Tropic.spot_intro q4 _ 16 L 13 rfl rfl) q23 _ (@Tropic.spot_intro q4 _ 15 q23 13 rfl rfl) q24 _ (@Tropic.spot_intro q4 _ 17 q24 13 (@Eq.refl (Hy ℝ) q24) rfl) (@Eq.refl
     (Hy ℝ) q24) (@Tropic.Step.cmp_link q4 q14 q22 q24 (Tropic.Step.promo_cmp _ _ _ _ q116) (Tropic.Step.cmp_link _ _ _ _ q104 q13)))) _ q222 :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q4 _ 15 q23 13 rfl rfl) _ _ q34 q123 q126 _ (Tropic.Mag.plus _ _ _ _ q217 _ q223) (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q227 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q224) q226 :);
     (Tropic.Mag.finish _ _ q227 :) :); have q230 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q4 q22 true q24 q111 q115 q228) q229 :); have q261 := (fun (q98 : ¬Tropic.Cmp q4 q14 q22 (max (q22 - q24) 0)) =>
     have q243 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q4 (max (q22 - q24) 0)) q98 :); have q250 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q243 q244) q242 q249 :);
     have q253 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q230 q250 q252) (Tropic.X.NF.atom q4 q22) q238 :); have q254 := (Tropic.X.D.good q4 true q100 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (Tropic.X.NF.atom q4 q22) q253 :); have q256 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q254 q255)
     (@Tropic.X.NF.sub q4 q7 q22 q100 _ _ _ (@Tropic.Op.subRow q4 q7 q22) rfl (Tropic.X.NF.atom q4 q22) q238) :); have q259 := (Tropic.Step.sign_zero _ _ q256 (Tropic.X.D.doneNeg _ _ _ _ _ q257 q258 q255) :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q109) q13 q259 :) :); have q262 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) (Tropic.Step.cmp_link _ _ _ _ q104 q13) :); have q269 := (fun (q87 : Tropic.Cmp q4 q14 q6 q5) =>
     have q263 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q14 q20 _ q134 q6 _ q141 (Tropic.Step.cost_ub _ _ q140) q130 (@Tropic.Mag.leftMark q4 _ q14 q15 q89)) _ (@Tropic.Mag.marked q4 _ _ q5 _ q42
     (@Tropic.Mag.rightMark q4 _ _ q5 (Tropic.Mag.leftMark _ _ _ _ q88)))) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q14 q5 _ q41 _ _ q42 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q40)
     (@Tropic.Mag.leftMark q4 _ q14 q15 q89)) _ (@Tropic.Mag.weak q4 _ _ q14 q6 _ q141 q5 _ q41 q87 q149 (@Tropic.Mag.leftMark q4 _ q14 q15 q89))) :); have q264 := (Tropic.Mag.forceMark _ _ _ _ _ q134 _ q263
     (@Tropic.checked q4 _ _ 13 rfl rfl) :); have q265 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q4 _ 9 q22 13 rfl rfl) q104 q13 q264 :); have q266 := (Tropic.Mag.plus _ _ _ _ q265 _ (@Tropic.Mag.weak q4 _ _ q14 q22 _
     (@Tropic.spot_intro q4 _ 9 q22 13 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 8 _ 13 rfl rfl) (Classical.byContradiction q261) (Tropic.Step.cmp_link _ _ _ _ q104 q13) (@Tropic.Mag.leftMark q4 _ q14 q15 q89)) :);
     have q267 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 8 _ 13 rfl rfl) _ _ q34 (@Iff.mp _ _ (@Iff.refl _) dist) q262 _ q266 (@Tropic.checked q4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q97 q267) :) :); have q270 := (Tropic.X.D.small q4 true q6 true q5 q68 (Tropic.X.NF.atom q4 q5) q269 :); have q273 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q270 q74)
     (Tropic.X.D.lack _ _ _ _ _ q73 q155) q272 :); have q274 := (Tropic.X.D.doneNeg _ _ _ _ _ q273 (Tropic.X.NF.atom q4 q6) q71 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q86) q274 :)
   exact Classical.byContradiction q276)

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

set_option maxHeartbeats 4000000 in
/-- Establish Late given final Plays and Expense at moderate accuracy
cost from sliced deck. Variance stabilization via Band and pre-slice
Vane comparison; overall cost moderate at δ. -/
theorem First.late {d : Deck (room Ω pos)}
    (h : d.First) (p : d.Plays) (ev : d.Even)
    (b : d.Band) (k : (Deck.slice b.slice).Expense e L) (m : accuracy.Mod L)
    (q : e.Plays) : e.Late b.fuel := by
  let cost := L * b.slice.tray.share⁻¹.val
  have n : cost ≼ₐ[δ] 1 := by unfold cost; (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qqi1 _ qqi2 qqi3 qqi4
                                            have qq2 := @Band.slice _ qqi1 κ C (room Ω pos) d b
                                            let qq3 := (Tray.share (Slice.tray qq2))⁻¹
                                            have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
                                            let qq7 := Q 503500000
                                            let qq8 := Tropic.Step.one qq6
                                            let qq10 := Q 503000000
                                            let qq11 := Tropic.Step.zero qq6
                                            have qq13 := fun (qq9 : Tropic.Good qq6 false false qq10) => @Iff.mp (0 < qq10) (¬Tropic.Good qq6 true true qq10) (Tropic.Op.ltNot qq6 qq11 qq10) (@And.left _ _ (@Q_large _))
                                              (Tropic.Step.of_zero qq6 qq10 true qq9)
                                            have qq14 := Tropic.Step.cmp_link qq6 (Scale.v accuracy) qq10 qq8 (@And.right _ _ (@QS_cmp _)) qq13
                                            let qq15 := Scale.R.val (Scale.res G δ)
                                            let qq16 := Tropic.Step.cost qq6 qq15
                                            let qq17 := Tropic.Step.cost qq6 (Scale.v accuracy)
                                            let qq18 := Scale.R.val (Tray.share (Slice.tray qq2))
                                            have qq19 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 7
                                              (Tropic.Step.cost qq6 qq7) 11 rfl rfl
                                            let qq20 := Tropic.Mag.join qq6 qq10 qq7
                                            have qq21 := Tropic.Mag.rootMark qq6 (Tropic.Mag.join qq6 qq20 (Scale.v G))
                                            have qq22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq21)
                                            have qq23 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
                                            have qq24 := @Iff.mp _ (¬Tropic.Cmp qq6 qq10 qq7 qq8) (@Iff.refl _) (Q_gap qq23)
                                            let qq25 := Tropic.Step.two qq6
                                            have qq26 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 6 qq7 11 rfl rfl
                                            have qq27 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 qq20 (Scale.v G))
                                            have qq28 := Tropic.Mag.weak _ _ _ qq25 _ _ qq26 _ _ qq19 (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq24) qq27
                                            have qq29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq19 qq22) _ qq28
                                            have qq30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ (@Tropic.spot_intro qq6 _ 1 qq8 11 rfl rfl))) _ qq29
                                            have qq31 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 1 qq8 11 rfl rfl
                                            have qq32 := Tropic.checked qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                 (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))))) 11 rfl rfl
                                            have qq33 := Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq26 qq24 qq14 _ qq30 qq32
                                            have qq34 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 qq20 (Scale.v G)) _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))
                                            have qq35 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 9 L 11 rfl rfl
                                            have qq36 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 10
                                              (qq18⁻¹) 11 rfl rfl
                                            have qq37 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 8
                                              (L * Scale.R.val qq3) 11 rfl rfl
                                            have qq47 := fun (qq45 : Tropic.Good qq6 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq45)
                                            have qq52 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 11 qq10 11 rfl rfl
                                            have qq53 := @Iff.mp _ (¬Tropic.Cmp qq6 qq25 qq10 qq8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                            have qq54 := Tropic.checked qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                 (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 11 11))))) 11 rfl rfl
                                            have qq56 := fun (qq44 : Tropic.Cmp qq6 qq25 qq17 qq8) => have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq6 _ 4 qq17 11 rfl rfl) _ _ qq31 qq44 qq47
                                              (Tropic.Mag.rootMark qq6 qq25) :); have qq49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq25 _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))) _ qq48 :);
                                              have qq50 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 4 qq17 11 rfl rfl) _ qq49 (@Tropic.checked qq6 _ _ 11 rfl rfl) :); have qq51 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (@Tropic.spot_intro qq6 _ 11 qq10 11 rfl rfl) _ _ qq31 (@And.right _ _ (@QS_cmp _)) qq13 qq50 :); have qq55 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq52 qq53 qq14 _ qq51 qq54 :);
                                              (Tropic.Mag.finish _ _ qq55 :)
                                            have qq57 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 4 qq17 11 rfl rfl
                                            have qq58 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                    (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 5
                                              (Scale.v accuracy) 11 rfl rfl
                                            have qq59 := Tropic.Mag.weak _ _ _ qq25 _ _ qq57 _ _ qq58 (Tropic.Step.cost_ub _ _ qq56) qq47 qq27
                                            have qq60 := Tropic.Mag.plus _ _ _ _ qq59 _ (@Tropic.Mag.weak qq6 _ _ qq10 _ _ qq58 qq8 _ qq31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link qq6 qq25 qq17 _
                                              (Tropic.Step.cost_ub _ _ qq56) qq47) (@Tropic.Mag.leftMark qq6 _ qq10 qq7 (Tropic.Mag.leftMark _ _ _ _ qq21)))
                                            have qq61 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 4 qq17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq34 _ qq60) (@Tropic.checked qq6 _ _ 11 rfl rfl)
                                            have qq65 := fun (qq63 : Tropic.Good qq6 false false qq18⁻¹) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) qq18) (¬Tropic.Good qq6 true true qq18) (Tropic.Op.ltNot qq6 qq11 qq18)
                                              (@Iff.mp _ _ (@RTrop.lt G _ _) (@Tray.share_pos G κ C _ _)) (@Iff.mp _ _ (@Tropic.Step.inv_good qq6 qq18 _ rfl _ _) (@Tropic.Step.of_zero qq6 _ _ qq63))
                                            have qq66 := Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ qq31 (@Scale.R.mod G qq3) qq65 (@Tropic.Mag.rightMark qq6 _ qq20 _ qq21)
                                            have qq74 := Tropic.Lin.ofZero _ _ false qq15 _ (@Tropic.Lin.rzNeg qq6 _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 0 _ 11 rfl rfl) qq15 _
                                              (@Tropic.spot_intro qq6 _ 3 qq15 11 rfl rfl) qq7 _ qq26 (@Tropic.Op.subRow qq6 qq7 qq15)))
                                            have qq76 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 qq7 qq10) _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))
                                            have qq78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ _ qq25 qq17 _ qq57 _ _ qq58 (Tropic.Step.cost_ub _ _ qq56) qq47 (@Tropic.Mag.twoMark qq6 _)) _
                                              (@Tropic.Mag.weak qq6 _ _ qq10 _ _ qq58 qq8 _ qq31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link qq6 qq25 qq17 _ (Tropic.Step.cost_ub _ _ qq56) qq47) (@Tropic.Mag.rightMark qq6 _ qq7 qq10
                                              (@Tropic.Mag.rootMark qq6 _)))
                                            have qq79 := Tropic.Mag.forceMark _ _ _ _ _ qq57 _ (Tropic.Mag.plus _ _ _ _ qq76 _ qq78) (@Tropic.checked qq6 _ _ 11 rfl rfl)
                                            have qq81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 _ _ qq7 _ qq19 (@Tropic.Mag.leftMark qq6 _ qq7 qq10 (@Tropic.Mag.rootMark qq6 _))) _ (@Tropic.Mag.weak qq6 _ _ qq25 qq7 _ qq26 _ _ qq19
                                              (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq24) (@Tropic.Mag.twoMark qq6 _))
                                            have qq83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq6 _ qq20 qq7 _ qq19 (@Tropic.Mag.rightMark qq6 qq20 qq10 qq7 (@Tropic.Mag.rootMark qq6 qq20))) _
                                              (@Tropic.Mag.weak qq6 _ qq20 qq25 qq7 _ qq26 _ _ qq19 (Tropic.Step.cost_lb qq6 qq7) (Tropic.Step.cmp_z _ _ _ _ qq24) (@Tropic.Mag.twoMark qq6 qq20))
                                            have qq84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq20 _ (@Tropic.Mag.ofOne qq6 _ _ qq31)) _ qq83
                                            have qq85 := Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq26 qq24 qq14 _ qq84 qq32
                                            have qq87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 _ qq20 qq25 qq17 _ qq57 _ _ qq58 (Tropic.Step.cost_ub _ _ qq56) qq47 (@Tropic.Mag.twoMark qq6 qq20)) _
                                              (@Tropic.Mag.weak qq6 _ qq20 qq10 _ _ qq58 qq8 _ qq31 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link qq6 qq25 qq17 _ (Tropic.Step.cost_ub _ _ qq56) qq47)
                                              (@Tropic.Mag.leftMark qq6 qq20 qq10 qq7 (@Tropic.Mag.rootMark qq6 qq20)))
                                            have qq88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq20 _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))) _ qq87
                                            have qq89 := Tropic.Mag.forceMark _ _ _ _ _ qq57 _ qq88 (@Tropic.checked qq6 _ _ 11 rfl rfl)
                                            have qq93 := fun (qq91 : Tropic.Good qq6 false false qq16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq91)
                                            have qq97 := @Iff.mp _ (Tropic.Cmp qq6 qq15 qq18⁻¹ qq8) (@RTrop.grow G (dGoal G) qq3 1) (@Band.thick _ qqi1 κ C (room Ω pos) d b)
                                            have qq103 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                     (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 2 qq16 11 rfl rfl
                                            have qq104 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                     (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 3 qq15 11 rfl rfl
                                            have qq105 := Tropic.Mag.twoMark qq6 (Tropic.Mag.join qq6 qq7 qq10)
                                            have qq112 := Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq26 qq24 qq14 _ (@Tropic.Mag.plus qq6 _ _ _ (@Tropic.Mag.ofUnit qq6 _ _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31)) _ qq81) qq32
                                            have qq116 := Tropic.spot_intro qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h => qq16))
                                                                                     (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8 (Tropic.fork qq6 6 (fun h => qq7)
                                              (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹) fun h => qq10))) }) 0
                                              (δ - qq15) 11 rfl rfl
                                            have qq123 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))
                                            have qq124 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ qq103
                                            have qq127 := fun (qq1 : ¬Grow δ (L * Scale.R.val qq3) 1) => have qq38 := (Tropic.Step.cmp_z qq6 qq7 (L * Scale.R.val qq3) qq8 qq1 :); have qq39 := (Tropic.Mag.ofMul _ _ _ _ qq35 _ _ qq36 _ _ qq37
                                              (@Eq.refl (Hy ℝ) (L * Scale.R.val qq3)) qq38 :); have qq40 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 qq20 (Scale.v G)) _ qq39 :); have qq43 := (fun (qq41 : Tropic.Good qq6 false false L) =>
                                              Tropic.Step.cmp_z qq6 qq7 (L * Scale.R.val qq3) qq8 qq1 (@Tropic.Step.prod_left qq6 L _ _ (@Eq.refl (Hy ℝ) (L * Scale.R.val qq3)) qq41) :);
                                              have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ qq31 m qq43 qq61 :); have qq67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq34 _ qq40) _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq66) :);
                                              have qq68 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ (@Tropic.spot_intro qq6 _ 8 _ 11 rfl rfl) qq1 qq14 _ qq67 (@Tropic.checked qq6 _ _ 11 rfl rfl) :); have qq70 := (fun (qq4 : ¬Tropic.Cmp qq6
                                              (Scale.v G) qq7 qq8) => have qq69 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq33 qq68) (@Tropic.Mag.forceOut qq6 _ _ _ qq8 _ qq31 qq7 _ qq26 qq4 qq14 _ qq30 qq32) :);
                                              (Tropic.Mag.finish _ _ qq69 :) :); have qq71 := (Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction qq70) :); have qq72 := (@Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v G) qq8
                                              (δ - qq15)) (@Iff.refl _) qq71 :); have qq77 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq6 qq7 qq10) _ qq39 :); have qq80 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ qq31 m qq43 qq79 :);
                                              have qq86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq20 _ (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))) _ (@Tropic.Mag.ofUnit qq6 _ qq20 _ qq39) :);
                                              have qq90 := (Tropic.Mag.weak _ _ _ _ _ _ qq35 _ _ qq31 m qq43 qq89 :); have qq102 := (fun (qq82 : Tropic.Cmp qq6 qq25 qq16 qq8) => have qq94 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (@Tropic.spot_intro qq6 _ 2 qq16 11 rfl rfl) _ _ qq31 qq82 qq93 (Tropic.Mag.twoMark qq6 qq20) :); have qq95 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq6 _ qq20 _
                                              (@Tropic.Mag.negUnit qq6 _ _ (@Tropic.Mag.ofOne qq6 _ _ qq31))) _ qq94 :); have qq96 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 2 qq16 11 rfl rfl) _ qq95
                                              (@Tropic.checked qq6 _ _ 11 rfl rfl) :); have qq98 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ qq31 qq97 qq65 qq96 :); have qq99 := (Tropic.Mag.plus _ _ _ _ qq86 _
                                              (Tropic.Mag.plus _ _ _ _ qq90 _ qq98) :); have qq100 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq37 qq1 qq14 _ qq99 (@Tropic.checked qq6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                              (Tropic.Mag.joinOut _ _ _ _ qq85 qq100) :) :); have qq106 := (Tropic.Mag.weak _ _ _ qq25 _ _ qq103 _ _ qq104 (Tropic.Step.cost_ub _ _ qq102) qq93 qq105 :); have qq114 := (fun
                                              (qq75 : Tropic.Cmp qq6 qq25 qq15 qq7) => have qq107 := (Tropic.Mag.plus _ _ _ _ qq106 _ (@Tropic.Mag.weak qq6 _ _ qq25 qq15 _ qq104 qq7 _ qq26 qq75 (@Tropic.Step.cmp_link qq6 qq25 qq16 qq15
                                              (Tropic.Step.cost_ub _ _ qq102) qq93) qq105) :); have qq108 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq6 _ 2 qq16 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq81 _ qq107)
                                              (@Tropic.checked qq6 _ _ 11 rfl rfl) :); have qq109 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ qq31 qq97 qq65 qq108 :); have qq110 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ qq76 _ qq77) _ (Tropic.Mag.plus _ _ _ _ qq80 _ qq109) :); have qq111 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq31 _ _ qq37 qq1 qq14 _ qq110
                                              (@Tropic.checked qq6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq111 qq112) :) :); have qq115 := (Tropic.Lin.ofSmall _ _ false _ true _ _ qq26 qq114 :);
                                              have qq119 := (Tropic.Step.cmp_link _ qq25 _ _ (Tropic.Step.cost_ub _ _ qq102) qq93 :); have qq121 := (fun (qq73 : ¬Tropic.Cmp qq6 qq25 qq15 (δ - qq15)) =>
                                              have qq117 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq116 qq73 :); have qq118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) qq115 (Tropic.Pack.spot
                                              (Nat.pow 11 0)) qq117 :); (Tropic.Lin.finish qq6 ({ base := 11, env := Tropic.fork qq6 5 (Tropic.fork qq6 2 (Tropic.fork qq6 0 (fun h => δ - qq15) (Tropic.fork qq6 1 (fun h => qq8) fun h =>
                                                                                                    qq16)) (Tropic.fork qq6 3 (fun h => qq15) (Tropic.fork qq6 4 (fun h => qq17) fun h => Scale.v accuracy))) (Tropic.fork qq6 8
                                              (Tropic.fork qq6 6 (fun h => qq7) (Tropic.fork qq6 7 (fun h => Tropic.Step.cost qq6 qq7) fun h => L * Scale.R.val qq3)) (Tropic.fork qq6 9 (fun h => L) (Tropic.fork qq6 10 (fun h => qq18⁻¹)
                                              fun h => qq10))) }) false qq15 true (Tropic.Pack.spot (Nat.pow 11 3)) (@Tropic.spot_intro qq6 _ 3 qq15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))
                                              (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Lin.plus _ _ _ _ _ qq74 _ qq118) 0 (@Tropic.checked qq6 _ _ 11 rfl rfl) qq119 :) :); have qq122 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction qq121) qq119 :); have qq125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq123 _ qq124) _ (@Tropic.Mag.plus qq6 _ _ _
                                              (@Tropic.Mag.weak qq6 _ _ qq25 qq16 _ qq103 qq15 _ qq104 (Tropic.Step.cost_ub _ _ qq102) qq93 (@Tropic.Mag.twoMark qq6 _)) _ (@Tropic.Mag.weak qq6 _ _ qq25 qq15 _ qq104 _ _ qq116
                                              (Classical.byContradiction qq121) qq119 (@Tropic.Mag.twoMark qq6 _))) :); have qq126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                                              (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) qq72 qq122 _ qq125 (@Tropic.checked qq6 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ qq126 :)
                                            exact Classical.byContradiction qq127)
  have t : d.Expense e cost := (slice_expense b.slice).trans k
  refine ⟨q,t.melt n (h.melt p),?_,?_,?_,?_⟩
  · intro u s
    have : (e.X u s).energy.val ≤ₐ[polish.v] cost * (d.X u s).energy.val := t.power _ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     let qq5 := Q 100
     let qq6 := Tropic.Step.zero qq4
     have qq8 := fun (qq2 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4 qq6 qq5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq5 true qq2)
     let qq9 := Scale.v locPrice
     let qq10 := Tropic.Step.one qq4
     have qq11 := Tropic.Step.cmp_link qq4 qq9 qq5 qq10 (@And.right _ _ (@QS_cmp _)) qq8
     let qq12 := Q 503500000
     have qq13 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Q 509000000)) (Scale.v G))
     have qq14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq13)
     let qq15 := Scale.R.val (Scale.res G qq9)
     let qq16 := qq9 - qq15
     let qq17 := Tropic.Step.cost qq4 qq15
     let qq18 := Tropic.Step.cost qq4 qq9
     let qq19 := Scale.R.val (Scale.res H δ)
     let qq20 := Scale.R.val (Ray.energy (X e u s))
     let qq21 := Scale.R.val (Ray.energy (X d u s))
     let qq22 := cost * qq21
     let qq23 := δ - qq19
     let qq24 := max (qq20 - qq22) 0
     have qq25 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 2 (Tropic.Step.cost qq4 qq12) 13 rfl rfl
     have qq26 := Tropic.Mag.marked _ _ _ _ _ qq25 (Tropic.Mag.rightMark _ _ _ _ qq14)
     have qq27 := @Nat.le_of_ble_eq_true (Nat.succ 100) 503500000 rfl
     have qq28 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq12 qq10) (@Iff.refl _) (Q_gap qq27)
     let qq29 := Tropic.Step.two qq4
     have qq30 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 1 qq12 13 rfl rfl
     have qq31 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Q 509000000)) (Scale.v G))
     have qq32 := Tropic.Mag.weak _ _ _ qq29 _ _ qq30 _ _ qq25 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28) qq31
     have qq33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 0 qq10 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq26 _ qq32)
     have qq34 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 0 qq10 13 rfl rfl
     have qq35 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                          (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                          (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19)
       (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))))) 13 rfl rfl
     have qq36 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq30 qq28 qq11 _ qq33 qq35
     have qq37 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 509000000 rfl
     have qq38 := @Iff.mp _ (¬Tropic.Cmp qq4 qq12 (Q 509000000) qq10) (@Iff.refl _) (Q_gap qq37)
     have qq39 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 3 (Q 509000000) 13 rfl rfl
     have qq40 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 4 (Tropic.Step.cost qq4 (Q 509000000)) 13 rfl rfl
     have qq41 := Tropic.Mag.weak _ _ _ qq29 _ _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq4 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ qq38) qq31
     have qq42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq13))) _ qq41
     have qq43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq42
     have qq44 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                          (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                          (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19)
       (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
     have qq45 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq39 qq38 qq11 _ qq43 qq44
     have qq46 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have qq47 := @Iff.mp _ (¬Tropic.Cmp qq4 (Q 509000000) (Q 510000000) qq10) (@Iff.refl _) (Q_gap qq46)
     have qq48 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 13 rfl rfl) _ _ qq34 (@tall _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq47) (@Tropic.Mag.rightMark qq4 _ _ _ qq13)
     have qq49 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 5 (Q 510000000) 13 rfl rfl
     have qq50 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                          (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                          (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19)
       (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))))) 13 rfl rfl
     have qq51 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq49 qq47 qq11 _ qq48 qq50
     have qq52 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq36 qq45) qq51
     have qq57 := fun (qq55 : Tropic.Good qq4 false false qq18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq55)
     have qq62 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 11 qq5 13 rfl rfl
     have qq63 := @Iff.mp _ (¬Tropic.Cmp qq4 qq29 qq5 qq10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have qq64 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                          (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                          (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19)
       (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) })
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 11))))) 13 rfl rfl
     have qq66 := fun (qq54 : Tropic.Cmp qq4 qq29 qq18 qq10) => have qq58 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 10 qq18 13 rfl rfl) _ _ qq34 qq54 qq57 (Tropic.Mag.rootMark qq4 qq29) :);
       have qq59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq29 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))) _ qq58 :); have qq60 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 10 qq18 13 rfl rfl) _ qq59 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq61 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 11 qq5 13 rfl rfl) _ _ qq34 (@And.right _ _ (@QS_cmp _)) qq8 qq60 :);
       have qq65 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq62 qq63 qq11 _ qq61 qq64 :); (Tropic.Mag.finish _ _ qq65 :)
     have qq67 := Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.cost_ub _ _ qq66) qq57
     have qq68 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) _ _ qq34 (@And.left _ _ (@QS_cmp _)) qq67 (@Tropic.Mag.leftMark qq4 _ qq5 qq12 qq14)
     have qq71 := fun (qq53 : ¬Tropic.Cmp qq4 (Scale.v G) qq9 qq10) => have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) qq53 qq11 _ qq68 (@Tropic.checked qq4 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq52 qq69) :)
     have qq72 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq9) (Classical.byContradiction qq71)
     have qq73 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq10 qq16) (@Iff.refl _) qq72
     have qq77 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Q 509000000)) (Scale.v G)) _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))
     have qq78 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                             (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                             qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 10 qq18 13 rfl rfl
     have qq79 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Q 509000000)) (Scale.v G)) _ _ qq78
     have qq83 := fun (qq76 : Tropic.Cmp qq4 qq29 qq9 qq16) => have qq80 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq77 _ qq79) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ qq29 qq18 _ qq78 qq9 _
       (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq66) qq57 qq31) _ (@Tropic.Mag.weak qq4 _ _ qq29 qq9 _ (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) qq16 _
       (@Tropic.spot_intro qq4 _ 6 qq16 13 rfl rfl) qq76 qq67 qq31)) :); have qq81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 6 qq16 13 rfl rfl) _ _ qq34 qq73 (Tropic.Step.cmp_link _ _ _ _ qq76 qq67) _ qq80
       (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq52 qq81) :)
     let qq84 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
     have qq85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq86 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
     have qq87 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq85 qq86
     have qq88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq9 qq15) (Tropic.X.NF.atom qq4 qq9) (Tropic.X.NF.atom qq4 qq15) qq87
     have qq89 := Tropic.X.D.small qq4 false qq9 false qq16 qq84 qq88 qq83
     have qq91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq92 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq91 qq86
     have qq95 := fun (qq75 : ¬Tropic.Cmp qq4 qq29 qq9 qq15) => have qq90 := (Tropic.X.D.small qq4 false qq9 false qq15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq15
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (Tropic.X.NF.atom qq4 qq15) qq75 :); have qq93 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq90 qq89 qq92) (Tropic.X.NF.atom qq4 qq9) :);
       (Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.cost_ub _ _ qq66) qq57 qq93 :)
     have qq101 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 14 qq20 13 rfl rfl
     have qq102 := Tropic.X.G.upper _ _ _ (XRTrop.val H (Ray.energy (X e u s))) rfl
     have qq103 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 qq19 (Scale.v H))
     have qq105 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                           (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                           (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 14))))) 13 rfl rfl
     have qq108 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq19 qq12) (Q 509000000)) (Scale.v H))
     have qq111 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ qq40 (@Tropic.Mag.rightMark qq4 _ _ _ (@Tropic.Mag.leftMark qq4 _ _ _ qq108))) _ (@Tropic.Mag.weak qq4 _ _ qq29 _ _ qq39 _ _ qq40 (Tropic.Step.cost_lb qq4
       (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.twoMark qq4 _))
     have qq112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq111
     have qq113 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq39 qq38 qq11 _ qq112 qq44
     have qq115 := Tropic.Mag.marked _ _ _ _ _ qq25 (@Tropic.Mag.rightMark qq4 _ qq19 qq12 (@Tropic.Mag.leftMark qq4 _ _ _ (@Tropic.Mag.leftMark qq4 _ _ _ qq108)))
     have qq116 := Tropic.Mag.plus _ _ _ _ qq115 _ (@Tropic.Mag.weak qq4 _ _ qq29 qq12 _ qq30 _ _ qq25 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28) (@Tropic.Mag.twoMark qq4 _))
     have qq117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq116
     have qq124 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 18 qq23 13 rfl rfl
     have qq125 := Tropic.Mag.strong _ _ (Tropic.Mag.join qq4 qq19 (Scale.v H)) _ _ _ qq34 _ _ qq30 qq28 qq11
     have qq126 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 qq19 (Scale.v H))
     have qq128 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                           (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                           (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
     have qq132 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq133 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq134 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq132 qq133
     have qq135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq12 qq19) (Tropic.X.NF.atom qq4 qq12) (Tropic.X.NF.atom qq4 qq19) qq134
     have qq137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4))
     have qq139 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq137 qq132 qq138
     have qq140 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq142 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq143 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq132 qq142
     have qq145 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq151 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 13 qq19 13 rfl rfl
     have qq152 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 12 (Tropic.Step.cost qq4 qq19) 13 rfl rfl
     let qq153 := Tropic.Mag.join qq4 qq5 qq19
     have qq162 := fun (qq156 : Tropic.Cmp qq4 qq29 (Tropic.Step.cost qq4 qq12) qq10) => have qq157 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq5 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))) _
       (@Tropic.Mag.weak qq4 _ qq5 qq29 _ _ qq25 qq10 _ qq34 qq156 (@Tropic.Step.cmp_link qq4 qq29 qq12 _ (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28)) (@Tropic.Mag.twoMark qq4 qq5)) :);
       have qq158 := (Tropic.Mag.forceMark _ _ _ _ _ qq25 _ qq157 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq25 qq158) _
       (@Tropic.Mag.weak qq4 _ qq5 qq29 qq12 _ qq30 _ _ qq25 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28) (@Tropic.Mag.twoMark qq4 qq5)) :); have qq160 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq5 _
       (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq159 :); have qq161 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq30 qq28 qq11 _ qq160 qq35 :); (Tropic.Mag.finish _ _ qq161 :)
     have qq163 := Tropic.Mag.weak _ _ _ qq29 _ _ qq25 _ _ qq30 (Tropic.Step.cost_ub _ _ qq162) (@Tropic.Step.cmp_link qq4 qq29 qq12 _ (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28)) (Tropic.Mag.twoMark qq4 qq153)
     let qq171 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq20
     let qq178 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq179 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))
     have qq180 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq4) cost _ _ _ 1 qq179
     have qq181 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq180 rfl
     have qq182 := Tropic.X.NF.mul qq4 cost qq21 qq22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) qq178 (@Eq.refl (Hy ℝ) qq22) (Tropic.X.NF.atom qq4 cost)
       (Tropic.X.NF.atom qq4 qq21) qq181
     have qq184 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq186 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Scale.v polish))
     have qq187 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq186)
     have qq188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq25 qq187) _ (@Tropic.Mag.weak qq4 _ _ qq29 qq12 _ qq30 _ _ qq25 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28) (@Tropic.Mag.twoMark qq4 _))
     have qq189 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq188
     have qq190 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq30 qq28 qq11 _ qq189 qq35
     have qq191 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq39 qq38 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq39 qq10 _ qq34 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq38) (@Tropic.Mag.rightMark qq4 _ _ _ qq186))
       (@Tropic.checked qq4 _ _ 13 rfl rfl)
     have qq193 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 19 qq24 13 rfl rfl
     have qq194 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v polish) qq10 qq24) (@Iff.refl _) this
     have qq196 := Tropic.Mag.twoMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq5 qq12) (Scale.v polish))
     have qq198 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3
                                           (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17)
                                           (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14)))))) 13 rfl rfl
     have qq203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let qq205 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
     have qq206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq205)
     have qq207 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq204 qq206
     have qq208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq20 qq22) (Tropic.X.NF.atom qq4 qq20) qq182 qq207
     have qq209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq210 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq211 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq184 qq210
     have qq212 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq213 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq211 qq209 qq212
     have qq214 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq24 (qq20 - qq22)) (Tropic.X.NF.atom qq4 qq24) qq208 qq213
     have qq215 := Tropic.X.D.good _ true qq20 false _ _ qq214 (@Tropic.Op.maxX qq4 _ qq6)
     have qq216 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) qq178
     have qq217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq218 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq217 qq216
     have qq219 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq4) qq178 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) qq205)
     have qq220 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq218 qq219
     have qq222 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) qq205)
     have qq223 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq204 qq222
     have qq227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq229 := Tropic.X.D.good qq4 true qq171 false qq20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq205) (Tropic.X.NF.atom qq4 qq20) (@Iff.mp _ _ (@RTrop.le H _ _) (@Ray.energy_nonneg H μ B D _))
     have qq230 := Tropic.X.NF.sub qq4 qq6 qq20 qq171 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq205) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) qq205)
       (Tropic.Op.subRow qq4 qq6 qq20) rfl (Tropic.X.NF.atom qq4 qq20) qq209
     have qq236 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 15 cost 13 rfl rfl
     have qq237 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 16 qq21 13 rfl rfl
     have qq238 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 17 qq22 13 rfl rfl
     have qq253 := fun (qq251 : Tropic.Good qq4 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq251)
     have qq257 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 7 qq17 13 rfl rfl
     have qq263 := fun (qq250 : Tropic.Cmp qq4 qq29 qq17 qq10) => have qq254 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 7 qq17 13 rfl rfl) _ _ qq34 qq250 qq253 (Tropic.Mag.rootMark qq4 qq29) :);
       have qq255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq29 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))) _ qq254 :); have qq256 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 7 qq17 13 rfl rfl) _ qq255 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq258 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq257 qq256) _ (@Tropic.Mag.weak qq4 _ qq29 qq29 qq15 _
       (@Tropic.spot_intro qq4 _ 8 qq15 13 rfl rfl) qq17 _ qq257 (@Tropic.Step.cost_lb qq4 qq15) (@Tropic.Step.cmp_link qq4 qq29 qq9 qq15 (Classical.byContradiction qq95) qq67) (Tropic.Mag.rootMark qq4 qq29)) :);
       have qq259 := (Tropic.Mag.plus _ _ _ _ qq258 _ (@Tropic.Mag.plus qq4 _ qq29 _ (@Tropic.Mag.weak qq4 _ qq29 qq29 qq18 _ qq78 qq9 _ (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq66) qq57
       (Tropic.Mag.rootMark qq4 qq29)) _ (@Tropic.Mag.weak qq4 _ qq29 qq29 qq9 _ (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) qq15 _ (@Tropic.spot_intro qq4 _ 8 qq15 13 rfl rfl) (Classical.byContradiction qq95) qq67
       (Tropic.Mag.rootMark qq4 qq29))) :); have qq260 := (Tropic.Mag.forceMark _ _ _ _ _ qq78 _ qq259 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq261 := (Tropic.Mag.weak _ _ _ _ _ _ qq62 _ _ qq34 (@And.right _ _
       (@QS_cmp _)) qq8 qq260 :); have qq262 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq62 qq63 qq11 _ qq261 qq64 :); (Tropic.Mag.finish _ _ qq262 :)
     have qq264 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12)
                                              (Tropic.fork qq4 3 (fun h => Q 509000000) fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h =>
                                              qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9)))) (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h =>
       Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16 (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h =>
       qq24)))) }) 8 qq15 13 rfl rfl
     have qq265 := Tropic.Mag.weak _ _ _ qq29 _ _ qq257 _ _ qq264 (Tropic.Step.cost_ub _ _ qq263) qq253 (Tropic.Mag.twoMark qq4 qq153)
     have qq266 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq153 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))) _ qq265
     have qq269 := @Iff.mp _ (Tropic.Cmp qq4 qq15 qq21 qq10) (@RTrop.grow G (price G) (Ray.energy (X d u s)) 1) (@mild _ qqi1 _ _ _ _ h u s)
     have qq277 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq278 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq277 qq85 qq138
     have qq280 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq281 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq277 qq280
     have qq285 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq95) qq67
     have qq290 := fun (qq1 : ¬Ray.Mild (dGoal H) (X e u s)) => have qq100 := (fun (qq99 : Tropic.Cmp qq4 qq19 qq20 qq10) => qq1 (@Iff.mpr _ _ (@RTrop.grow H _ _ _) qq99) :); have qq104 := (Tropic.Mag.weak qq4
       ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3 (fun h => Q 509000000)
            fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9))))
            (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16
       (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) }) (Tropic.Mag.join qq4 qq19 (Scale.v H)) (Scale.v H) qq20 (Tropic.Pack.spot
       (Nat.pow 13 14)) qq101 qq10 (Tropic.Pack.spot (Nat.pow 13 0)) qq34 qq102 (Tropic.Step.cmp_z _ _ _ _ qq100) (Tropic.Mag.rightMark _ _ _ _ qq103) :);
       have qq106 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq101 qq100 qq11 _ qq104 qq105 :); have qq109 := (Tropic.Mag.weak qq4
       ({ base := 13, env := Tropic.fork qq4 9 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq12) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq12) (Tropic.fork qq4 3 (fun h => Q 509000000)
            fun h => Tropic.Step.cost qq4 (Q 509000000)))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => Q 510000000) fun h => qq16) (Tropic.fork qq4 7 (fun h => qq17) (Tropic.fork qq4 8 (fun h => qq15) fun h => qq9))))
            (Tropic.fork qq4 14 (Tropic.fork qq4 11 (Tropic.fork qq4 10 (fun h => qq18) fun h => qq5) (Tropic.fork qq4 12 (fun h => Tropic.Step.cost qq4 qq19) (Tropic.fork qq4 13 (fun h => qq19) fun h => qq20))) (Tropic.fork qq4 16
       (Tropic.fork qq4 15 (fun h => cost) fun h => qq21) (Tropic.fork qq4 17 (fun h => qq22) (Tropic.fork qq4 18 (fun h => qq23) fun h => qq24)))) }) (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq19 qq12) (Q 509000000))
       (Scale.v H)) (Scale.v H) qq20 (Tropic.Pack.spot (Nat.pow 13 14)) qq101 qq10 (Tropic.Pack.spot (Nat.pow 13 0)) qq34 qq102 (Tropic.Step.cmp_z _ _ _ _ qq100) (Tropic.Mag.rightMark _ _ _ _ qq108) :);
       have qq110 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq101 qq100 qq11 _ qq109 qq105 :); have qq114 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq110 qq113)
       (@Tropic.Mag.forceOut qq4 _ _ _ qq10 _ qq34 _ _ qq49 qq47 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq49 qq10 _ qq34 (@tall H qqi2) (Tropic.Step.cmp_z _ _ _ _ qq47) (Tropic.Mag.rightMark _ _ _ _ qq108)) qq50) :); have qq120 := (fun
       (qq107 : ¬Tropic.Cmp qq4 (Scale.v H) qq12 qq10) => have qq118 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq30 qq107 qq11 _ qq117 qq35 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq114 qq118) :) :);
       have qq121 := (Tropic.Op.impApp _ _ (@Scale.res_approx H δ) (Classical.byContradiction qq120) :); have qq122 := (@Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v H) qq10 qq23) (@Iff.refl _) qq121 :); have qq131 := (fun
       (qq98 : Tropic.Promo qq4 true qq12 qq23) => have qq123 := (Tropic.Step.cmp_link _ qq29 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq98) (Tropic.Step.cmp_z _ _ _ _ qq28) :); have qq127 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq30 _ _ qq124
       (Tropic.Step.promo_cmp _ _ _ _ qq98) (Tropic.Step.cmp_z _ _ _ _ qq28) qq126 :); have qq129 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq124 _ _ qq34 qq122 qq123 _ (Tropic.Mag.plus _ _ _ _ qq125 _ qq127) qq128 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ qq106 qq129) :) :); have qq136 := (Tropic.X.D.lack qq4 qq12 true qq23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup qq4) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))) qq135 qq131 :); have qq148 := (fun (qq97 : ¬Tropic.Promo qq4 true qq12 qq19) => have qq141 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack qq4 qq12 _ qq19 _
       (Tropic.X.NF.atom qq4 qq19) qq97) qq140 :); have qq144 := (Tropic.X.D.plus _ _ _ _ _ _ qq141 (Tropic.X.D.negate _ _ _ _ _ qq136 qq139) qq143 :); have qq146 := (Tropic.X.D.doneNeg _ _ _ _ _ qq144 (Tropic.X.NF.atom qq4 qq12) qq145 :);
       (@Iff.mp (0 < qq12) (¬Tropic.Good qq4 true true qq12) (Tropic.Op.ltNot qq4 qq6 qq12) (@And.left _ _ (@Q_large _)) qq146 :) :); have qq149 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq148) :);
       have qq150 := (Tropic.Step.cmp_link _ qq29 _ _ qq149 (Tropic.Step.cmp_z _ _ _ _ qq28) :); have qq154 := (Tropic.Mag.weak _ _ _ qq29 _ _ qq151 _ _ qq152 (Tropic.Step.cost_lb qq4 qq19) qq150 (Tropic.Mag.twoMark qq4 qq153) :);
       have qq155 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq19 _ (@Tropic.spot_intro qq4 _ 12 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq4 _ qq5 qq19 (@Tropic.Mag.rootMark qq4 _))) _ qq154 :);
       have qq164 := (Tropic.Mag.plus _ _ _ _ qq163 _ (@Tropic.Mag.weak qq4 _ qq153 qq29 qq12 _ qq30 qq19 _ qq151 qq149 (Tropic.Step.cmp_z _ _ _ _ qq28) (Tropic.Mag.twoMark qq4 qq153)) :);
       have qq165 := (Tropic.Mag.forceMark _ _ _ _ _ qq25 _ (Tropic.Mag.plus _ _ _ _ qq155 _ qq164) (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq25 qq165) _
       (@Tropic.Mag.weak qq4 _ qq153 qq29 qq12 _ qq30 _ _ qq25 (Tropic.Step.cost_lb qq4 qq12) (Tropic.Step.cmp_z _ _ _ _ qq28) (Tropic.Mag.twoMark qq4 qq153)) :); have qq167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _
       (@Tropic.Mag.ofOne qq4 _ _ qq34)) _ qq166 :); have qq168 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq30 qq28 qq11 _ qq167 qq35 :); have qq174 := (fun (qq172 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) qq20) =>
       Tropic.Step.cmp_z _ _ _ _ qq100 (@Iff.mp _ _ (@Tropic.Op.eqZero qq4 qq20) qq172) :); have qq175 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 (Ray.energy (X e u s))) (Iff.mpr (@Iff.refl _) qq174) :); have qq177 := (fun
       (qq170 : ¬Tropic.Cmp qq4 (Scale.v H) qq10 qq171) => @Iff.mp _ (¬¬Grow (Scale.v H) 1 qq171) (@Iff.refl _) qq175 (@Iff.mpr _ _ (@Iff.refl _) qq170) :); have qq195 := (Tropic.Mag.strong _ _ (Tropic.Mag.join qq4
       (Tropic.Mag.join qq4 qq5 qq12) (Scale.v polish)) _ _ _ qq34 _ _ qq101 qq100 qq11 :); have qq201 := (fun (qq185 : Tropic.Cmp qq4 qq29 qq20 qq24) => have qq192 := (Tropic.Step.cmp_link _ _ _ _ qq185
       (Tropic.Step.cmp_z _ _ _ _ qq100) :); have qq197 := (Tropic.Mag.weak _ _ _ _ _ _ qq101 _ _ qq193 qq185 (Tropic.Step.cmp_z _ _ _ _ qq100) qq196 :); have qq199 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq193 _ _ qq34 qq194 qq192 _
       (Tropic.Mag.plus _ _ _ _ qq195 _ qq197) qq198 :); have qq200 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq190 qq191) qq199 :); (Tropic.Mag.finish _ _ qq200 :) :);
       have qq202 := (Tropic.X.D.small qq4 true qq20 true qq24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (Tropic.X.NF.atom qq4 qq24) qq201 :); have qq221 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq202 qq203) qq215 qq220 :); have qq233 := (fun (qq169 : ¬Tropic.Promo qq4 true qq20 qq22) =>
       have qq183 := (Tropic.X.D.lack qq4 qq20 true qq22 qq178 qq182 qq169 :); have qq224 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq183 qq184) qq221 qq223 :); have qq225 := (Tropic.X.D.doneNeg _ _ _ _ _ qq224
       (Tropic.X.NF.atom qq4 qq20) qq209 :); have qq226 := (Tropic.X.D.good qq4 true qq171 true qq20 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq205) (Tropic.X.NF.atom qq4 qq20) qq225 :);
       have qq228 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq226 qq227) (@Tropic.X.NF.sub qq4 qq6 qq20 qq171 _ _ _ (@Tropic.Op.subRow qq4 qq6 qq20) rfl (Tropic.X.NF.atom qq4 qq20) qq209) :);
       have qq231 := (Tropic.Step.sign_zero _ _ qq228 (Tropic.X.D.doneNeg _ _ _ _ _ qq229 qq230 qq227) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq177) qq11 qq231 :) :); have qq234 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction qq233) :); have qq235 := (Tropic.Step.cmp_link _ qq29 _ _ qq234 (Tropic.Step.cmp_z _ _ _ _ qq100) :); have qq239 := (Tropic.Mag.ofMul _ _ _ _ qq236 _ _ qq237 _ _ qq238 (@Eq.refl (Hy ℝ) qq22) qq235 :);
       have qq240 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq153 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq34))) _ (Tropic.Mag.ofUnit _ _ qq153 _ qq239) :); have qq244 := (fun
       (qq241 : Tropic.Good qq4 false false cost) => have qq242 := (Tropic.Step.prod_left qq4 cost qq21 qq22 rfl qq241 :); (Tropic.Step.cmp_link _ qq29 _ _ qq234 (Tropic.Step.cmp_z _ _ _ _ qq100) qq242 :) :);
       have qq245 := (Tropic.Mag.weak _ _ _ _ _ _ qq236 _ _ qq34 n qq244 qq165 :); have qq249 := (fun (qq246 : Tropic.Good qq4 false false qq21) => have qq247 := (Tropic.Step.prod_right qq4 cost qq21 qq22 rfl qq246 :);
       (Tropic.Step.cmp_link _ qq29 _ _ qq234 (Tropic.Step.cmp_z _ _ _ _ qq100) qq247 :) :); have qq275 := (fun (qq96 : Tropic.Cmp qq4 qq29 qq15 qq9) => have qq267 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq4 _ qq153 qq5 qq9 _
       (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) qq10 _ qq34 (@And.left _ _ (@QS_cmp _)) qq67 (@Tropic.Mag.leftMark qq4 qq153 qq5 qq19 (@Tropic.Mag.rootMark qq4 qq153))) _ (@Tropic.Mag.weak qq4 _ qq153 qq29 qq15 _ qq264 qq9 _
       (@Tropic.spot_intro qq4 _ 9 qq9 13 rfl rfl) qq96 (@Tropic.Step.cmp_link qq4 qq29 qq9 qq15 (Classical.byContradiction qq95) qq67) (Tropic.Mag.twoMark qq4 qq153)) :); have qq268 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 7 qq17 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq266 _ qq267) (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq270 := (Tropic.Mag.weak _ _ _ _ _ _ qq237 _ _ qq34 qq269 qq249 qq268 :);
       have qq271 := (Tropic.Mag.plus _ _ _ _ qq270 _ (@Tropic.Mag.weak qq4 _ qq153 qq29 qq20 _ qq101 qq22 _ qq238 qq234 (Tropic.Step.cmp_z _ _ _ _ qq100) (Tropic.Mag.twoMark qq4 qq153)) :); have qq272 := (Tropic.Mag.plus _ _ _ _ qq240 _
       (Tropic.Mag.plus _ _ _ _ qq245 _ qq271) :); have qq273 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq101 qq100 qq11 _ qq272 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ qq168 qq273) :) :); have qq276 := (Tropic.X.D.small qq4 false qq15 false qq9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (Tropic.X.NF.atom qq4 qq9) qq275 :); have qq284 := (fun (qq74 : ¬Tropic.Cmp qq4 qq29 qq15 qq16) => have qq279 := (Tropic.X.D.negate _ _ _ _ _
       (Tropic.X.D.small _ false _ true _ _ qq88 qq74) qq278 :); have qq282 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ qq276 qq279 qq281) (Tropic.X.NF.atom qq4 qq15) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq95) qq67 qq282 :) :); have qq286 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq284) qq285 :); have qq287 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq4 _ _ _ qq77 _
       (@Tropic.Mag.scaleLB qq4 _ _ qq15 _ qq257)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ qq29 qq17 _ qq257 qq15 _ qq264 (Tropic.Step.cost_ub _ _ qq263) qq253 qq31) _ (@Tropic.Mag.weak qq4 _ _ qq29 qq15 _ qq264 qq16 _
       (@Tropic.spot_intro qq4 _ 6 qq16 13 rfl rfl) (Classical.byContradiction qq284) qq285 qq31)) :); have qq288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 6 qq16 13 rfl rfl) _ _ qq34 qq73 qq286 _ qq287
       (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq52 qq288) :)
     exact Classical.byContradiction qq290)
  · intro u s
    have : (burn (e.X u s) clip).val ≤ₐ[polish.v] cost * (burn (d.X u s) clip).val :=
      t.excess _ _ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5
     let qq2 := burn (X e u s) clip
     have qq3 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 509000000 rfl
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Q 503500000
     let qq7 := Tropic.Step.one qq5
     have qq8 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 (Q 509000000) qq7) (@Iff.refl _) (Q_gap qq3)
     have qq9 := Tropic.Step.cmp_link qq5 (Scale.v polish) (Q 509000000) qq7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq8)
     let qq10 := Scale.R.val (Scale.res H δ)
     let qq11 := Tropic.Step.cost qq5 qq10
     let qq12 := Scale.R.val qq2
     let qq13 := Scale.R.val (burn (X d u s) clip)
     let qq14 := cost * qq13
     let qq15 := δ - qq10
     let qq16 := Scale.R.val (Scale.res G δ)
     let qq17 := δ - qq16
     have qq18 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                             (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 2 (Tropic.Step.cost qq5 qq6) 13 rfl rfl
     let qq19 := Tropic.Step.two qq5
     have qq20 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq19 qq6) (Scale.v polish))
     have qq21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq20)
     have qq24 := fun (qq22 : Tropic.Good qq5 false false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq5 qq6 true qq22)
     have qq25 := Tropic.Mag.weak _ _ _ qq19 _ _ (@Tropic.spot_intro qq5 _ 3 qq6 13 rfl rfl) _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24 (@Tropic.Mag.leftMark qq5 _ qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq20))
     have qq26 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq18 qq21) _ qq25
     have qq27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ (@Tropic.spot_intro qq5 _ 4 qq7 13 rfl rfl))) _ qq26
     have qq28 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                             (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 4 qq7 13 rfl rfl
     have qq29 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                             (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 3 qq6 13 rfl rfl
     have qq30 := @Iff.mp _ (¬Tropic.Cmp qq5 qq19 qq6 qq7) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have qq31 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                          (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 3))))))) 13 rfl rfl
     have qq32 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq27 qq31
     have qq33 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) qq8 qq9 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) qq7 _ qq28 (@And.right _ _ (@QS_cmp _))
       (Tropic.Step.cmp_z _ _ _ _ qq8) (@Tropic.Mag.rightMark qq5 _ _ _ qq20)) (@Tropic.checked qq5 _ _ 13 rfl rfl)
     let qq36 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq12
     let qq46 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     let qq47 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) qq46)
     have qq48 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) qq46
     have qq49 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq5) cost _ _ _ 1 qq48
     have qq50 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq49 rfl
     have qq51 := Tropic.X.NF.mul qq5 cost qq13 qq14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq46) qq47 (@Eq.refl (Hy ℝ) qq14) (Tropic.X.NF.atom qq5 cost) (Tropic.X.NF.atom qq5 qq13) qq50
     have qq57 := fun (qq55 : Tropic.Good qq5 false false qq11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq55)
     have qq61 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                             (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 0 qq11 13 rfl rfl
     let qq65 := Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq19 qq6) (Q 509000000)
     let qq66 := Tropic.Mag.join qq5 qq65 (Scale.v H)
     have qq67 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq5 qq66)
     have qq68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq67)
     have qq69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq18 qq68) _ (@Tropic.Mag.weak qq5 _ qq66 qq19 qq6 _ qq29 _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24 (@Tropic.Mag.leftMark qq5 qq66 qq19 qq6
       (Tropic.Mag.leftMark _ _ _ _ qq67)))
     have qq70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ qq69
     have qq71 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq70 qq31
     have qq72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq66 _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ (@Tropic.Mag.plus qq5 _ qq66 _ (@Tropic.Mag.marked qq5 _ qq66 _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl)
       (@Tropic.Mag.rightMark qq5 qq66 _ _ qq67)) _ (@Tropic.Mag.weak qq5 _ qq66 qq19 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq5 _) (Tropic.Step.cmp_z _ _ _ _ qq8)
       (@Tropic.Mag.leftMark qq5 qq66 qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq67))))
     have qq73 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) qq8 qq9 _ qq72 (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq74 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have qq75 := @Iff.mp _ (¬Tropic.Cmp qq5 (Q 509000000) (Q 510000000) qq7) (@Iff.refl _) (Q_gap qq74)
     have qq76 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq5 qq66)
     have qq77 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 9 _ 13 rfl rfl) _ _ qq28 (@tall _ qqi2) (Tropic.Step.cmp_z _ _ _ _ qq75) qq76
     have qq78 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                             (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 9 (Q 510000000) 13 rfl rfl
     have qq79 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                          (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 9))))) 13 rfl rfl
     have qq80 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq78 qq75 qq9 _ qq77 qq79
     have qq81 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq71 qq73) qq80
     have qq84 := fun (qq82 : ¬Tropic.Cmp qq5 (Scale.v H) qq6 qq7) => have qq83 := (Tropic.Mag.joinOut _ _ _ _ qq81 (@Tropic.Mag.forceOut qq5 _ qq66 _ qq7 _ qq28 qq6 _ qq29 qq82 qq9 _ qq70 qq31) :); (Tropic.Mag.finish _ _ qq83 :)
     have qq85 := Tropic.Op.impApp _ _ (@Scale.res_approx H δ) (Classical.byContradiction qq84)
     have qq86 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v H) qq7 qq15) (@Iff.refl _) qq85
     have qq90 := fun (qq64 : Tropic.Promo qq5 true qq6 qq15) => have qq87 := (Tropic.Step.cmp_link _ qq19 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq64) qq24 :); have qq88 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq5 _ 10 qq15 13 rfl rfl) _ _ qq28 qq86 qq87 _ (@Tropic.Mag.plus qq5 _ qq66 _ (@Tropic.Mag.strong qq5 _ qq66 qq19 qq7 _ qq28 qq6 _ qq29 qq30 qq9) _ (@Tropic.Mag.weak qq5 _ qq66 qq19 qq6 _ qq29 qq15 _
       (@Tropic.spot_intro qq5 _ 10 qq15 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq64) qq24 (@Tropic.Mag.leftMark qq5 qq66 qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq67)))) (@Tropic.checked qq5 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq81 qq88) :)
     let qq91 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))
     let qq92 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) qq91 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq94 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq91
     have qq95 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq93 qq94
     have qq96 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq6 qq10) (Tropic.X.NF.atom qq5 qq6) (Tropic.X.NF.atom qq5 qq10) qq95
     have qq97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq98 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq99 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq97 qq93 qq98
     have qq100 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack qq5 qq6 true qq15 qq92 qq96 qq90) qq99
     have qq101 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq103 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq104 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq93 qq103
     have qq105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq108 := fun (qq63 : ¬Tropic.Promo qq5 true qq6 qq10) => have qq102 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack qq5 qq6 _ qq10 _ (Tropic.X.NF.atom qq5 qq10) qq63) qq101 :); have qq106 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ qq102 qq100 qq104) (Tropic.X.NF.atom qq5 qq6) qq105 :); (@Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq6) (@And.left _ _ (@Q_large _)) qq106 :)
     have qq109 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq108)
     have qq110 := Tropic.Mag.weak _ _ _ qq19 _ _ (@Tropic.spot_intro qq5 _ 1 qq10 13 rfl rfl) _ _ qq61 (Tropic.Step.cost_lb qq5 qq10) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) (Tropic.Mag.rootMark qq5 qq19)
     have qq111 := Tropic.Mag.plus _ _ _ _ qq110 _ (@Tropic.Mag.weak qq5 _ qq19 qq19 qq6 _ qq29 qq10 _ (@Tropic.spot_intro qq5 _ 1 qq10 13 rfl rfl) qq109 qq24 (Tropic.Mag.rootMark qq5 qq19))
     have qq113 := fun (qq54 : Tropic.Cmp qq5 qq19 qq11 qq7) => have qq58 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq11 13 rfl rfl) _ _ qq28 qq54 qq57 (Tropic.Mag.rootMark qq5 qq19) :);
       have qq59 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq19 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28))) _ qq58 :); have qq60 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq5 _ 0 qq11 13 rfl rfl) _ qq59 (@Tropic.checked qq5 _ _ 13 rfl rfl) :); have qq62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq19 _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _
       (Tropic.Mag.marked _ _ _ _ _ qq61 qq60) :); have qq112 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ (Tropic.Mag.plus _ _ _ _ qq62 _ qq111) (@Tropic.checked qq5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ qq112 :)
     have qq114 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                              (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 1 qq10 13 rfl rfl
     let qq115 := Tropic.Mag.join qq5 qq19 qq16
     have qq116 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq5 qq115)
     have qq117 := Tropic.Mag.weak _ _ _ qq19 _ _ qq61 _ _ qq114 (Tropic.Step.cost_ub _ _ qq113) qq57 qq116
     have qq118 := Tropic.Mag.plus _ _ _ _ qq117 _ (@Tropic.Mag.marked qq5 _ qq115 qq16 _ (@Tropic.spot_intro qq5 _ 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq5 qq115 qq19 qq16 (Tropic.Mag.rootMark qq5 qq115)))
     have qq122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq66 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28))) _ (@Tropic.Mag.scaleLB qq5 _ qq66 qq10 _ qq61)
     have qq126 := fun (qq120 : Tropic.Promo qq5 false qq10 qq15) => have qq121 := (Tropic.Step.cmp_link _ qq19 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq120) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) :);
       have qq123 := (Tropic.Mag.plus _ _ _ _ qq122 _ (@Tropic.Mag.plus qq5 _ qq66 _ (@Tropic.Mag.weak qq5 _ qq66 qq19 qq11 _ qq61 qq10 _ qq114 (Tropic.Step.cost_ub _ _ qq113) qq57 (@Tropic.Mag.leftMark qq5 qq66 qq19 qq6
       (Tropic.Mag.leftMark _ _ _ _ qq67))) _ (@Tropic.Mag.weak qq5 _ qq66 qq19 qq10 _ qq114 qq15 _ (@Tropic.spot_intro qq5 _ 10 qq15 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq120) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24)
       (@Tropic.Mag.leftMark qq5 qq66 qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq67)))) :); have qq124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 10 qq15 13 rfl rfl) _ _ qq28 qq86 qq121 _ qq123
       (@Tropic.checked qq5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq81 qq124) :)
     have qq128 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 qq65 (Scale.v G))
     have qq129 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq128)
     have qq130 := Tropic.Mag.marked _ _ _ _ _ qq18 (Tropic.Mag.rightMark _ _ _ _ qq129)
     have qq131 := Tropic.Mag.plus _ _ _ _ qq130 _ (@Tropic.Mag.weak qq5 _ _ qq19 qq6 _ qq29 _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24 (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq129))
     have qq132 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ qq131
     have qq133 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq132 qq31
     have qq134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl)
       (@Tropic.Mag.rightMark qq5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq128))) _ (@Tropic.Mag.weak qq5 _ _ qq19 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq5 _)
       (Tropic.Step.cmp_z _ _ _ _ qq8) (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq129)))
     have qq135 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) qq8 qq9 _ qq134 (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq136 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq133 qq135) (@Tropic.Mag.forceOut qq5 _ _ _ qq7 _ qq28 _ _ qq78 qq75 qq9 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ qq78 qq7 _ qq28 (@tall G qqi1)
       (Tropic.Step.cmp_z _ _ _ _ qq75) (@Tropic.Mag.rightMark qq5 _ qq65 _ qq128)) qq79)
     have qq138 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq19 qq6) (Scale.v G)) (Q 509000000))
     have qq139 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq138)
     have qq140 := Tropic.Mag.marked _ _ _ _ _ qq18 (Tropic.Mag.rightMark _ _ _ _ qq139)
     have qq141 := Tropic.Mag.plus _ _ _ _ qq140 _ (@Tropic.Mag.weak qq5 _ _ qq19 qq6 _ qq29 _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24 (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq139))
     have qq142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ qq141
     have qq143 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq142 qq31
     have qq144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl)
       (@Tropic.Mag.rightMark qq5 _ _ _ qq138)) _ (@Tropic.Mag.weak qq5 _ _ qq19 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq5 _) (Tropic.Step.cmp_z _ _ _ _ qq8)
       (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq139)))
     have qq145 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ (@Tropic.spot_intro qq5 _ 5 _ 13 rfl rfl) qq8 qq9 _ qq144 (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq148 := fun (qq137 : ¬Tropic.Cmp qq5 (Scale.v G) qq6 qq7) => have qq146 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq143 qq145) (@Tropic.Mag.forceOut qq5 _ _ _ qq7 _ qq28 qq6 _ qq29 qq137 qq9 _ qq142 qq31) :);
       have qq147 := (Tropic.Mag.joinOut _ _ _ _ qq146 (@Tropic.Mag.forceOut qq5 _ _ _ qq7 _ qq28 _ _ qq78 qq75 qq9 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ qq78 qq7 _ qq28 (@tall G qqi1) (Tropic.Step.cmp_z _ _ _ _ qq75)
       (@Tropic.Mag.rightMark qq5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq138))) qq79) :); (Tropic.Mag.finish _ _ qq147 :)
     have qq149 := Tropic.Op.impApp _ _ (@Scale.res_approx G δ) (Classical.byContradiction qq148)
     have qq150 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq7 qq17) (@Iff.refl _) qq149
     have qq152 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq5 qq65 (Scale.v G)) _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28))
     have qq153 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join qq5 qq65 (Scale.v G)) _ _ qq18
     have qq160 := fun (qq154 : Tropic.Cmp qq5 qq19 (Tropic.Step.cost qq5 qq6) qq7) => have qq155 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq19 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28))) _
       (@Tropic.Mag.weak qq5 _ qq19 qq19 _ _ qq18 qq7 _ qq28 qq154 (@Tropic.Step.cmp_link qq5 qq19 qq6 _ (Tropic.Step.cost_lb qq5 qq6) qq24) (Tropic.Mag.rootMark qq5 qq19)) :); have qq156 := (Tropic.Mag.forceMark _ _ _ _ _ qq18 _ qq155
       (@Tropic.checked qq5 _ _ 13 rfl rfl) :); have qq157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq18 qq156) _ (@Tropic.Mag.weak qq5 _ qq19 qq19 qq6 _ qq29 _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24
       (Tropic.Mag.rootMark qq5 qq19)) :); have qq158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq19 _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ qq157 :);
       have qq159 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq158 qq31 :); (Tropic.Mag.finish _ _ qq159 :)
     have qq161 := Tropic.Mag.weak _ _ _ qq19 _ _ qq18 _ _ qq29 (Tropic.Step.cost_ub _ _ qq160) (@Tropic.Step.cmp_link qq5 qq19 qq6 _ (Tropic.Step.cost_lb qq5 qq6) qq24) (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq129)
     have qq166 := fun (qq127 : Tropic.Promo qq5 true qq10 qq17) => have qq151 := (Tropic.Step.cmp_link _ qq19 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq127) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) :);
       have qq162 := (Tropic.Mag.plus _ _ _ _ qq161 _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.weak qq5 _ _ qq19 qq6 _ qq29 qq10 _ qq114 qq109 qq24 (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq129)) _
       (@Tropic.Mag.weak qq5 _ _ qq19 qq10 _ qq114 qq17 _ (@Tropic.spot_intro qq5 _ 16 qq17 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq127) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) (@Tropic.Mag.leftMark qq5 _ qq19 qq6 qq129))) :);
       have qq163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq152 _ qq153) _ qq162 :); have qq164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 16 qq17 13 rfl rfl) _ _ qq28 qq150 qq151 _ qq163
       (@Tropic.checked qq5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq136 qq164) :)
     have qq167 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq167 qq94
     have qq169 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq6 qq16) (Tropic.X.NF.atom qq5 qq6) (Tropic.X.NF.atom qq5 qq16) qq168
     have qq170 := Tropic.X.D.lack qq5 qq10 true qq17 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) qq91 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq16 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))) qq169 qq166
     have qq171 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq97 qq167 qq98
     have qq172 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
     have qq173 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))))
     have qq174 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq97 qq172 qq173
     have qq175 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq96 qq126) (Tropic.X.D.negate _ _ _ _ _ qq170 qq171) qq174
     have qq176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq178 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq179 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq167 qq178
     have qq182 := fun (qq119 : ¬Tropic.Promo qq5 true qq10 qq16) => have qq177 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack qq5 qq10 _ qq16 _ (Tropic.X.NF.atom qq5 qq16) qq119) qq176 :); have qq180 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ qq177 qq175 qq179) (Tropic.X.NF.atom qq5 qq10) qq93 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq108) qq180 :)
     have qq183 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq182)
     have qq184 := Tropic.Step.cmp_link _ qq19 _ _ qq183 (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24)
     have qq185 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                              (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 12 qq16 13 rfl rfl
     have qq186 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq11) fun h => qq10) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6) fun h => qq6))
                                              (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq7) fun h => Q 509000000) (Tropic.fork qq5 6 (fun h => max (qq12 - qq14) 0) fun h => qq12))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
       (Tropic.fork qq5 8 (fun h => Tropic.Step.cost qq5 (Q 509000000)) fun h => Q 510000000) (Tropic.fork qq5 10 (fun h => qq15) fun h => Tropic.Step.cost qq5 qq16)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq16) fun h => qq13)
       (Tropic.fork qq5 14 (fun h => cost) (Tropic.fork qq5 15 (fun h => qq14) fun h => qq17)))) }) 11 (Tropic.Step.cost qq5 qq16) 13 rfl rfl
     have qq187 := Tropic.Mag.weak _ _ _ qq19 _ _ qq185 _ _ qq186 (Tropic.Step.cost_lb qq5 qq16) qq184 qq116
     have qq188 := Tropic.Mag.plus _ _ _ _ qq187 _ (@Tropic.Mag.weak qq5 _ qq115 qq19 qq10 _ qq114 qq16 _ qq185 qq183 (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) qq116)
     have qq189 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq11 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq118 _ qq188) (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq61 qq189) _ (@Tropic.Mag.weak qq5 _ qq115 qq19 qq10 _ qq114 qq11 _ qq61 (Tropic.Step.cost_lb qq5 qq10) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) qq116)
     have qq191 := Tropic.Mag.plus _ _ _ _ qq190 _ (@Tropic.Mag.plus qq5 _ qq115 _ (@Tropic.Mag.weak qq5 _ qq115 qq19 _ _ qq18 qq6 _ qq29 (Tropic.Step.cost_ub _ _ qq160) (@Tropic.Step.cmp_link qq5 qq19 qq6 _
       (Tropic.Step.cost_lb qq5 qq6) qq24) qq116) _ (@Tropic.Mag.weak qq5 _ qq115 qq19 qq6 _ qq29 qq10 _ qq114 qq109 qq24 qq116))
     have qq192 := Tropic.Mag.forceMark _ _ _ _ _ qq18 _ qq191 (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq18 qq192) _ (@Tropic.Mag.weak qq5 _ qq115 qq19 qq6 _ qq29 _ _ qq18 (Tropic.Step.cost_lb qq5 qq6) qq24 qq116)
     have qq194 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28)) _ qq193
     have qq195 := Tropic.Mag.forceOut _ _ _ _ _ _ qq28 _ _ qq29 qq30 qq9 _ qq194 qq31
     have qq198 := fun (qq196 : Tropic.Cmp qq5 qq16 qq7 qq13) => Iff.mp (@Iff.refl _) (@burn_clip _ qqi1 _ _ _ _ h u s) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) qq196)
     have qq214 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) qq46) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq215 := Tropic.Op.subRow qq5 (max (qq12 - qq14) 0) (qq12 - qq14)
     have qq216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) qq46) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq217 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq218 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq216 qq217
     have qq219 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq12 qq14) (Tropic.X.NF.atom qq5 qq12) qq51 qq218
     have qq220 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq12 - qq14) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq221 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq214 qq220
     have qq222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq223 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq12 - qq14) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq224 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq221 qq222 qq223
     have qq225 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq215 (Tropic.X.NF.atom qq5 (max (qq12 - qq14) 0)) qq219 qq224
     have qq226 := Tropic.X.D.good _ true qq12 false _ _ qq225 (@Tropic.Op.maxX qq5 _ _)
     have qq228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq12 - qq14) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq229 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq47
     have qq230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq12 - qq14) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq231 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq230 qq229
     have qq232 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq5) qq47 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq233 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq231 qq232
     have qq235 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq236 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq216 qq235
     have qq240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq242 := Tropic.X.D.good qq5 true qq36 false qq12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
       (Tropic.X.NF.atom qq5 qq12) (@Iff.mp _ _ (@RTrop.le H _ qq2) (@burn_nn H μ B D _ _))
     have qq243 := Tropic.X.NF.sub qq5 (Tropic.Step.zero qq5) qq12 qq36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5)))) (Tropic.Op.subRow qq5 (Tropic.Step.zero qq5) qq12) rfl (Tropic.X.NF.atom qq5 qq12) qq222
     have qq250 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq5))))
     have qq251 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq105 qq250
     have qq255 := fun (qq248 : ¬Tropic.Cmp qq5 qq19 qq10 qq6) => have qq249 := (Tropic.X.D.small qq5 true qq10 true qq6 qq91 (Tropic.X.NF.atom qq5 qq6) qq248 :); have qq252 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ qq249 qq97) (Tropic.X.D.lack _ _ _ _ _ qq96 qq126) qq251 :); have qq253 := (Tropic.X.D.doneNeg _ _ _ _ _ qq252 (Tropic.X.NF.atom qq5 qq10) qq93 :);
       (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq108) qq253 :)
     have qq256 := Tropic.Mag.weak _ _ _ _ _ _ qq114 _ _ qq29 (Classical.byContradiction qq255) (Tropic.Step.cmp_link _ qq19 _ _ qq109 qq24) (@Tropic.Mag.leftMark qq5 _ qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq20))
     have qq257 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.weak qq5 _ _ qq19 qq11 _ qq61 qq10 _ qq114 (Tropic.Step.cost_ub _ _ qq113) qq57 (@Tropic.Mag.leftMark qq5 _ qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq20))) _
       (Tropic.Mag.marked _ _ _ _ _ qq18 qq21)) _ (Tropic.Mag.plus _ _ _ _ qq25 _ qq256)
     have qq258 := Tropic.Mag.forceMark _ _ _ _ _ qq61 _ qq257 (@Tropic.checked qq5 _ _ 13 rfl rfl)
     have qq263 := fun (qq1 : ¬Much (dGoal H) qq2 1) => have qq39 := (fun (qq38 : ¬Grow (dGoal H) 1 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq38) :); have qq40 := (@Iff.mp _ (Tropic.Cmp qq5 qq10 qq7 qq12) (@RTrop.grow H (dGoal H) 1 qq2)
       (Classical.byContradiction qq39) :); have qq42 := (fun (qq37 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) qq12) => Tropic.Step.cmp_link _ _ _ _ qq40 qq9 (@Iff.mp _ _ (@Tropic.Op.eqZero qq5 qq12) qq37) :);
       have qq43 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 qq2) (Iff.mpr (@Iff.refl _) qq42) :); have qq45 := (fun (qq35 : ¬Tropic.Cmp qq5 (Scale.v H) qq7 qq36) => @Iff.mp _ (¬¬Grow (Scale.v H) 1 qq36) (@Iff.refl _) qq43 (@Iff.mpr _ _
       (@Iff.refl _) qq35) :); have qq199 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq115 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq28))) _ (@Tropic.Mag.weak qq5 _ qq115 qq10 qq7 _ qq28 qq12 _
       (@Tropic.spot_intro qq5 _ 7 qq12 13 rfl rfl) qq40 qq9 qq189) :); have qq212 := (fun (qq52 : Tropic.Promo qq5 true qq12 qq14) => have qq203 := (fun (qq200 : Tropic.Good qq5 false false cost) =>
       have qq201 := (Tropic.Step.prod_left qq5 cost qq13 qq14 rfl qq200 :); (Tropic.Step.cmp_link _ qq19 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq52) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9) qq201 :) :);
       have qq204 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 14 cost 13 rfl rfl) _ _ qq28 n qq203 qq192 :); have qq205 := (Tropic.Mag.plus _ _ _ _ qq204 _ (@Tropic.Mag.weak qq5 _ qq115 qq19 qq12 _
       (@Tropic.spot_intro qq5 _ 7 qq12 13 rfl rfl) qq14 _ (@Tropic.spot_intro qq5 _ 15 qq14 13 (@Eq.refl (Hy ℝ) qq14) rfl) (Tropic.Step.promo_cmp _ _ _ _ qq52) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9) qq116) :);
       have qq206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq115 _ (@Tropic.Mag.ofMul qq5 _ cost _ (@Tropic.spot_intro qq5 _ 14 cost 13 rfl rfl) qq13 _ (@Tropic.spot_intro qq5 _ 13 qq13 13 rfl rfl) qq14 _
       (@Tropic.spot_intro qq5 _ 15 qq14 13 (@Eq.refl (Hy ℝ) qq14) rfl) (@Eq.refl (Hy ℝ) qq14) (@Tropic.Step.cmp_link qq5 qq19 qq12 qq14 (Tropic.Step.promo_cmp _ _ _ _ qq52) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9)))) _ qq205 :);
       have qq209 := (fun (qq53 : ¬Tropic.Good qq5 false false qq13) => have qq207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 13 qq13 13 rfl rfl) _ _ qq28 qq198 qq53 _ (Tropic.Mag.plus _ _ _ _ qq199 _ qq206)
       (@Tropic.checked qq5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq195 qq207) :) :); have qq210 := (Tropic.Step.prod_right qq5 cost qq13 qq14 rfl (Classical.byContradiction qq209) :);
       (Tropic.Step.cmp_link _ qq19 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq52) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9) qq210 :) :); have qq213 := (Tropic.X.D.lack qq5 qq12 true qq14 qq47 qq51 qq212 :); have qq246 := (fun
       (qq34 : ¬Tropic.Cmp qq5 qq19 qq12 (max (qq12 - qq14) 0)) => have qq227 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom qq5 (max (qq12 - qq14) 0)) qq34 :); have qq234 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ qq227 qq228) qq226 qq233 :); have qq237 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq213 qq214) qq234 qq236 :); have qq238 := (Tropic.X.D.doneNeg _ _ _ _ _ qq237
       (Tropic.X.NF.atom qq5 qq12) qq222 :); have qq239 := (Tropic.X.D.good qq5 true qq36 true qq12 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq12 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 qq12) qq238 :); have qq241 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq239 qq240) (@Tropic.X.NF.sub qq5 _ qq12 qq36 _ _ _
       (@Tropic.Op.subRow qq5 _ qq12) rfl (Tropic.X.NF.atom qq5 qq12) qq222) :); have qq244 := (Tropic.Step.sign_zero _ _ qq241 (Tropic.X.D.doneNeg _ _ _ _ _ qq242 qq243 qq240) :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction qq45) qq9 qq244 :) :); have qq247 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq246) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9) :); have qq259 := (Tropic.Mag.weak _ _ _ _ _ _ qq28 _ _
       (@Tropic.spot_intro qq5 _ 7 qq12 13 rfl rfl) qq40 qq9 qq258 :); have qq260 := (Tropic.Mag.plus _ _ _ _ qq259 _ (@Tropic.Mag.weak qq5 _ _ qq19 qq12 _ (@Tropic.spot_intro qq5 _ 7 qq12 13 rfl rfl) _ _
       (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) (Classical.byContradiction qq246) (Tropic.Step.cmp_link _ _ _ _ qq40 qq9) (@Tropic.Mag.leftMark qq5 _ qq19 qq6 (Tropic.Mag.leftMark _ _ _ _ qq20))) :);
       have qq261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 6 _ 13 rfl rfl) _ _ qq28 (@Iff.mp _ _ (@Iff.refl _) this) qq247 _ qq260 (@Tropic.checked qq5 _ _ 13 rfl rfl) :); have qq262 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq32 qq33) qq261 :); (Tropic.Mag.finish _ _ qq262 :)
     exact Classical.byContradiction qq263)
  · intro s
    have : (e.M live s).energy.val ≤ₐ[polish.v] cost * (d.M live s).energy.val := t.power _ _
    rw [Ray.near_zero]; (set_option backward.isDefEq.respectTransparency false in
                         rename_i qqi1 qqi2 qqi3 qqi4 qqi5
                         let qq2 := Ray.energy (M e live s)
                         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
                         let qq6 := Q 505000000
                         let qq7 := Scale.R.val (Scale.res H qq6)
                         let qq8 := Tropic.Step.zero qq5
                         let qq10 := qq6 - qq7
                         have qq11 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
                         let qq12 := Tropic.Step.one qq5
                         have qq13 := @Iff.mp _ (¬Tropic.Cmp qq5 qq6 (Q 509000000) qq12) (@Iff.refl _) (Q_gap qq11)
                         have qq14 := Tropic.Step.cmp_link qq5 (Scale.v polish) (Q 509000000) qq12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq13)
                         let qq15 := Tropic.Step.two qq5
                         let qq16 := Q 503500000
                         let qq17 := Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq15 qq16) qq6) (Q 509000000)
                         let qq18 := Tropic.Mag.join qq5 qq17 (Scale.v H)
                         have qq19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq5 qq18)
                         have qq20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq19)
                         let qq21 := Tropic.Step.cost qq5 qq7
                         let qq22 := Scale.R.val qq2
                         let qq23 := Scale.R.val (Ray.energy (M d live s))
                         let qq24 := cost * qq23
                         let qq25 := Scale.R.val (Scale.res G qq6)
                         let qq26 := qq6 - qq25
                         have qq27 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 6 (Tropic.Step.cost qq5 qq16) 13 rfl rfl
                         have qq28 := Tropic.Mag.marked _ _ _ _ _ qq27 (Tropic.Mag.rightMark _ _ _ _ qq20)
                         have qq31 := fun (qq29 : Tropic.Good qq5 false false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq5 true true qq16) (Tropic.Op.ltNot qq5 qq8 qq16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq5 qq16 true qq29)
                         have qq32 := Tropic.Mag.weak _ _ _ qq15 _ _ (@Tropic.spot_intro qq5 _ 5 qq16 13 rfl rfl) _ _ qq27 (Tropic.Step.cost_lb qq5 qq16) qq31 (Tropic.Mag.leftMark _ _ _ _ qq20)
                         have qq33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ (@Tropic.spot_intro qq5 _ 4 qq12 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ qq28 _ qq32)
                         have qq34 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 4 qq12 13 rfl rfl
                         have qq35 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 5 qq16 13 rfl rfl
                         have qq36 := @Iff.mp _ (¬Tropic.Cmp qq5 qq15 qq16 qq12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have qq37 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6)
                                                              fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16) (Tropic.fork qq5 7 (fun h =>
                                                              Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h => Tropic.Step.cost qq5 (Q 509000000))
                           (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25) fun h => qq23) (Tropic.fork qq5 16
                           (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 5))))))) 13 rfl rfl
                         have qq38 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq35 qq36 qq14 _ qq33 qq37
                         have qq39 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 505000000 rfl
                         have qq40 := @Iff.mp _ (¬Tropic.Cmp qq5 qq16 qq6 qq12) (@Iff.refl _) (Q_gap qq39)
                         have qq41 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 3 qq6 13 rfl rfl
                         have qq42 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 2 (Tropic.Step.cost qq5 qq6) 13 rfl rfl
                         have qq43 := Tropic.Mag.weak _ _ _ qq15 _ _ qq41 _ _ qq42 (Tropic.Step.cost_lb qq5 qq6) (Tropic.Step.cmp_z _ _ _ _ qq40) (Tropic.Mag.leftMark _ _ _ _ qq20)
                         have qq44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 _ qq18 qq6 _ (@Tropic.spot_intro qq5 _ 2 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq5 qq18 _ qq6 (Tropic.Mag.leftMark _ _ _ _ qq19))) _ qq43
                         have qq45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq18 _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ qq44
                         have qq46 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6)
                                                              fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16) (Tropic.fork qq5 7 (fun h =>
                                                              Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h => Tropic.Step.cost qq5 (Q 509000000))
                           (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25) fun h => qq23) (Tropic.fork qq5 16
                           (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 13 3))))))) 13 rfl rfl
                         have qq47 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq40 qq14 _ qq45 qq46
                         have qq48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq18 _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ qq18 _ (@Tropic.Mag.marked qq5 _ qq18 _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl)
                           (@Tropic.Mag.rightMark qq5 qq18 _ _ qq19)) _ (@Tropic.Mag.weak qq5 _ qq18 qq15 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq5 _)
                           (Tropic.Step.cmp_z _ _ _ _ qq13) (Tropic.Mag.leftMark _ _ _ _ qq20)))
                         have qq49 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) qq13 qq14 _ qq48 (@Tropic.checked qq5 _ _ 13 rfl rfl)
                         have qq50 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq38 qq47) qq49
                         have qq51 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
                         have qq52 := @Iff.mp _ (¬Tropic.Cmp qq5 (Q 509000000) (Q 510000000) qq12) (@Iff.refl _) (Q_gap qq51)
                         have qq53 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq5 qq18)
                         have qq54 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 11 _ 13 rfl rfl) _ _ qq34 (@tall _ qqi2) (Tropic.Step.cmp_z _ _ _ _ qq52) qq53
                         have qq55 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                 Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                 (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 11 (Q 510000000) 13 rfl rfl
                         have qq56 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6)
                                                              fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16) (Tropic.fork qq5 7 (fun h =>
                                                              Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h => Tropic.Step.cost qq5 (Q 509000000))
                           (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25) fun h => qq23) (Tropic.fork qq5 16
                           (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11))))) 13 rfl rfl
                         have qq57 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq55 qq52 qq14 _ qq54 qq56
                         have qq60 := fun (qq58 : ¬Tropic.Cmp qq5 (Scale.v H) qq6 qq12) => have qq59 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq50 qq57)
                           (@Tropic.Mag.forceOut qq5 _ qq18 _ qq12 _ qq34 qq6 _ qq41 qq58 qq14 _ qq45 qq46) :); (Tropic.Mag.finish _ _ qq59 :)
                         have qq61 := Tropic.Op.impApp _ _ (@Scale.res_approx H qq6) (Classical.byContradiction qq60)
                         have qq62 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v H) qq12 qq10) (@Iff.refl _) qq61
                         have qq66 := fun (qq9 : Tropic.Promo qq5 true qq6 qq10) => have qq63 := (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq9) (Tropic.Step.cmp_z _ _ _ _ qq40) :);
                           have qq64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 12 qq10 13 rfl rfl) _ _ qq34 qq62 qq63 _ (@Tropic.Mag.plus qq5 _ qq18 _
                           (@Tropic.Mag.strong qq5 _ qq18 qq16 qq12 _ qq34 qq6 _ qq41 qq40 qq14) _ (@Tropic.Mag.weak qq5 _ qq18 qq15 qq6 _ qq41 qq10 _ (@Tropic.spot_intro qq5 _ 12 qq10 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq9)
                           (Tropic.Step.cmp_z _ _ _ _ qq40) (Tropic.Mag.leftMark _ _ _ _ qq20))) (@Tropic.checked qq5 _ _ 13 rfl rfl) :); have qq65 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq50 qq57) qq64 :);
                           (Tropic.Mag.finish _ _ qq65 :)
                         let qq67 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
                         let qq68 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) qq67
                         let qq69 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) qq68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq70 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq68
                         have qq71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq72 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq71 qq70
                         have qq73 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq6 qq7) (Tropic.X.NF.atom qq5 qq6) (Tropic.X.NF.atom qq5 qq7) qq72
                         have qq74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq75 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
                         have qq76 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq74 qq71 qq75
                         have qq77 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack qq5 qq6 true qq10 qq69 qq73 qq66) qq76
                         have qq79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) qq67)
                         have qq81 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq71 qq80
                         have qq83 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) qq67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq86 := fun (qq3 : ¬Tropic.Promo qq5 true qq6 qq7) => have qq78 := (Tropic.X.D.lack qq5 qq6 true qq7 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                           (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 qq7) qq3 :); have qq82 := (Tropic.X.D.plus _ _ _ _ _ _
                           (Tropic.X.D.negate _ _ _ _ _ qq78 qq79) qq77 qq81 :); have qq84 := (Tropic.X.D.doneNeg _ _ _ _ _ qq82 (Tropic.X.NF.atom qq5 qq6) qq83 :);
                           (@Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 qq8 qq6) (@And.left _ _ (@Q_large _)) qq84 :)
                         have qq88 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq15 qq16) qq6) (Scale.v polish))
                         have qq89 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq88)
                         have qq90 := Tropic.Mag.marked _ _ _ _ _ qq27 (Tropic.Mag.rightMark _ _ _ _ qq89)
                         have qq91 := Tropic.Mag.plus _ _ _ _ qq90 _ (@Tropic.Mag.weak qq5 _ _ qq15 qq16 _ qq35 _ _ qq27 (Tropic.Step.cost_lb qq5 qq16) qq31 (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89))
                         have qq92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ qq91
                         have qq93 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq35 qq36 qq14 _ qq92 qq37
                         have qq94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ qq6 _ qq42 (@Tropic.Mag.rightMark qq5 _ _ qq6
                           (Tropic.Mag.leftMark _ _ _ _ qq88))) _ (@Tropic.Mag.weak qq5 _ _ qq15 qq6 _ qq41 _ _ qq42 (Tropic.Step.cost_lb qq5 qq6) (Tropic.Step.cmp_z _ _ _ _ qq40) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89)))
                         have qq95 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq40 qq14 _ qq94 qq46
                         have qq96 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) qq13 qq14 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) qq12 _ qq34 (@And.right _ _
                           (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq13) (@Tropic.Mag.rightMark qq5 _ _ _ qq88)) (@Tropic.checked qq5 _ _ 13 rfl rfl)
                         have qq97 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq93 qq95) qq96
                         let qq100 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq22
                         let qq110 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq23 (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
                         have qq111 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))
                         have qq112 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq5) cost _ _ _ 1 qq111
                         have qq113 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq112 (@Eq.refl Bool true)
                         have qq114 := Tropic.X.NF.mul qq5 cost qq23 qq24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) qq110
                           (@Eq.refl (Hy ℝ) qq24) (Tropic.X.NF.atom qq5 cost) (Tropic.X.NF.atom qq5 qq23) qq113
                         have qq116 := Tropic.Mag.weak _ _ _ qq15 _ _ qq35 _ _ qq27 (Tropic.Step.cost_lb qq5 qq16) qq31 (@Tropic.Mag.leftMark qq5 _ qq15 qq25 (@Tropic.Mag.leftMark qq5 _ _ qq16 (@Tropic.Mag.rootMark qq5 _)))
                         have qq117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq5 _ _ qq16 _ qq27 (@Tropic.Mag.rightMark qq5 _ _ qq16 (@Tropic.Mag.rootMark qq5 _))) _ qq116
                         have qq118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ qq117
                         have qq119 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq35 qq36 qq14 _ qq118 qq37
                         have qq122 := fun (qq120 : Tropic.Cmp qq5 qq25 qq12 qq23) => Iff.mp (@Iff.refl _) (@Iff.mp _ _ (@Ray.near_zero G κ C _ _ _) (@mean G qqi1 κ C _ d h p _ s)) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) qq120)
                         have qq130 := fun (qq128 : Tropic.Good qq5 false false qq21) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq128)
                         have qq134 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                  Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                  (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 0 qq21 13 rfl rfl
                         have qq136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq5 _ qq15 qq15 qq7 _ (@Tropic.spot_intro qq5 _ 1 qq7 13 rfl rfl) qq21 _ qq134 (@Tropic.Step.cost_lb qq5 qq7) (@Tropic.Step.cmp_link qq5 qq15 qq6 qq7
                           (@Tropic.Step.promo_cmp qq5 qq6 qq7 _ (Classical.byContradiction qq86)) (Tropic.Step.cmp_z _ _ _ _ qq40)) (Tropic.Mag.rootMark qq5 qq15)) _ (@Tropic.Mag.weak qq5 _ qq15 qq15 qq6 _ qq41 qq7 _
                           (@Tropic.spot_intro qq5 _ 1 qq7 13 rfl rfl) (@Tropic.Step.promo_cmp qq5 qq6 qq7 _ (Classical.byContradiction qq86)) (Tropic.Step.cmp_z _ _ _ _ qq40) (Tropic.Mag.rootMark qq5 qq15))
                         have qq137 := @Iff.mp _ (¬Tropic.Cmp qq5 qq15 qq6 qq12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have qq138 := Tropic.checked qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h => Tropic.Step.cost qq5 qq6)
                                                               fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16) (Tropic.fork qq5 7 (fun h =>
                                                               Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h => Tropic.Step.cost qq5 (Q 509000000))
                           (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25) fun h => qq23) (Tropic.fork qq5 16
                           (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
                         have qq140 := fun (qq127 : Tropic.Cmp qq5 qq15 qq21 qq12) => have qq131 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq21 13 rfl rfl) _ _ qq34 qq127 qq130 (Tropic.Mag.rootMark qq5 qq15) :);
                           have qq132 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq15 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34))) _ qq131 :); have qq133 := (Tropic.Mag.forceMark _ _ _ _ _
                           (@Tropic.spot_intro qq5 _ 0 qq21 13 rfl rfl) _ qq132 (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true)) :); have qq135 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq15 _
                           (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (Tropic.Mag.marked _ _ _ _ _ qq134 qq133) :); have qq139 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq137 qq14 _ (Tropic.Mag.plus _ _ _ _ qq135 _ qq136) qq138 :);
                           (Tropic.Mag.finish _ _ qq139 :)
                         have qq141 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                  Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                  (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 1 qq7 13 rfl rfl
                         have qq142 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq15 qq25) qq16)
                         have qq143 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq142)
                         have qq144 := Tropic.Mag.weak _ _ _ qq15 _ _ qq134 _ _ qq141 (Tropic.Step.cost_ub _ _ qq140) qq130 qq143
                         have qq145 := Tropic.Mag.plus _ _ _ _ qq144 _ (@Tropic.Mag.marked qq5 _ _ qq25 _ (@Tropic.spot_intro qq5 _ 13 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq5 _ qq15 qq25 (Tropic.Mag.leftMark _ _ _ _ qq142)))
                         have qq148 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq86)
                         have qq149 := Tropic.Step.cmp_link _ qq15 _ _ qq148 (Tropic.Step.cmp_z _ _ _ _ qq40)
                         have qq151 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ qq18 _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34))) _ (@Tropic.Mag.scaleLB qq5 _ qq18 qq7 _ qq134)
                         have qq155 := fun (qq147 : Tropic.Promo qq5 false qq7 qq10) => have qq150 := (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq147) qq149 :); have qq152 := (Tropic.Mag.plus _ _ _ _ qq151 _
                           (@Tropic.Mag.plus qq5 _ qq18 _ (@Tropic.Mag.weak qq5 _ qq18 qq15 qq21 _ qq134 qq7 _ qq141 (Tropic.Step.cost_ub _ _ qq140) qq130 (Tropic.Mag.leftMark _ _ _ _ qq20)) _
                           (@Tropic.Mag.weak qq5 _ qq18 qq15 qq7 _ qq141 qq10 _ (@Tropic.spot_intro qq5 _ 12 qq10 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq147) qq149 (Tropic.Mag.leftMark _ _ _ _ qq20))) :);
                           have qq153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 12 qq10 13 rfl rfl) _ _ qq34 qq62 qq150 _ qq152 (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true)) :);
                           have qq154 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq50 qq57) qq153 :); (Tropic.Mag.finish _ _ qq154 :)
                         have qq157 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 qq17 (Scale.v G))
                         have qq158 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq157)
                         have qq159 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq158)
                         have qq160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq27 qq159) _ (@Tropic.Mag.weak qq5 _ _ qq15 qq16 _ qq35 _ _ qq27 (Tropic.Step.cost_lb qq5 qq16) qq31 (@Tropic.Mag.leftMark qq5 _ qq15 qq16
                           (Tropic.Mag.leftMark _ _ _ _ qq158)))
                         have qq161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ qq160
                         have qq162 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq35 qq36 qq14 _ qq161 qq37
                         have qq163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ qq6 _ qq42 (@Tropic.Mag.rightMark qq5 _ _ qq6 qq158)) _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq6 _ qq41 _ _ qq42 (Tropic.Step.cost_lb qq5 qq6) (Tropic.Step.cmp_z _ _ _ _ qq40) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 (Tropic.Mag.leftMark _ _ _ _ qq158))))
                         have qq164 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq40 qq14 _ qq163 qq46
                         have qq165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl)
                           (@Tropic.Mag.rightMark qq5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq157))) _ (@Tropic.Mag.weak qq5 _ _ qq15 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl)
                           (@Tropic.Step.cost_lb qq5 _) (Tropic.Step.cmp_z _ _ _ _ qq13) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 (Tropic.Mag.leftMark _ _ _ _ qq158))))
                         have qq166 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) qq13 qq14 _ qq165 (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true))
                         have qq167 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq162 qq164) qq166
                         have qq168 := Tropic.Mag.joinOut _ _ _ _ qq167 (@Tropic.Mag.forceOut qq5 _ _ _ qq12 _ qq34 _ _ qq55 qq52 qq14 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ qq55 qq12 _ qq34 (@tall G qqi1) (Tropic.Step.cmp_z _ _ _ _ qq52)
                           (@Tropic.Mag.rightMark qq5 _ qq17 _ qq157)) qq56)
                         have qq170 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 (Tropic.Mag.join qq5 qq15 qq16) qq6) (Scale.v G)) (Q 509000000))
                         have qq171 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq170)
                         have qq172 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq171)
                         have qq173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq27 qq172) _ (@Tropic.Mag.weak qq5 _ _ qq15 qq16 _ qq35 _ _ qq27 (Tropic.Step.cost_lb qq5 qq16) qq31 (@Tropic.Mag.leftMark qq5 _ qq15 qq16
                           (Tropic.Mag.leftMark _ _ _ _ qq171)))
                         have qq174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ qq173
                         have qq175 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq35 qq36 qq14 _ qq174 qq37
                         have qq176 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ qq6 _ qq42 (@Tropic.Mag.rightMark qq5 _ _ qq6 qq171)) _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq6 _ qq41 _ _ qq42 (Tropic.Step.cost_lb qq5 qq6) (Tropic.Step.cmp_z _ _ _ _ qq40) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 (Tropic.Mag.leftMark _ _ _ _ qq171))))
                         have qq177 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq40 qq14 _ qq176 qq46
                         have qq178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.marked qq5 _ _ _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl)
                           (@Tropic.Mag.rightMark qq5 _ _ _ qq170)) _ (@Tropic.Mag.weak qq5 _ _ qq15 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 10 _ 13 rfl rfl) (@Tropic.Step.cost_lb qq5 _)
                           (Tropic.Step.cmp_z _ _ _ _ qq13) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 (Tropic.Mag.leftMark _ _ _ _ qq171))))
                         have qq179 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 7 _ 13 rfl rfl) qq13 qq14 _ qq178 (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true))
                         have qq180 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq175 qq177) qq179
                         have qq183 := fun (qq169 : ¬Tropic.Cmp qq5 (Scale.v G) qq6 qq12) => have qq181 := (Tropic.Mag.joinOut _ _ _ _ qq180 (@Tropic.Mag.forceOut qq5 _ _ _ qq12 _ qq34 qq6 _ qq41 qq169 qq14 _ qq176 qq46) :);
                           have qq182 := (Tropic.Mag.joinOut _ _ _ _ qq181 (@Tropic.Mag.forceOut qq5 _ _ _ qq12 _ qq34 _ _ qq55 qq52 qq14 _ (@Tropic.Mag.weak qq5 _ _ _ _ _ qq55 qq12 _ qq34 (@tall G qqi1) (Tropic.Step.cmp_z _ _ _ _ qq52)
                           (@Tropic.Mag.rightMark qq5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq170))) qq56) :); (Tropic.Mag.finish _ _ qq182 :)
                         have qq184 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq6) (Classical.byContradiction qq183)
                         have qq185 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq12 qq26) (@Iff.refl _) qq184
                         have qq187 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq5 qq17 (Scale.v G)) _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34))
                         have qq188 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join qq5 qq17 (Scale.v G)) _ _ qq134
                         have qq192 := fun (qq156 : Tropic.Promo qq5 true qq7 qq26) => have qq186 := (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq156) qq149 :); have qq189 := (Tropic.Mag.plus _ _ _ _
                           (Tropic.Mag.plus _ _ _ _ qq187 _ qq188) _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.weak qq5 _ _ qq15 qq21 _ qq134 qq7 _ qq141 (Tropic.Step.cost_ub _ _ qq140) qq130 (@Tropic.Mag.leftMark qq5 _ qq15 qq16
                           (Tropic.Mag.leftMark _ _ _ _ qq158))) _ (@Tropic.Mag.weak qq5 _ _ qq15 qq7 _ qq141 qq26 _ (@Tropic.spot_intro qq5 _ 18 qq26 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq156) qq149
                           (@Tropic.Mag.leftMark qq5 _ qq15 qq16 (Tropic.Mag.leftMark _ _ _ _ qq158)))) :); have qq190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 18 qq26 13 rfl rfl) _ _ qq34 qq185 qq186 _ qq189
                           (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq168 qq190) :)
                         have qq193 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq194 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq193 qq70
                         have qq195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq6 qq25) (Tropic.X.NF.atom qq5 qq6) (Tropic.X.NF.atom qq5 qq25) qq194
                         have qq196 := Tropic.X.D.lack qq5 qq7 true qq26 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) qq68 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq25
                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))) qq195 qq192
                         have qq197 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq74 qq193 qq75
                         have qq198 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
                         have qq199 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                           (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq25
                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))))
                         have qq200 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq74 qq198 qq199
                         have qq201 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq73 qq155) (Tropic.X.D.negate _ _ _ _ _ qq196 qq197) qq200
                         have qq203 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq204 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq193 qq204
                         have qq209 := fun (qq146 : ¬Tropic.Promo qq5 true qq7 qq25) => have qq202 := (Tropic.X.D.lack qq5 qq7 true qq25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                           (Tropic.X.NF.setup qq5) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 qq25) qq146 :); have qq206 := (Tropic.X.D.plus _ _ _ _ _ _
                           (Tropic.X.D.negate _ _ _ _ _ qq202 qq203) qq201 qq205 :); have qq207 := (Tropic.X.D.doneNeg _ _ _ _ _ qq206 (Tropic.X.NF.atom qq5 qq7) qq71 :);
                           (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq86) qq207 :)
                         have qq210 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq209)
                         have qq211 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                  Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                  (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 14 qq25 13 rfl rfl
                         have qq212 := Tropic.spot_intro qq5 ({ base := 13, env := Tropic.fork qq5 8 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq21) fun h => qq7) (Tropic.fork qq5 2 (fun h =>
                                                                  Tropic.Step.cost qq5 qq6) fun h => qq6)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq12) fun h => qq16) (Tropic.fork qq5 6 (fun h => Tropic.Step.cost qq5 qq16)
                                                                  (Tropic.fork qq5 7 (fun h => Q 509000000) fun h => max (qq22 - qq24) 0)))) (Tropic.fork qq5 13 (Tropic.fork qq5 10 (Tropic.fork qq5 9 (fun h => qq22) fun h =>
                           Tropic.Step.cost qq5 (Q 509000000)) (Tropic.fork qq5 11 (fun h => Q 510000000) (Tropic.fork qq5 12 (fun h => qq10) fun h => Tropic.Step.cost qq5 qq25))) (Tropic.fork qq5 15 (Tropic.fork qq5 14 (fun h => qq25)
                           fun h => qq23) (Tropic.fork qq5 16 (fun h => cost) (Tropic.fork qq5 17 (fun h => qq24) fun h => qq26)))) }) 13 (Tropic.Step.cost qq5 qq25) 13 rfl rfl
                         have qq213 := Tropic.Mag.weak _ _ _ qq15 _ _ qq211 _ _ qq212 (Tropic.Step.cost_lb qq5 qq25) (Tropic.Step.cmp_link _ qq15 _ _ qq210 qq149) qq143
                         have qq214 := Tropic.Mag.plus _ _ _ _ qq213 _ (@Tropic.Mag.weak qq5 _ _ qq15 qq7 _ qq141 qq25 _ qq211 qq210 qq149 qq143)
                         have qq215 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq21 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq145 _ qq214) (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true))
                         have qq226 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34)) _ (@Tropic.Mag.marked qq5 _ _ qq7 _ qq134 qq215)) _ (@Tropic.Mag.plus qq5 _ _ _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq7 _ qq141 qq21 _ qq134 (@Tropic.Step.cost_lb qq5 qq7) qq149 qq143) _ (@Tropic.Mag.weak qq5 _ _ qq15 qq6 _ qq41 qq7 _ qq141 qq148 (Tropic.Step.cmp_z _ _ _ _ qq40) qq143))
                         have qq227 := Tropic.Mag.forceOut _ _ _ _ _ _ qq34 _ _ qq41 qq40 qq14 _ qq226 qq138
                         have qq231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq23 (nat_lit 1) (@Cash.Proof.eps
                           (Hy ℝ) (Tropic.X.NF.setup qq5)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq232 := Tropic.Op.subRow qq5 (max (qq22 - qq24) 0) (qq22 - qq24)
                         have qq233 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) cost (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq23 (nat_lit 1) (@Cash.Proof.eps
                           (Hy ℝ) (Tropic.X.NF.setup qq5)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq234 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq235 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq233 qq234
                         have qq236 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq22 qq24) (Tropic.X.NF.atom qq5 qq22) qq114 qq235
                         have qq237 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq22 - qq24) 0) (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
                         have qq238 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq231 qq237
                         have qq239 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have qq240 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq22 - qq24) 0) (nat_lit 1)
                           (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
                         have qq241 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq238 qq239 qq240
                         have qq242 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq232 (Tropic.X.NF.atom qq5 (max (qq22 - qq24) 0)) qq236 qq241
                         have qq243 := Tropic.X.D.good _ true qq22 false _ _ qq242 (@Tropic.Op.maxX qq5 _ qq8)
                         have qq245 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq22 - qq24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩)
                           (⟨0, 1, 0⟩) rfl
                         have qq246 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq5) qq110
                         have qq247 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) (max (qq22 - qq24) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩)
                           (⟨1, 0, 0⟩) rfl
                         have qq248 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq247 qq246
                         have qq249 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq5) qq110 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq250 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq248 qq249
                         have qq252 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq253 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq233 qq252
                         have qq257 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have qq259 := Tropic.X.D.good qq5 true qq100 false qq22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5)))) (Tropic.X.NF.atom qq5 qq22) (@Iff.mp _ _ (@RTrop.le H _ qq2) (@Ray.energy_nonneg H μ B D _))
                         have qq260 := Tropic.X.NF.sub qq5 qq8 qq22 qq100 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22
                           (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5)))) (Tropic.Op.subRow qq5 qq8 qq22) rfl (Tropic.X.NF.atom qq5 qq22) qq239
                         have qq273 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup qq5))))
                         have qq274 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq83 qq273
                         have qq278 := fun (qq1 : ¬Much (jGoal H) qq2 1) => have qq103 := (fun (qq102 : ¬Grow (jGoal H) 1 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq102) :); have qq104 := (@Iff.mp _ (Tropic.Cmp qq5 qq7 qq12 qq22)
                           (@RTrop.grow H (jGoal H) 1 qq2) (Classical.byContradiction qq103) :); have qq106 := (fun (qq101 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) qq22) => Tropic.Step.cmp_link _ _ _ _ qq104 qq14 (@Iff.mp _ _
                           (@Tropic.Op.eqZero qq5 qq22) qq101) :); have qq107 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 qq2) (Iff.mpr (@Iff.refl _) qq106) :); have qq109 := (fun (qq99 : ¬Tropic.Cmp qq5 (Scale.v H) qq12 qq100) => @Iff.mp _
                           (¬¬Grow (Scale.v H) 1 qq100) (@Iff.refl _) qq107 (@Iff.mpr _ _ (@Iff.refl _) qq99) :); have qq216 := (Tropic.Mag.weak _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 9 qq22 13 rfl rfl) qq104 qq14 qq215 :);
                           have qq217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.negUnit qq5 _ _ (@Tropic.Mag.ofOne qq5 _ _ qq34))) _ qq216 :); have qq229 := (fun (qq115 : Tropic.Promo qq5 true qq22 qq24) =>
                           have qq126 := (fun (qq123 : Tropic.Good qq5 false false qq23) => have qq124 := (Tropic.Step.prod_right qq5 cost qq23 qq24 rfl qq123 :); (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq115)
                           (Tropic.Step.cmp_link _ _ _ _ qq104 qq14) qq124 :) :); have qq221 := (fun (qq218 : Tropic.Good qq5 false false cost) => have qq219 := (Tropic.Step.prod_left qq5 cost qq23 qq24 rfl qq218 :);
                           (Tropic.Step.cmp_link _ qq15 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq115) (Tropic.Step.cmp_link _ _ _ _ qq104 qq14) qq219 :) :); have qq222 := (Tropic.Mag.weak _ _ _ _ _ _
                           (@Tropic.spot_intro qq5 _ 16 cost 13 rfl rfl) _ _ qq34 n qq221 (@Tropic.Mag.rightMark qq5 _ _ qq16 qq142) :); have qq223 := (Tropic.Mag.plus _ _ _ _ qq222 _ (@Tropic.Mag.weak qq5 _ _ qq15 qq22 _
                           (@Tropic.spot_intro qq5 _ 9 qq22 13 rfl rfl) qq24 _ (@Tropic.spot_intro qq5 _ 17 qq24 13 (@Eq.refl (Hy ℝ) qq24) rfl) (Tropic.Step.promo_cmp _ _ _ _ qq115) (Tropic.Step.cmp_link _ _ _ _ qq104 qq14) qq143) :);
                           have qq224 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq5 _ _ _ (@Tropic.Mag.ofMul qq5 _ cost _ (@Tropic.spot_intro qq5 _ 16 cost 13 rfl rfl) qq23 _ (@Tropic.spot_intro qq5 _ 15 qq23 13 rfl rfl) qq24 _
                           (@Tropic.spot_intro qq5 _ 17 qq24 13 (@Eq.refl (Hy ℝ) qq24) rfl) (@Eq.refl (Hy ℝ) qq24) (@Tropic.Step.cmp_link qq5 qq15 qq22 qq24 (Tropic.Step.promo_cmp _ _ _ _ qq115)
                           (Tropic.Step.cmp_link _ _ _ _ qq104 qq14)))) _ qq223 :); have qq225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 15 qq23 13 rfl rfl) _ _ qq34 qq122 qq126 _ (Tropic.Mag.plus _ _ _ _ qq217 _ qq224)
                           (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true)) :); have qq228 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq119 qq225) qq227 :); (Tropic.Mag.finish _ _ qq228 :) :);
                           have qq230 := (Tropic.X.D.lack qq5 qq22 true qq24 qq110 qq114 qq229 :); have qq263 := (fun (qq98 : ¬Tropic.Cmp qq5 qq15 qq22 (max (qq22 - qq24) 0)) => have qq244 := (Tropic.X.D.small _ true _ true _ _
                           (Tropic.X.NF.atom qq5 (max (qq22 - qq24) 0)) qq98 :); have qq251 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq244 qq245) qq243 qq250 :); have qq254 := (Tropic.X.D.plus _ _ _ _ _ _
                           (Tropic.X.D.negate _ _ _ _ _ qq230 qq231) qq251 qq253 :); have qq255 := (Tropic.X.D.doneNeg _ _ _ _ _ qq254 (Tropic.X.NF.atom qq5 qq22) qq239 :); have qq256 := (Tropic.X.D.good qq5 true qq100 true qq22
                           (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
                           (Tropic.X.NF.atom qq5 qq22) qq255 :); have qq258 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq256 qq257) (@Tropic.X.NF.sub qq5 qq8 qq22 qq100 _ _ _ (@Tropic.Op.subRow qq5 qq8 qq22) rfl
                           (Tropic.X.NF.atom qq5 qq22) qq239) :); have qq261 := (Tropic.Step.sign_zero _ _ qq258 (Tropic.X.D.doneNeg _ _ _ _ _ qq259 qq260 qq257) :); (Tropic.Step.cmp_link _ _ _ _
                           (Classical.byContradiction qq109) qq14 qq261 :) :); have qq264 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq263) (Tropic.Step.cmp_link _ _ _ _ qq104 qq14) :); have qq271 := (fun
                           (qq87 : Tropic.Cmp qq5 qq15 qq7 qq6) => have qq265 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq5 _ _ _ (@Tropic.Mag.weak qq5 _ _ qq15 qq21 _ qq134 qq7 _ qq141 (Tropic.Step.cost_ub _ _ qq140) qq130
                           (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89)) _ (@Tropic.Mag.marked qq5 _ _ qq6 _ qq42 (@Tropic.Mag.rightMark qq5 _ _ qq6 (Tropic.Mag.leftMark _ _ _ _ qq88)))) _ (@Tropic.Mag.plus qq5 _ _ _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq6 _ qq41 _ _ qq42 (Tropic.Step.cost_lb qq5 qq6) (Tropic.Step.cmp_z _ _ _ _ qq40) (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89)) _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq7 _ qq141 qq6 _ qq41 qq87 qq149 (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89))) :); have qq266 := (Tropic.Mag.forceMark _ _ _ _ _ qq134 _ qq265 (@Tropic.checked qq5 _ _ 13 rfl
                           (@Eq.refl Bool true)) :); have qq267 := (Tropic.Mag.weak _ _ _ _ _ _ qq34 _ _ (@Tropic.spot_intro qq5 _ 9 qq22 13 rfl rfl) qq104 qq14 qq266 :); have qq268 := (Tropic.Mag.plus _ _ _ _ qq267 _
                           (@Tropic.Mag.weak qq5 _ _ qq15 qq22 _ (@Tropic.spot_intro qq5 _ 9 qq22 13 rfl rfl) _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl) (Classical.byContradiction qq263) (Tropic.Step.cmp_link _ _ _ _ qq104 qq14)
                           (@Tropic.Mag.leftMark qq5 _ qq15 qq16 qq89)) :); have qq269 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq5 _ 8 _ 13 rfl rfl) _ _ qq34 (@Iff.mp _ _ (@Iff.refl _) this) qq264 _ qq268
                           (@Tropic.checked qq5 _ _ 13 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq97 qq269) :) :); have qq272 := (Tropic.X.D.small qq5 true qq7 true qq6 qq68
                           (Tropic.X.NF.atom qq5 qq6) qq271 :); have qq275 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq272 qq74) (Tropic.X.D.lack _ _ _ _ _ qq73 qq155) qq274 :);
                           have qq276 := (Tropic.X.D.doneNeg _ _ _ _ _ qq275 (Tropic.X.NF.atom qq5 qq7) qq71 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction qq86) qq276 :)
                         exact Classical.byContradiction qq278)
  · refine Ray.Near.trans ?_ (b.sent k m)
    have : ((e.Vane live plus).d2 (e.Vane spare plus)).val ≤ₐ[polish.v]
        cost * ((d.Vane live plus).d2 (d.Vane spare plus)).val :=
      t.distance _ _ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5
     have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
     let qq5 := Q 503000000
     let qq6 := Tropic.Step.zero qq4
     have qq8 := fun (qq2 : Tropic.Good qq4 false false qq5) => @Iff.mp (0 < qq5) (¬Tropic.Good qq4 true true qq5) (Tropic.Op.ltNot qq4 qq6 qq5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq5 true qq2)
     let qq9 := Scale.v accuracy
     let qq10 := Tropic.Step.one qq4
     have qq11 := Tropic.Step.cmp_link qq4 qq9 qq5 qq10 (@And.right _ _ (@QS_cmp _)) qq8
     let qq12 := Tropic.Step.two qq4
     let qq13 := Q 503500000
     let qq14 := Q 505000000
     let qq15 := Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq12 qq13) qq14
     let qq16 := Tropic.Mag.join qq4 qq15 (Q 509000000)
     have qq17 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 qq16 (Scale.v H))
     have qq18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq17)
     have qq19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq18)
     let qq20 := Scale.R.val (Scale.res H qq9)
     let qq21 := qq9 - qq20
     let qq22 := Tropic.Step.cost qq4 qq20
     let qq23 := Tropic.Step.cost qq4 qq9
     let qq24 := Ray.d2 (Vane e live plus) (Vane e spare plus)
     let qq25 := Scale.R.val qq24
     let qq26 := Scale.R.val (Ray.d2 (Vane d live plus) (Vane d spare plus))
     let qq27 := cost * qq26
     let qq28 := Scale.R.val (Scale.res G qq14)
     let qq29 := qq14 - qq28
     have qq30 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 2 (Tropic.Step.cost qq4 qq13) 13 rfl rfl
     have qq31 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 503500000 rfl
     have qq32 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq13 qq10) (@Iff.refl _) (Q_gap qq31)
     have qq33 := Tropic.Mag.weak _ _ _ qq12 _ _ (@Tropic.spot_intro qq4 _ 1 qq13 13 rfl rfl) _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 (Tropic.Mag.leftMark _ _ _ _ qq18))
     have qq34 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq30 qq19) _ qq33
     have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 0 qq10 13 rfl rfl))) _ qq34
     have qq36 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 0 qq10 13 rfl rfl
     have qq37 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 1 qq13 13 rfl rfl
     have qq38 := @Iff.mp _ (¬Tropic.Cmp qq4 qq12 qq13 qq10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have qq39 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13) (Tropic.fork qq4 3
                                          (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 (Q 509000000)) fun h =>
                                          Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h => qq9) fun h => qq23)
       (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27)) (Tropic.fork qq4 19
       (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 1))))))) 13 rfl rfl
     have qq40 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq35 qq39
     have qq41 := @Nat.le_of_ble_eq_true (Nat.succ 503500000) 505000000 rfl
     have qq42 := @Iff.mp _ (¬Tropic.Cmp qq4 qq13 qq14 qq10) (@Iff.refl _) (Q_gap qq41)
     have qq43 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 3 qq14 13 rfl rfl
     have qq44 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 4 (Tropic.Step.cost qq4 qq14) 13 rfl rfl
     have qq45 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq18)
     have qq46 := Tropic.Mag.weak _ _ _ qq12 _ _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq4 qq14) (Tropic.Step.cmp_z _ _ _ _ qq42) qq45
     have qq47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ (@Tropic.spot_intro qq4 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq4 _ _ qq14 qq18)) _ qq46
     have qq48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq47
     have qq49 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13) (Tropic.fork qq4 3
                                          (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 (Q 509000000)) fun h =>
                                          Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h => qq9) fun h => qq23)
       (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27)) (Tropic.fork qq4 19
       (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 3))))))) 13 rfl rfl
     have qq50 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq48 qq49
     have qq51 := @Nat.le_of_ble_eq_true (Nat.succ 505000000) 509000000 rfl
     have qq52 := @Iff.mp _ (¬Tropic.Cmp qq4 qq14 (Q 509000000) qq10) (@Iff.refl _) (Q_gap qq51)
     have qq53 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 5 (Q 509000000) 13 rfl rfl
     have qq54 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 6 (Tropic.Step.cost qq4 (Q 509000000)) 13 rfl rfl
     have qq55 := Tropic.Mag.weak _ _ _ qq12 _ _ qq53 _ _ qq54 (Tropic.Step.cost_lb qq4 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ qq52) qq45
     have qq56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ (@Tropic.spot_intro qq4 _ 6 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq4 _ qq15 _ (Tropic.Mag.leftMark _ _ _ _ qq17))) _ qq55
     have qq57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq56
     have qq58 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13) (Tropic.fork qq4 3
                                          (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 (Q 509000000)) fun h =>
                                          Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h => qq9) fun h => qq23)
       (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27)) (Tropic.fork qq4 19
       (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 5))))))) 13 rfl rfl
     have qq59 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ qq57 qq58
     have qq60 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq40 qq50) qq59
     have qq61 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 510000000 rfl
     have qq62 := @Iff.mp _ (¬Tropic.Cmp qq4 (Q 509000000) (Q 510000000) qq10) (@Iff.refl _) (Q_gap qq61)
     have qq63 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 7 _ 13 rfl rfl) _ _ qq36 (@tall _ qqi2) (Tropic.Step.cmp_z _ _ _ _ qq62) (@Tropic.Mag.rightMark qq4 _ qq16 _ qq17)
     have qq64 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 7 (Q 510000000) 13 rfl rfl
     have qq65 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13) (Tropic.fork qq4 3
                                          (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 (Q 509000000)) fun h =>
                                          Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h => qq9) fun h => qq23)
       (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27)) (Tropic.fork qq4 19
       (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))) 13 rfl rfl
     have qq66 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq64 qq62 qq11 _ qq63 qq65
     let qq68 := Tropic.Mag.join qq4 qq12 qq5
     have qq69 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq68 qq13) qq14) (Q 509000000)) (Scale.v H))
     have qq70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq69)
     have qq71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq70)
     have qq72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq30 qq71) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq13 _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq5
       (@Tropic.Mag.leftMark qq4 _ qq68 qq13 (Tropic.Mag.leftMark _ _ _ _ qq70))))
     have qq73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq72
     have qq74 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq73 qq39
     have qq75 := Tropic.Mag.joinOut _ _ _ _ qq74 (@Tropic.Mag.forceOut qq4 _ _ qq5 qq10 _ qq36 qq13 _ qq37 qq32 qq11 _ qq73 qq39)
     have qq76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ qq44 (@Tropic.Mag.rightMark qq4 _ _ qq14 qq70)) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq4 qq14)
       (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13 (Tropic.Mag.leftMark _ _ _ _ qq70))))
     have qq77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq76
     have qq78 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq77 qq49
     have qq79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ qq54 (@Tropic.Mag.rightMark qq4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq69))) _ (@Tropic.Mag.weak qq4 _ _ qq12 _ _ qq53 _ _ qq54 (Tropic.Step.cost_lb qq4 (Q 509000000))
       (Tropic.Step.cmp_z _ _ _ _ qq52) (@Tropic.Mag.leftMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13 (Tropic.Mag.leftMark _ _ _ _ qq70))))
     have qq80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq79
     have qq81 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ qq80 qq58
     have qq82 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq75 qq78) qq81
     have qq83 := Tropic.Mag.joinOut _ _ _ _ qq82 (@Tropic.Mag.forceOut qq4 _ _ _ qq10 _ qq36 _ _ qq64 qq62 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq64 qq10 _ qq36 (@tall _ qqi2) (Tropic.Step.cmp_z _ _ _ _ qq62)
       (@Tropic.Mag.rightMark qq4 _ _ _ qq69)) qq65)
     have qq87 := fun (qq85 : Tropic.Good qq4 false false qq23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq85)
     have qq92 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                             (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                             (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h =>
       qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27))
       (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 13 qq5 13 rfl rfl
     have qq93 := @Iff.mp _ (¬Tropic.Cmp qq4 qq12 qq5 qq10) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have qq94 := Tropic.checked qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13) (Tropic.fork qq4 3
                                          (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4 (Q 509000000)) fun h =>
                                          Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11 (fun h => qq9) fun h => qq23)
       (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h => qq27)) (Tropic.fork qq4 19
       (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) 13 rfl rfl
     have qq96 := fun (qq84 : Tropic.Cmp qq4 qq12 qq23 qq10) => have qq88 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 12 qq23 13 rfl rfl) _ _ qq36 qq84 qq87 (Tropic.Mag.rootMark qq4 qq12) :);
       have qq89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq12 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ qq88 :); have qq90 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 12 qq23 13 rfl rfl) _ qq89 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq91 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 13 qq5 13 rfl rfl) _ _ qq36 (@And.right _ _ (@QS_cmp _)) qq8 qq90 :);
       have qq95 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq92 qq93 qq11 _ qq91 qq94 :); (Tropic.Mag.finish _ _ qq95 :)
     have qq97 := Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.cost_ub _ _ qq96) qq87
     have qq98 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) _ _ qq36 (@And.left _ _ (@QS_cmp _)) qq97 (@Tropic.Mag.rightMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13
       (Tropic.Mag.leftMark _ _ _ _ qq70)))
     have qq101 := fun (qq67 : ¬Tropic.Cmp qq4 (Scale.v H) qq9 qq10) => have qq99 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) qq67 qq11 _ qq98 (@Tropic.checked qq4 _ _ 13 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq83 qq99) :)
     have qq102 := Tropic.Op.impApp _ _ (@Scale.res_approx H qq9) (Classical.byContradiction qq101)
     have qq103 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v H) qq10 qq21) (@Iff.refl _) qq102
     have qq106 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 qq15 (Scale.v polish))
     have qq107 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq106)
     have qq108 := Tropic.Mag.marked _ _ _ _ _ qq30 (Tropic.Mag.rightMark _ _ _ _ qq107)
     have qq109 := Tropic.Mag.plus _ _ _ _ qq108 _ (@Tropic.Mag.weak qq4 _ _ qq12 qq13 _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 qq107))
     have qq110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq109
     have qq111 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq110 qq39
     have qq112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ qq44 (@Tropic.Mag.rightMark qq4 _ _ qq14
       (Tropic.Mag.leftMark _ _ _ _ qq106))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq4 qq14) (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 qq107)))
     have qq113 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq112 qq49
     have qq114 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq53 qq10 _ qq36 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq52) (@Tropic.Mag.rightMark qq4 _ qq15 _ qq106))
       (@Tropic.checked qq4 _ _ 13 rfl rfl)
     have qq115 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq111 qq113) qq114
     let qq118 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq25
     let qq128 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
     let qq129 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) qq128)
     have qq130 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq4) qq128
     have qq131 := @Cash.Proof.preL _ (Tropic.X.NF.setup qq4) cost _ _ _ 1 qq130
     have qq132 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq131 rfl
     have qq133 := Tropic.X.NF.mul qq4 cost qq26 qq27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq128) qq129 (@Eq.refl (Hy ℝ) qq27) (Tropic.X.NF.atom qq4 cost) (Tropic.X.NF.atom qq4 qq26) qq132
     have qq137 := Tropic.Mag.weak _ _ _ qq12 _ _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq28 (@Tropic.Mag.leftMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _)))
     have qq138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq13 _ qq30 (@Tropic.Mag.rightMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _))) _ qq137
     have qq139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq138
     have qq140 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq139 qq39
     have qq142 := @vane _ qqi1 _ _ _ qqi3 qqi4 qqi5 _ pos _ h p ev live spare plus
     have qq144 := fun (qq141 : Tropic.Cmp qq4 qq28 qq10 qq26) => Iff.mp (@Iff.refl _) qq142 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) qq141)
     have qq151 := fun (qq149 : Tropic.Good qq4 false false qq22) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq149)
     have qq161 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                              (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                              (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11
       (fun h => qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h =>
       qq27)) (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 17 cost 13 rfl rfl
     let qq162 := Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq12 qq28) qq13
     have qq163 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark qq4 qq162)
     have qq168 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq162 _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.marked qq4 _ qq162 qq28 _ (@Tropic.spot_intro qq4 _ 19 _ 13 rfl rfl) (@Tropic.Mag.rightMark qq4 qq162 qq12 qq28
       (@Tropic.Mag.leftMark qq4 qq162 _ qq13 (Tropic.Mag.rootMark qq4 qq162))))
     have qq171 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 qq16 (Scale.v G))
     have qq172 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq171)
     have qq173 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq172)
     have qq174 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq30 qq173) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq13 _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq13
       (Tropic.Mag.leftMark _ _ _ _ qq172)))
     have qq175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq174
     have qq176 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq175 qq39
     have qq177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ qq44 (@Tropic.Mag.rightMark qq4 _ _ qq14 qq172)) _
       (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq4 qq14) (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 (Tropic.Mag.leftMark _ _ _ _ qq172))))
     have qq178 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq177 qq49
     have qq179 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ qq54 (@Tropic.Mag.rightMark qq4 _ qq15 _
       (Tropic.Mag.leftMark _ _ _ _ qq171))) _ (@Tropic.Mag.weak qq4 _ _ qq12 _ _ qq53 _ _ qq54 (Tropic.Step.cost_lb qq4 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ qq52) (@Tropic.Mag.leftMark qq4 _ qq12 qq13
       (Tropic.Mag.leftMark _ _ _ _ qq172))))
     have qq180 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ qq179 qq58
     have qq181 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq176 qq178) qq180
     have qq182 := Tropic.Mag.joinOut _ _ _ _ qq181 (@Tropic.Mag.forceOut qq4 _ _ _ qq10 _ qq36 _ _ qq64 qq62 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq64 qq10 _ qq36 (@tall G qqi1) (Tropic.Step.cmp_z _ _ _ _ qq62)
       (@Tropic.Mag.rightMark qq4 _ qq16 _ qq171)) qq65)
     have qq184 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq15 (Scale.v G)) (Q 509000000))
     have qq185 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq184)
     have qq186 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq185)
     have qq187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq30 qq186) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq13 _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq13
       (Tropic.Mag.leftMark _ _ _ _ qq185)))
     have qq188 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq187
     have qq189 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq188 qq39
     have qq190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ qq44 (@Tropic.Mag.rightMark qq4 _ _ qq14 qq185)) _
       (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 _ _ qq44 (Tropic.Step.cost_lb qq4 qq14) (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 (Tropic.Mag.leftMark _ _ _ _ qq185))))
     have qq191 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq190 qq49
     have qq192 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.marked qq4 _ _ _ _ qq54 (@Tropic.Mag.rightMark qq4 _ _ _ qq184)) _
       (@Tropic.Mag.weak qq4 _ _ qq12 _ _ qq53 _ _ qq54 (Tropic.Step.cost_lb qq4 (Q 509000000)) (Tropic.Step.cmp_z _ _ _ _ qq52) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 (Tropic.Mag.leftMark _ _ _ _ qq185))))
     have qq193 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ qq192 qq58
     have qq194 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq189 qq191) qq193
     have qq197 := fun (qq183 : ¬Tropic.Cmp qq4 (Scale.v G) qq14 qq10) => have qq195 := (Tropic.Mag.joinOut _ _ _ _ qq194 (@Tropic.Mag.forceOut qq4 _ _ _ qq10 _ qq36 qq14 _ qq43 qq183 qq11 _ qq190 qq49) :);
       have qq196 := (Tropic.Mag.joinOut _ _ _ _ qq195 (@Tropic.Mag.forceOut qq4 _ _ _ qq10 _ qq36 _ _ qq64 qq62 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq64 qq10 _ qq36 (@tall G qqi1) (Tropic.Step.cmp_z _ _ _ _ qq62)
       (@Tropic.Mag.rightMark qq4 _ qq15 _ (Tropic.Mag.leftMark _ _ _ _ qq184))) qq65) :); (Tropic.Mag.finish _ _ qq196 :)
     have qq198 := Tropic.Op.impApp _ _ (@Scale.res_approx G qq14) (Classical.byContradiction qq197)
     have qq199 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq10 qq29) (@Iff.refl _) qq198
     have qq203 := fun (qq170 : Tropic.Promo qq4 true qq14 qq29) => have qq200 := (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq170) (Tropic.Step.cmp_z _ _ _ _ qq42) :); have qq201 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 21 qq29 13 rfl rfl) _ _ qq36 qq199 qq200 _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.strong qq4 _ _ qq13 qq10 _ qq36 qq14 _ qq43 qq42 qq11) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 qq29 _
       (@Tropic.spot_intro qq4 _ 21 qq29 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq170) (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 (Tropic.Mag.leftMark _ _ _ _ qq172))))
       (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq182 qq201) :)
     have qq204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq205 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq206 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq204 qq205
     have qq207 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq14 qq28) (Tropic.X.NF.atom qq4 qq14) (Tropic.X.NF.atom qq4 qq28) qq206
     have qq208 := Tropic.X.D.lack qq4 qq14 true qq29 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))) qq207 qq203
     have qq209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq210 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4))
     have qq211 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq209 qq204 qq210
     have qq213 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq214 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq215 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq204 qq214
     have qq217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq220 := fun (qq169 : ¬Tropic.Promo qq4 true qq14 qq28) => have qq212 := (Tropic.X.D.lack qq4 qq14 true qq28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq28
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (Tropic.X.NF.atom qq4 qq28) qq169 :); have qq216 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq212 qq213)
       (Tropic.X.D.negate _ _ _ _ _ qq208 qq211) qq215 :); have qq218 := (Tropic.X.D.doneNeg _ _ _ _ _ qq216 (Tropic.X.NF.atom qq4 qq14) qq217 :);
       (@Iff.mp (0 < qq14) (¬Tropic.Good qq4 true true qq14) (Tropic.Op.ltNot qq4 qq6 qq14) (@And.left _ _ (@Q_large _)) qq218 :)
     have qq221 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq220)
     have qq222 := Tropic.Step.cmp_link _ qq12 _ _ qq221 (Tropic.Step.cmp_z _ _ _ _ qq42)
     have qq223 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq4 qq162 _ qq13 (Tropic.Mag.rootMark qq4 qq162))
     have qq224 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                              (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                              (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11
       (fun h => qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h =>
       qq27)) (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 20 qq28 13 rfl rfl
     have qq225 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                              (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                              (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11
       (fun h => qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h =>
       qq27)) (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 19 (Tropic.Step.cost qq4 qq28) 13 rfl rfl
     have qq226 := Tropic.Mag.weak _ _ _ qq12 _ _ qq224 _ _ qq225 (Tropic.Step.cost_lb qq4 qq28) qq222 qq223
     have qq227 := Tropic.Mag.plus _ _ _ _ qq226 _ (@Tropic.Mag.weak qq4 _ qq162 qq12 qq14 _ qq43 qq28 _ qq224 qq221 (Tropic.Step.cmp_z _ _ _ _ qq42) qq223)
     have qq228 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ (Tropic.Mag.plus _ _ _ _ qq168 _ qq227) (@Tropic.checked qq4 _ _ 13 rfl rfl)
     have qq232 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark qq4 _ qq68 qq28 (@Tropic.Mag.leftMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _)))
     have qq233 := Tropic.Mag.weak _ _ _ qq12 _ _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) qq232
     have qq234 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq13 _ qq30 (@Tropic.Mag.rightMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _))) _ qq233
     have qq235 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq234
     have qq236 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq235 qq39
     have qq237 := Tropic.Mag.joinOut _ _ _ _ qq236 (@Tropic.Mag.forceOut qq4 _ _ qq5 qq10 _ qq36 qq13 _ qq37 qq32 qq11 _ qq235 qq39)
     have qq239 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark qq4 _ qq68 qq28 (@Tropic.Mag.leftMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _)))
     have qq240 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) _ _ qq36 (@And.left _ _ (@QS_cmp _)) qq97 qq239
     have qq248 := Tropic.Mag.marked _ _ _ _ _ qq225 (@Tropic.Mag.rightMark qq4 _ qq68 qq28 (@Tropic.Mag.leftMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _)))
     have qq249 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq248
     have qq250 := Tropic.Mag.plus _ _ _ _ qq249 _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ qq12 qq28 _ qq224 _ _ qq225 (Tropic.Step.cost_lb qq4 qq28) qq222 qq232) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 qq28 _ qq224 qq221
       (Tropic.Step.cmp_z _ _ _ _ qq42) qq232))
     have qq251 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq250 (@Tropic.checked qq4 _ _ 13 rfl rfl)
     let qq254 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))
     let qq256 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) qq254 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq257 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) qq254
     have qq258 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq259 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq258 qq257
     have qq260 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq9 qq20) (Tropic.X.NF.atom qq4 qq9) (Tropic.X.NF.atom qq4 qq20) qq259
     have qq262 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq263 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq262 qq258 qq210
     have qq264 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq265 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq262 qq264
     have qq272 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join qq4 qq16 (Scale.v H)) _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))
     have qq273 := Tropic.spot_intro qq4 ({ base := 13, env := Tropic.fork qq4 10 (Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq10) fun h => qq13) (Tropic.fork qq4 2 (fun h => Tropic.Step.cost qq4 qq13)
                                              (Tropic.fork qq4 3 (fun h => qq14) fun h => Tropic.Step.cost qq4 qq14))) (Tropic.fork qq4 7 (Tropic.fork qq4 5 (fun h => Q 509000000) (Tropic.fork qq4 6 (fun h => Tropic.Step.cost qq4
                                              (Q 509000000)) fun h => Q 510000000)) (Tropic.fork qq4 8 (fun h => qq21) (Tropic.fork qq4 9 (fun h => qq22) fun h => qq20)))) (Tropic.fork qq4 15 (Tropic.fork qq4 12 (Tropic.fork qq4 11
       (fun h => qq9) fun h => qq23) (Tropic.fork qq4 13 (fun h => qq5) (Tropic.fork qq4 14 (fun h => max (qq25 - qq27) 0) fun h => qq25))) (Tropic.fork qq4 18 (Tropic.fork qq4 16 (fun h => qq26) (Tropic.fork qq4 17 (fun h => cost) fun h =>
       qq27)) (Tropic.fork qq4 19 (fun h => Tropic.Step.cost qq4 qq28) (Tropic.fork qq4 20 (fun h => qq28) fun h => qq29)))) }) 9 qq22 13 rfl rfl
     have qq274 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join qq4 qq16 (Scale.v H)) _ _ qq273
     have qq280 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) qq128) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq281 := Tropic.Op.subRow qq4 (max (qq25 - qq27) 0) (qq25 - qq27)
     have qq282 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) cost (nat_lit 1) qq128) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq283 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq284 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq282 qq283
     have qq285 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq25 qq27) (Tropic.X.NF.atom qq4 qq25) qq133 qq284
     have qq286 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) (max (qq25 - qq27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq287 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq280 qq286
     have qq288 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq289 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) (max (qq25 - qq27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq290 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq287 qq288 qq289
     have qq291 := Tropic.X.NF.sub _ _ _ _ _ _ _ qq281 (Tropic.X.NF.atom qq4 (max (qq25 - qq27) 0)) qq285 qq290
     have qq292 := Tropic.X.D.good _ true qq25 false _ _ qq291 (@Tropic.Op.maxX qq4 _ qq6)
     have qq294 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) (max (qq25 - qq27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq295 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) qq129
     have qq296 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) (max (qq25 - qq27) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq297 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq296 qq295
     have qq298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq4) qq129 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq299 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq297 qq298
     have qq301 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup qq4))))
     have qq302 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq282 qq301
     have qq306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq308 := Tropic.X.D.good qq4 true qq118 false qq25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (Tropic.X.NF.atom qq4 qq25) (@Iff.mp _ _ (@RTrop.le H _ qq24) (@Ray.d2_nonneg H μ B D _ _))
     have qq309 := Tropic.X.NF.sub qq4 qq6 qq25 qq118 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (Tropic.Op.subRow qq4 qq6 qq25) rfl (Tropic.X.NF.atom qq4 qq25) qq288
     have qq322 := Tropic.Mag.rootMark qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq68 qq13) qq14) (Scale.v polish))
     have qq323 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq322)
     have qq324 := Tropic.Mag.marked _ _ _ _ _ qq30 (Tropic.Mag.rightMark _ _ _ _ qq323)
     have qq325 := Tropic.Mag.plus _ _ _ _ qq324 _ (@Tropic.Mag.weak qq4 _ _ qq12 qq13 _ qq37 _ _ qq30 (Tropic.Step.cost_lb qq4 qq13) (Tropic.Step.cmp_z _ _ _ _ qq32) (@Tropic.Mag.leftMark qq4 _ qq12 qq5
       (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323)))
     have qq326 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq325
     have qq327 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq37 qq38 qq11 _ qq326 qq39
     have qq328 := Tropic.Mag.joinOut _ _ _ _ qq327 (@Tropic.Mag.forceOut qq4 _ _ qq5 qq10 _ qq36 qq13 _ qq37 qq32 qq11 _ qq326 qq39)
     have qq329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ _ qq14 _ qq44 (@Tropic.Mag.rightMark qq4 _ _ qq14 (Tropic.Mag.leftMark _ _ _ _ qq322))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq14 _ qq43 _ _ qq44
       (Tropic.Step.cost_lb qq4 qq14) (Tropic.Step.cmp_z _ _ _ _ qq42) (@Tropic.Mag.leftMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323)))
     have qq330 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36)) _ qq329
     have qq331 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq43 qq42 qq11 _ qq330 qq49
     have qq332 := Tropic.Mag.forceOut _ _ _ _ _ _ qq36 _ _ qq53 qq52 qq11 _ (@Tropic.Mag.weak qq4 _ _ _ _ _ qq53 qq10 _ qq36 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq52) (@Tropic.Mag.rightMark qq4 _ _ _ qq322))
       (@Tropic.checked qq4 _ _ 13 rfl rfl)
     have qq333 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq328 qq331) qq332
     have qq352 := fun (qq1 : ¬Ray.Near (aim H) (Vane e live plus) (Vane e spare plus)) => have qq121 := (fun (qq120 : ¬Grow (aim H) 1 qq24) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq120) :); have qq122 := (@Iff.mp _
       (Tropic.Cmp qq4 qq20 qq10 qq25) (@RTrop.grow H (aim H) 1 qq24) (Classical.byContradiction qq121) :); have qq124 := (fun (qq119 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val H 0) qq25) => Tropic.Step.cmp_link _ _ _ _ qq122 qq11
       (@Iff.mp _ _ (@Tropic.Op.eqZero qq4 qq25) qq119) :); have qq125 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0 qq24) (Iff.mpr (@Iff.refl _) qq124) :); have qq127 := (fun (qq117 : ¬Tropic.Cmp qq4 (Scale.v H) qq10 qq118) => @Iff.mp _
       (¬¬Grow (Scale.v H) 1 qq118) (@Iff.refl _) qq125 (@Iff.mpr _ _ (@Iff.refl _) qq117) :); have qq278 := (fun (qq134 : Tropic.Promo qq4 true qq25 qq27) => have qq148 := (fun (qq145 : Tropic.Good qq4 false false qq26) =>
       have qq146 := (Tropic.Step.prod_right qq4 cost qq26 qq27 rfl qq145 :); (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) qq146 :) :); have qq160 := (fun
       (qq157 : Tropic.Good qq4 false false cost) => have qq158 := (Tropic.Step.prod_left qq4 cost qq26 qq27 rfl qq157 :); (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq134)
       (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) qq158 :) :); have qq164 := (Tropic.Mag.weak _ _ _ _ _ _ qq161 _ _ qq36 n qq160 qq163 :); have qq165 := (Tropic.Mag.plus _ _ _ _ qq164 _ (@Tropic.Mag.weak qq4 _ qq162 qq12 qq25 _
       (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq27 _ (@Tropic.spot_intro qq4 _ 18 qq27 13 (@Eq.refl (Hy ℝ) qq27) rfl) (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11)
       (@Tropic.Mag.leftMark qq4 qq162 qq12 qq28 (@Tropic.Mag.leftMark qq4 qq162 _ qq13 (Tropic.Mag.rootMark qq4 qq162)))) :); have qq166 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofMul qq4 _ cost _
       (@Tropic.spot_intro qq4 _ 17 cost 13 rfl rfl) qq26 _ (@Tropic.spot_intro qq4 _ 16 qq26 13 rfl rfl) qq27 _ (@Tropic.spot_intro qq4 _ 18 qq27 13 (@Eq.refl (Hy ℝ) qq27) rfl) (@Eq.refl (Hy ℝ) qq27)
       (@Tropic.Step.cmp_link qq4 qq12 qq25 qq27 (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11)))) _ qq165 :); have qq230 := (fun (qq136 : Tropic.Cmp qq4 qq12 qq22 qq10) =>
       have qq152 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq22 13 rfl rfl) _ _ qq36 qq136 qq151 (@Tropic.Mag.leftMark qq4 _ qq12 qq28 (@Tropic.Mag.leftMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _))) :);
       have qq153 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ qq152 :); have qq154 := (Tropic.Mag.forceMark _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 9 qq22 13 rfl rfl) _ qq153 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq155 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq122 qq11 qq154 :);
       have qq156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ qq155 :); have qq167 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 16 qq26 13 rfl rfl) _ _ qq36 qq144 qq148 _ (Tropic.Mag.plus _ _ _ _ qq156 _ qq166) (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq229 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ qq140 qq167) qq228 :); (Tropic.Mag.finish _ _ qq229 :) :); have qq238 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _
       (@Tropic.Mag.weak qq4 _ _ qq12 qq22 _ (@Tropic.spot_intro qq4 _ 9 qq22 13 rfl rfl) qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq230) qq151 qq232) :); have qq245 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak qq4 _ _ qq13 cost _ qq161 qq10 _ qq36 n qq160 (@Tropic.Mag.rightMark qq4 _ _ qq13 (@Tropic.Mag.rootMark qq4 _))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq25 _ (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq27 _
       (@Tropic.spot_intro qq4 _ 18 qq27 13 (@Eq.refl (Hy ℝ) qq27) rfl) (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) qq232) :); have qq246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _
       (@Tropic.Mag.ofMul qq4 _ cost _ qq161 qq26 _ (@Tropic.spot_intro qq4 _ 16 qq26 13 rfl rfl) qq27 _ (@Tropic.spot_intro qq4 _ 18 qq27 13 (@Eq.refl (Hy ℝ) qq27) rfl) (@Eq.refl (Hy ℝ) qq27) (@Tropic.Step.cmp_link qq4 qq12 qq25 qq27
       (Tropic.Step.promo_cmp _ _ _ _ qq134) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11)))) _ qq245 :); have qq253 := (fun (qq231 : Tropic.Cmp qq4 qq12 qq20 qq9) => have qq241 := (Tropic.Mag.plus _ _ _ _ qq240 _
       (@Tropic.Mag.weak qq4 _ _ qq12 qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) qq9 _ (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) qq231 (@Tropic.Step.cmp_link qq4 qq12 qq22 qq20 (Tropic.Step.cost_ub _ _ qq230) qq151) qq232) :);
       have qq242 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq22 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq238 _ qq241) (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq243 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _
       (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq122 qq11 qq242 :); have qq244 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ qq243 :);
       have qq247 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 16 qq26 13 rfl rfl) _ _ qq36 qq144 qq148 _ (Tropic.Mag.plus _ _ _ _ qq244 _ qq246) (@Tropic.checked qq4 _ _ 13 rfl rfl) :);
       have qq252 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq237 qq247) qq251 :); (Tropic.Mag.finish _ _ qq252 :) :); have qq255 := (Tropic.X.D.small qq4 false qq20 false qq9 qq254 (Tropic.X.NF.atom qq4 qq9) qq253 :);
       have qq269 := (fun (qq135 : ¬Tropic.Cmp qq4 qq12 qq20 qq21) => have qq261 := (Tropic.X.D.small qq4 false qq20 true qq21 qq256 qq260 qq135 :); have qq266 := (Tropic.X.D.plus _ _ _ _ _ _ qq255
       (Tropic.X.D.negate _ _ _ _ _ qq261 qq263) qq265 :); have qq267 := (Tropic.X.D.donePos _ _ _ _ qq266 (Tropic.X.NF.atom qq4 qq20) :); (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.cost_ub _ _ qq230) qq151 qq267 :) :);
       have qq270 := (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.cost_ub _ _ qq230) qq151 :); have qq271 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq269) qq270 :); have qq275 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ qq272 _ qq274) _ (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ qq12 qq22 _ qq273 qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq230) qq151 qq45) _
       (@Tropic.Mag.weak qq4 _ _ qq12 qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) qq21 _ (@Tropic.spot_intro qq4 _ 8 qq21 13 rfl rfl) (Classical.byContradiction qq269) qq270 qq45)) :); have qq276 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 8 qq21 13 rfl rfl) _ _ qq36 qq103 qq271 _ qq275 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq277 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq60 qq66) qq276 :);
       (Tropic.Mag.finish _ _ qq277 :) :); have qq279 := (Tropic.X.D.lack qq4 qq25 true qq27 qq129 qq133 qq278 :); have qq312 := (fun (qq116 : ¬Tropic.Cmp qq4 qq12 qq25 (max (qq25 - qq27) 0)) =>
       have qq293 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom qq4 (max (qq25 - qq27) 0)) qq116 :); have qq300 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq293 qq294) qq292 qq299 :);
       have qq303 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq279 qq280) qq300 qq302 :); have qq304 := (Tropic.X.D.doneNeg _ _ _ _ _ qq303 (Tropic.X.NF.atom qq4 qq25) qq288 :);
       have qq305 := (Tropic.X.D.good qq4 true qq118 true qq25 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
       (Tropic.X.NF.atom qq4 qq25) qq304 :); have qq307 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq305 qq306) (@Tropic.X.NF.sub qq4 qq6 qq25 qq118 _ _ _ (@Tropic.Op.subRow qq4 qq6 qq25) rfl
       (Tropic.X.NF.atom qq4 qq25) qq288) :); have qq310 := (Tropic.Step.sign_zero _ _ qq307 (Tropic.X.D.doneNeg _ _ _ _ _ qq308 qq309 qq306) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq127) qq11 qq310 :) :);
       have qq313 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq312) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) :); have qq320 := (fun (qq105 : Tropic.Cmp qq4 qq12 qq22 qq10) => have qq314 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq22 _ qq273 qq10 _ qq36 qq105 qq151 (@Tropic.Mag.leftMark qq4 _ qq12 qq13 qq107)) :);
       have qq315 := (Tropic.Mag.forceMark _ _ _ _ _ qq273 _ qq314 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq316 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq122 qq11 qq315 :);
       have qq317 := (Tropic.Mag.plus _ _ _ _ qq316 _ (@Tropic.Mag.weak qq4 _ _ qq12 qq25 _ (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 14 _ 13 rfl rfl) (Classical.byContradiction qq312)
       (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) (@Tropic.Mag.leftMark qq4 _ qq12 qq13 qq107)) :); have qq318 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 14 _ 13 rfl rfl) _ _ qq36 (@Iff.mp _ _
       (@Iff.refl _) this) qq313 _ qq317 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq115 qq318) :) :); have qq334 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _
       (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq36))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq22 _ qq273 qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq320) qq151
       (@Tropic.Mag.leftMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323))) :); have qq341 := (fun (qq321 : Tropic.Cmp qq4 qq12 qq20 qq9) => have qq335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq4 _ _ qq5 qq9 _
       (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) qq10 _ qq36 (@And.left _ _ (@QS_cmp _)) qq97 (@Tropic.Mag.rightMark qq4 _ qq12 qq5 (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323))) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq20 _
       (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) qq9 _ (@Tropic.spot_intro qq4 _ 11 qq9 13 rfl rfl) qq321 (@Tropic.Step.cmp_link qq4 qq12 qq22 qq20 (Tropic.Step.cost_ub _ _ qq320) qq151) (@Tropic.Mag.leftMark qq4 _ qq12 qq5
       (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323))) :); have qq336 := (Tropic.Mag.forceMark _ _ _ _ _ qq273 _ (Tropic.Mag.plus _ _ _ _ qq334 _ qq335) (@Tropic.checked qq4 _ _ 13 rfl rfl) :);
       have qq337 := (Tropic.Mag.weak _ _ _ _ _ _ qq36 _ _ (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) qq122 qq11 qq336 :); have qq338 := (Tropic.Mag.plus _ _ _ _ qq337 _ (@Tropic.Mag.weak qq4 _ _ qq12 qq25 _
       (@Tropic.spot_intro qq4 _ 15 qq25 13 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 14 _ 13 rfl rfl) (Classical.byContradiction qq312) (Tropic.Step.cmp_link _ _ _ _ qq122 qq11) (@Tropic.Mag.leftMark qq4 _ qq12 qq5
       (@Tropic.Mag.leftMark qq4 _ qq68 qq13 qq323))) :); have qq339 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 14 _ 13 rfl rfl) _ _ qq36 (@Iff.mp _ _ (@Iff.refl _) this) qq313 _ qq338
       (@Tropic.checked qq4 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq333 qq339) :) :); have qq342 := (Tropic.X.D.small qq4 false qq20 false qq9 qq254 (Tropic.X.NF.atom qq4 qq9) qq341 :); have qq346 := (fun
       (qq104 : ¬Tropic.Cmp qq4 qq12 qq20 qq21) => have qq343 := (Tropic.X.D.plus _ _ _ _ _ _ qq342 (@Tropic.X.D.negate qq4 _ qq20 qq256 _ (@Tropic.X.D.small qq4 _ qq20 _ qq21 qq256 qq260 qq104) qq263) qq265 :);
       have qq344 := (Tropic.X.D.donePos _ _ _ _ qq343 (Tropic.X.NF.atom qq4 qq20) :); (Tropic.Step.cmp_link _ qq12 _ _ (Tropic.Step.cost_ub _ _ qq320) qq151 qq344 :) :); have qq347 := (Tropic.Step.cmp_link _ qq12 _ _
       (Tropic.Step.cost_ub _ _ qq320) qq151 :); have qq348 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq346) qq347 :); have qq349 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq272 _ qq274) _
       (@Tropic.Mag.plus qq4 _ _ _ (@Tropic.Mag.weak qq4 _ _ qq12 qq22 _ qq273 qq20 _ (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) (Tropic.Step.cost_ub _ _ qq320) qq151 qq45) _ (@Tropic.Mag.weak qq4 _ _ qq12 qq20 _
       (@Tropic.spot_intro qq4 _ 10 qq20 13 rfl rfl) qq21 _ (@Tropic.spot_intro qq4 _ 8 qq21 13 rfl rfl) (Classical.byContradiction qq346) qq347 qq45)) :); have qq350 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro qq4 _ 8 qq21 13 rfl rfl) _ _ qq36 qq103 qq348 _ qq349 (@Tropic.checked qq4 _ _ 13 rfl rfl) :); have qq351 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq60 qq66) qq350 :);
       (Tropic.Mag.finish _ _ qq351 :)
     exact Classical.byContradiction qq352)

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
