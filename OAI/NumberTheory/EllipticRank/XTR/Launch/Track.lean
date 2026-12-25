-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Wind
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Projector

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

omit [Deep G] in
private theorem over_sq (U W : E.Ray) : (U.over W)^2 ≤ U.d2 W := by
  rw [← mul_one (U.d2 W)]
  apply cs_of_quad
  intro t; (suffices q0 : ∀ (w : NSA.Obj.El E.Ω), 2 * t * Flag.over (U.val w) (W.val w) ≤ t * t * Flag.d (U.val w) (W.val w) ^ 2 + dim (E.V w) from (by
               set_option backward.isDefEq.respectTransparency false in
               have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
               exact Stat.le (Stat.mul (@Ray.stat_over G κ C E U W) (2 * t)) (@Stat.add G κ C E _ _ _ _ (@Stat.mul G κ C E _ _ (@Ray.stat_d2 G κ C E U W) _) (@stat_one G κ C E)) (id q0))); intro w; 
                             (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → 2 * Scale.R.val t * max (x - y) 0 ≤ Scale.R.val t * Scale.R.val t * (x - y) ^ 2 + 1 from (by
                                 set_option backward.isDefEq.respectTransparency false in
                                 have q1 := @Stage.Eval.x G κ C (E.V w) (U.val w) (W.val w) (stageOf (U.val w) (W.val w))
                                 have q2 := @Stage.Eval.y G κ C (E.V w) (U.val w) (W.val w) (stageOf (U.val w) (W.val w))
                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 have q4 := Stage.Scalar.mul (@Stage.scalar_default G 2) (@Stage.scalar_default G t)
                                 have q5 := Stage.le (Stage.Val.mul_l (Stage.Eval.over q1 q2) q4) (@Stage.Val.add G κ C _ _ _ _ _ _ _ _ (@Stage.Val.mul_l G κ C _ _ _ _ _ _ _ _ (@Stage.Eval.d G κ C _ _ _ _ _ _ _ _ q1 q2)
                                   (@Stage.Scalar.mul G t t _ _ (@Stage.scalar_default G t) (@Stage.scalar_default G t))) (@Stage.dim G κ C _ _ _ _))
                                 have q6 := @id (∀ (x : NSA.Obj.El (fixed ℝ)), ∀ (y : NSA.Obj.El (fixed ℝ)), (Scale.Mod G x) → (Scale.Mod G y) → @LE.le (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
                                   (NSA.Obj.El (fixed ℝ)) _ (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val t)) (max (x - y) 0))
                                   (Scale.R.val t * Scale.R.val t * (x - y) ^ 2 + 1)) q0
                                 exact Stage.finish _ q5 q6))
  intro x y _ _
  rcases le_total (x-y) 0 with e|e
  · rw [max_eq_right e]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := fixed ℝ
                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q4 := 2 * Scale.R.val t * 0
                          let q5 := Scale.R.val t * Scale.R.val t
                          let q6 := (x - y) ^ 2
                          let q7 := q5 * q6
                          let q8 := q7 + 1
                          have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q11 : Tropic.Kit := { K := NSA.Obj.El q2, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                          let q12 := Tropic.Step.one q11
                          have q14 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                          have q15 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q14 rfl
                          let q16 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                          have q17 := Tropic.X.NF.scale q11 q12 2 q16 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))) 0 2 1 0 rfl (Tropic.Op.castRow q11 2)
                            (Tropic.X.NF.one q11) q15
                          have q20 := fun (q9 : ¬Tropic.Cmp q11 (Tropic.Step.two q11) 2 q12) => have q13 := (Tropic.X.D.small _ false _ false q12 _ (Tropic.X.NF.one q11) q9 :); have q18 := (Tropic.X.D.donePos _ _ _ _
                            (Tropic.X.D.scale _ _ _ _ _ _ _ _ q13 q15) q17 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.of_zero _ _ true q18) :)
                          have q23 := fun (q21 : Tropic.Good q11 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.of_zero _ _ true q21)
                          have q26 := fun (q24 : ¬Tropic.Good q11 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q11 2) (Tropic.Step.sign_cover _ _ q24)
                          have q27 := Tropic.X.D.good _ _ q12 _ _ _ q17 (Classical.byContradiction q26)
                          have q28 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                          have q29 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q27 q28) (Tropic.X.NF.one q11)
                          have q30 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) (Scale.R.val t) _ _ _ 1 1 q14
                          have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
                          have q32 := Tropic.X.NF.mul q11 (Scale.R.val t) (Scale.R.val t) q5 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 1
                            (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 1
                            (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 2
                            (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))) rfl (Tropic.X.NF.atom q11 (Scale.R.val t)) (Tropic.X.NF.atom q11 (Scale.R.val t)) q31
                          have q33 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) y _ _ _ 1 1 q14
                          have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                          let q35 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) y 1 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                          have q36 := @Cash.Proof.epsR (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q35
                          have q37 := @Cash.Proof.preR _ (Tropic.X.NF.setup q11) x _ _ _ 1 q36
                          have q38 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q37 rfl
                          let q39 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) y 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          let q40 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x 1 q35
                          have q41 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q39 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q40)
                          have q42 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q34 q38 q41
                          have q43 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q35
                          have q44 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) x _ _ _ 1 q43
                          have q45 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                          have q46 := @Cash.Proof.preB _ (Tropic.X.NF.setup q11) x _ _ _ 1 1 q14
                          have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                          let q48 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          have q49 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) q40) q48
                          have q50 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q45 q47 q49
                          have q51 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q39 q48
                          have q52 := @Cash.Proof.aLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q40 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                          let q53 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q39 q48
                          have q54 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q53 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q40)
                          have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q51 q52 q54
                          have q56 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q42 q50 q55
                          have q57 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q58 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x 1
                            (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))))
                          have q59 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q57 q58
                          have q60 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q11 x y) (Tropic.X.NF.atom q11 x) (Tropic.X.NF.atom q11 y) q59
                          have q61 := Tropic.X.NF.mul _ (x - y) (x - y) q6 _ _ _ (Tropic.Op.powTwo q11 (x - y)) q60 q60 q56
                          have q62 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) y 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          have q63 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) (Scale.R.val t) _ _ _ 2 q62
                          have q64 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 rfl
                          have q65 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          have q66 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) (Scale.R.val t) _ _ _ 2 q65
                          have q67 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                          let q68 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 2 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) y 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          let q69 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q68
                          let q70 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 2 (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) x 2 (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))
                          let q71 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) q70
                          have q72 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q69 q71
                          have q73 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q64 q67 q72
                          have q74 := @Cash.Proof.epsL (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q40
                          have q75 := @Cash.Proof.preL _ (Tropic.X.NF.setup q11) (Scale.R.val t) _ _ _ 2 q74
                          have q76 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q11) _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q75 rfl
                          let q77 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q71 q69
                          let q78 := @Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 2 q40
                          let q79 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q78
                          have q80 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q77 q79
                          have q81 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ q73 q76 q80
                          let q82 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q53 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 2, 0⟩) q40)
                          let q83 := @Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q79 q77
                          have q84 := Tropic.X.NF.mul q11 q5 q6 q7 (@Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (Scale.R.val t) 2 (@Cash.Proof.eps
                            (NSA.Obj.El q2) (Tropic.X.NF.setup q11)))) q82 q83 rfl q32 q61 q81
                          have q85 := Tropic.Step.square q11 (x - y) q6 (Tropic.Op.powTwo q11 (x - y))
                          have q86 := Tropic.Step.prod_sign q11 q5 q6 q7 rfl false false (Tropic.Step.square q11 (Scale.R.val t) q5 rfl) q85
                          have q87 := Tropic.Op.flipMul q11 (2 * Scale.R.val t) (Tropic.Step.zero q11) q4 rfl
                          have q88 := Tropic.Op.scaleMul _ _ _ _ _ _ q87 (Tropic.Op.zeroRow q11)
                          have q89 := Tropic.X.NF.scaleZero q11 (2 * Scale.R.val t) q4 0 q88
                          have q90 := @Cash.Proof.ajs (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q79 q16
                          have q91 := @Cash.Proof.aj (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.node (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q16 q79) q77
                          have q92 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q11) _ _ _ _ _ q90 q91
                          have q93 := Tropic.X.NF.add _ q7 q12 q8 _ _ _ (@Eq.refl (NSA.Obj.El q2) q8) q84 (Tropic.X.NF.one q11) q92
                          have q94 := @Cash.Proof.azl (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                          have q95 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q96 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q78 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          let q97 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨0, 1, 0⟩) (@Cash.Proof.eps (NSA.Obj.El q2) (Tropic.X.NF.setup q11))
                          let q98 := @Cash.Proof.leaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) (⟨2, 0, 0⟩) q78
                          have q99 := @Cash.Proof.both (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q97 q98 q16 q79 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) (@Cash.Proof.z
                            (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q95 q96 q94
                          have q100 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q101 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q102 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q100 q101 q94
                          have q103 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q99 q102 q94
                          have q104 := Tropic.X.NF.sub _ _ _ _ (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) _ _ (Tropic.Op.subRow q11 q4 q8) q89 q93 q103
                          have q109 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q78 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q110 := @Cash.Proof.azr (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q97
                          have q111 := @Cash.Proof.right1 (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q97 q98 q79 (@Cash.Proof.z (NSA.Obj.El q2) (Tropic.X.NF.setup q11)) q97 q109 q110
                          have q112 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q113 := @Cash.Proof.cLeaf (NSA.Obj.El q2) (Tropic.X.NF.setup q11) q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q112 q113 q94
                          have q115 := @Cash.Proof.both _ (Tropic.X.NF.setup q11) _ _ _ _ _ _ _ q111 q114 q110
                          have q119 := fun (q1 : ¬q4 ≤ q8) => have q107 := (fun (q105 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q4 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q4 q8) (@Tropic.Step.sign_cover q11 _ q105)) :);
                            have q108 := (Tropic.X.D.good _ _ q12 _ _ _ q104 (Classical.byContradiction q107) :); have q116 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q12 false _ q83 q84 q86) q108 q115 :);
                            have q117 := (Tropic.X.D.doneNeg _ _ _ _ _ q116 (Tropic.X.NF.one q11) q95 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 (Tropic.Step.sign_zero _ _ q29 q117) :)
                          exact Classical.byContradiction q119)
  rw [max_eq_left e]
  linarith only [sq_nonneg (t.val*(x-y)-1)]

def repeatOn (p : HPerm T) : HPerm (Samples T) :=
  @Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun
    (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2))) => @Equiv (@Prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (@Prod (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _ (delta% (delta% (delta% ρ.1).1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))
    (Fin (delta% (delta% ρ.1).2))))) (@Prod (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (@Prod (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (@Prod (@Fin (@HAdd.hAdd ℕ ℕ ℕ _ (@HSub.hSub ℕ ℕ ℕ _
    (delta% (delta% (delta% ρ.1).1).2) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Fin (delta% (delta% ρ.1).2)))))) (fun ρ => Equiv.prodCongr (delta% ρ.2) (Equiv.refl (Fin
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Fin ((delta% (delta% (delta% ρ.1).1).2) - 1 + 1) × Fin (delta% (delta% ρ.1).2)))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ =>
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (HPerm T) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (QN 509600000))
    (QN 509400000)) (QN 509050000)) p) (HPerm (Samples T)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q2 q4 q3 :); have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q5 :);
         have q49 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) ≃ q2 (q7.run i)) (q9 : Rep q7.stage p q8) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2
         (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q47 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q7.stage (QN 509600000) q10) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (QN 509600000) _ q10 q16 q11 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ q10 (@Transfer.Prog.models_empty q7.stage) q11 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q10 i)) (@Transfer.Prog.models_empty q7.stage) q22 :); have q45 := (fun (q12 : ShelfModel.Sample → ℕ)
         (q13 : Rep q7.stage (QN 509400000) q12) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509400000) _ q12 q17 q13 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
         (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q12 (@Transfer.Prog.models_empty q7.stage) q13) (@Transfer.tr_std _ ℕ _)) :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q12 i - 1) (@Transfer.Prog.models_empty q7.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q25
         (@Transfer.tr_std q7.stage ℕ 1) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _ (fun i =>
         q12 i - 1 + 1) (@Transfer.Prog.models_empty q7.stage) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _
         (fun i => Fin (q12 i - 1 + 1)) (@Transfer.Prog.models_empty q7.stage) q29 :); have q43 := (fun (q14 : ShelfModel.Sample → ℕ) (q15 : Rep q7.stage (QN 509050000) q14) => have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ (QN 509050000) _ q14 q18 q15 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) _ p _ q8 q19 q9 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q14
         (@Transfer.Prog.models_empty q7.stage) q15 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Jog _ (fun i => Fin
         (q14 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i => Fin
         (q12 i - 1 + 1) × Fin (q14 i)) q23 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin
         (q10 i) × Fin (q12 i - 1 + 1) × Fin (q14 i)) q16 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Samples T) _ (fun i => q2 (q7.run i) × Fin (q10 i) × Fin (q12 i - 1 + 1) × Fin (q14 i)) (@Transfer.Prog.models_empty q7.stage) q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (Samples T) _ (fun i => q2 (q7.run i) × Fin (q10 i) × Fin (q12 i - 1 + 1) × Fin (q14 i)) q39 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q40 :); have q42 := (@Transfer.Prog.fits q7.stage
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × (ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2 ≃ ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2)
         (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl (Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T)
         (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ)
         (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (QN 509600000)) (QN 509400000)) (QN 509050000)) p) (HPerm (Samples T)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
         (q7.run i)⟩, q10 i⟩, q12 i⟩, q14 i⟩, q8 i⟩) q20 q41 :); (Transfer.doneBase q7.stage _ q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q7.stage Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℕ) q47 :) :); (Transfer.discharge _ _ (HPerm T) _ _ q6 q49 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q50 :)
       exact Transfer.doneClose _ _ q52))

omit [HFinite T] [Testable T] [Nonempty T] in
theorem repeatOn_fst (p : HPerm T) (w) :
    ifst (repeatOn p w) = p (ifst w) := by (suffices q0 : ∀ {T : Type} (capture capture_1 capture_2 : ℕ) (p : T ≃ T) (w : T × Fin capture × Fin (capture_1 - 1 + 1) × Fin capture_2), (DFunLike.coe (Equiv.prodCongr p (Equiv.refl
                                              (Fin capture × Fin (capture_1 - 1 + 1) × Fin capture_2))) w).1 = DFunLike.coe p w.1 from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q34 := @ifst._proof_1 T Rain (HEquiv.eval (repeatOn p) w)
                                               have q55 := @HEquiv.eval._proof_1 (Samples T) (Samples T) (repeatOn p) w
                                               have q106 := fun (q56 : ShelfModel.Stage) => have q104 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 T q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ T _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q57 q59 q58 :);
                                                 have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q60 :); have q103 := (fun (q62 : Reidx q56) (q63 : (i : ShelfModel.Sample) → q57 (q62.run i) ≃ q57 (q62.run i))
                                                 (q64 : Rep q62.stage p q63) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q57 (q62.run i)) (@Transfer.Prog.models_empty q62.stage)
                                                 (Rep.reidx q58 q62) :); have q101 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q62.stage (QN 509600000) q65) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                 (QN 509600000) _ q65 q71 q66 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ q65 (@Transfer.Prog.models_empty q62.stage) q66 :);
                                                 have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q65 i))
                                                 (@Transfer.Prog.models_empty q62.stage) q77 :); have q99 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q62.stage (QN 509400000) q67) => have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 ℕ) (fixed ℕ) _ (QN 509400000) _ q67 q72 q68 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q67 i - 1) (@Transfer.Prog.models_empty q62.stage)
                                                 (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q67
                                                 (@Transfer.Prog.models_empty q62.stage) q68) (@Transfer.tr_std _ ℕ _))) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q79
                                                 (@Transfer.tr_std q62.stage ℕ 1) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                 (fixed ℕ) _ (courses + 1) _ (fun i => q67 i - 1 + 1) (@Transfer.Prog.models_empty q62.stage) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :);
                                                 have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q67 i - 1 + 1)) (@Transfer.Prog.models_empty q62.stage) q83 :); have q97 := (fun
                                                 (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q62.stage (QN 509050000) q69) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509050000) _ q69 q73 q70 :);
                                                 have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) _ p _ q63 q74 q64 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q69
                                                 (@Transfer.Prog.models_empty q62.stage) q70 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q69 i)) q84 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _
                                                 (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i => Fin (q67 i - 1 + 1) × Fin (q69 i)) q78 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) q71 q90 :);
                                                 have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Samples T) _ (fun i => q57
                                                 (q62.run i) × Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) (@Transfer.Prog.models_empty q62.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ (Samples T) _ (fun i => q57 (q62.run i) × Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) q93 q92 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 ≃ ρ.2) _ _ q94 :); have q96 := (@Transfer.Prog.fits q62.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × (ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ =>
                                                 ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2 ≃ ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2) (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl
                                                 (Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) (Transfer.Prog.push
                                                 ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                 (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (QN 509600000)) (QN 509400000)) (QN 509050000)) p) (HPerm (Samples T))
                                                 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q57 (q62.run i)⟩, q65 i⟩, q67 i⟩, q69 i⟩, q63 i⟩) q75 q95 :); (Transfer.doneBase q62.stage _ q96 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q62.stage Type ℕ) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q62.stage Type ℕ) q101 :) :); (Transfer.discharge _ _ (HPerm T) _ _ q61 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q104 :)
                                               have q138 := fun (q1 : ShelfModel.Stage) => have q136 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 T q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ T _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q2 q10 q3 :);
                                                 have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q134 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 509600000) q4) => have q132 := (fun
                                                 (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 509400000) q6) => have q130 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 (QN 509050000) q8) => have q129 := (fun (q13 : Reidx q1)
                                                 (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) ≃ q2 (q13.run i)) (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _
                                                 (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i =>
                                                 Fin (q4 (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                 (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q4 q5 q13))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _
                                                 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))
                                                 (@Transfer.tr_std _ ℕ _)) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q6 (q13.run i) - 1) (@Transfer.Prog.models_empty q13.stage) q18 :);
                                                 have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q13.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _ (fun i => q6 (q13.run i) - 1 + 1)
                                                 (@Transfer.Prog.models_empty q13.stage) q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ Level _ (fun i => Fin (q6 (q13.run i) - 1 + 1)) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q8 (q13.run i))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                 (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q8 q9 q13))) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :);
                                                 have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i => Fin (q6 (q13.run i) - 1 + 1) × Fin (q8 (q13.run i))) q17 q26 :);
                                                 have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q4
                                                 (q13.run i)) × Fin (q6 (q13.run i) - 1 + 1) × Fin (q8 (q13.run i))) q16 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q29 :); have q128 := (fun
                                                 (q31 : Reidx q13.stage) (q32 : (i : ShelfModel.Sample) → q2 (q13.run (q31.run i)) × Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i))))
                                                 (q33 : Rep q31.stage w q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2 (q13.run (q31.run i)))
                                                 (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q13) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ (fun i => q4 (q13.run (q31.run i)))
                                                 (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q5 q13) q31) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
                                                 have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q4 (q13.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q37 :);
                                                 have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q6 (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q7 q13) q31) :);
                                                 have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q39 (@Transfer.tr_std q31.stage ℕ 1) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@instSubHy._proof_1 ℕ instSubNat height 1) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q6 (q13.run (q31.run i)) - 1)
                                                 (@Transfer.Prog.models_empty q31.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q42 (@Transfer.tr_std q31.stage ℕ 1) :);
                                                 have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _
                                                 (fun i => q6 (q13.run (q31.run i)) - 1 + 1) (@Transfer.Prog.models_empty q31.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
                                                 have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q6 (q13.run (q31.run i)) - 1 + 1)) (@Transfer.Prog.models_empty q31.stage) q46 :);
                                                 have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ (fun i => q8 (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q9 q13) q31) :);
                                                 have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q8 (q13.run
                                                 (q31.run i)))) q47 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                 (ProdObj Level Jog) _ (fun i => Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))) q38 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                 ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run
                                                 (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))) q35 q53 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509600000) _ (fun i => q4 (q13.run (q31.run i))) q35
                                                 (Rep.reidx (Rep.reidx q5 q13) q31) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509400000) _ (fun i => q6 (q13.run (q31.run i))) q107 (Rep.reidx
                                                 (Rep.reidx q7 q13) q31) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509050000) _ (fun i => q8 (q13.run (q31.run i))) q108 (Rep.reidx (Rep.reidx q9 q13) q31) :);
                                                 have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) _ p _ (fun i => q14 (q31.run i)) q109 (Rep.reidx q15 q31) :);
                                                 have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q106) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Samples T) _
                                                 (fun i => q2 (q13.run (q31.run i)) × Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage)
                                                 (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                 (GermKit.U.standard Type) _ (Samples T) _ (fun i => q2 (q13.run (q31.run i)) × Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run
                                                 (q31.run i)))) q112 q113 :); have q115 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Samples T) (Samples T))
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Samples T))
                                                 (Samples T)) (repeatOn p) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q31.run i)) × Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))⟩, q2
                                                 (q13.run (q31.run i)) × Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))⟩) (fun i => Equiv.prodCongr (q14 (q31.run i)) (Equiv.refl (Fin
                                                 (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))))) q114 q111 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
                                                 (Samples T) _ w _ q32 q115 q33 :); have q117 := (@Transfer.Prog.models_push q31.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj T Rain) (Transfer.Prog.push
                                                 ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) (HEquiv.eval
                                                 (repeatOn p) w) (fun i => ⟨⟨PUnit.unit, q2 (q13.run (q31.run i))⟩, Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))⟩) (fun i =>
                                                 DFunLike.coe (Equiv.prodCongr (q14 (q31.run i)) (Equiv.refl (Fin (q4 (q13.run (q31.run i))) × Fin (q6 (q13.run (q31.run i)) - 1 + 1) × Fin (q8 (q13.run (q31.run i)))))) (q32 i)) q54
                                                 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q116) :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 T Rain w) _ (@Transfer.Prog.models_push _ _ _ _ _ w _ q32 q54 q33) :);
                                                 have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q2 (q13.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q3 q13) q31) :);
                                                 have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv T T) _ p _ (fun i => q14 (q31.run i)) q119 (Rep.reidx q15 q31) :); have q121 := (@Transfer.Prog.models_push q31.stage
                                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) T (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv T T)
                                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) T) p)
                                                 (ifst w) (fun i => ⟨⟨⟨PUnit.unit, q2 (q13.run (q31.run i))⟩, q2 (q13.run (q31.run i))⟩, q14 (q31.run i)⟩) (fun i => (q32 i).1) q120 q118 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _
                                                 (@HEquiv.eval._proof_1 T T p (ifst w)) _ q121 :); have q123 := (Transfer.tr_eq _ _ (ifst (HEquiv.eval (repeatOn p) w)) (HEquiv.eval p (ifst w)) _ _
                                                 (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q117) q122 :); have q126 := (fun (q124 : ShelfModel.Sample) => @q0 (q2 (q13.run (q31.run q124))) (q4 (q13.run (q31.run q124))) (q6 (q13.run
                                                 (q31.run q124))) (q8 (q13.run (q31.run q124))) (q14 (q31.run q124)) (q32 q124) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q123 q126) :) :); (Transfer.discharge _ _
                                                 (Samples T) _ _ q30 q128 :) :); (Transfer.discharge _ _ (HPerm T) _ _ q12 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q130 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q134 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q136 :)
                                               exact Transfer.doneClose _ _ q138); clear T repeatOn_fst p w; intro T capture capture capture p w); rfl
omit [HFinite T] [Testable T] [Nonempty T] in
theorem repeatOn_snd (p : HPerm T) (w) :
    isnd (repeatOn p w) = isnd w := by (suffices q0 : ∀ (capture capture_1 capture_2 : ℕ) {T : Type} (p : T ≃ T) (w : T × Fin capture × Fin (capture_1 - 1 + 1) × Fin capture_2), (DFunLike.coe (Equiv.prodCongr p (Equiv.refl
                                          (Fin capture × Fin (capture_1 - 1 + 1) × Fin capture_2))) w).2 = w.2 from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q34 := @isnd._proof_1 T Rain (HEquiv.eval (repeatOn p) w)
                                           have q55 := @HEquiv.eval._proof_1 (Samples T) (Samples T) (repeatOn p) w
                                           have q106 := fun (q56 : ShelfModel.Stage) => have q104 := (fun (q57 : ShelfModel.Sample → Type) (q58 : Rep q56 T q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ T _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q57 q59 q58 :);
                                             have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q60 :); have q103 := (fun (q62 : Reidx q56) (q63 : (i : ShelfModel.Sample) → q57 (q62.run i) ≃ q57 (q62.run i))
                                             (q64 : Rep q62.stage p q63) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q57 (q62.run i)) (@Transfer.Prog.models_empty q62.stage)
                                             (Rep.reidx q58 q62) :); have q101 := (fun (q65 : ShelfModel.Sample → ℕ) (q66 : Rep q62.stage (QN 509600000) q65) => have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                             (QN 509600000) _ q65 q71 q66 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ q65 (@Transfer.Prog.models_empty q62.stage) q66 :);
                                             have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q65 i))
                                             (@Transfer.Prog.models_empty q62.stage) q77 :); have q99 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : Rep q62.stage (QN 509400000) q67) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ (QN 509400000) _ q67 q72 q68 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q67 i - 1) (@Transfer.Prog.models_empty q62.stage)
                                             (@Transfer.Prog.rep_read _ _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q67
                                             (@Transfer.Prog.models_empty q62.stage) q68) (@Transfer.tr_std _ ℕ _))) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q79
                                             (@Transfer.tr_std q62.stage ℕ 1) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ (courses + 1) _ (fun i => q67 i - 1 + 1) (@Transfer.Prog.models_empty q62.stage) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :);
                                             have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q67 i - 1 + 1)) (@Transfer.Prog.models_empty q62.stage) q83 :); have q97 := (fun
                                             (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q62.stage (QN 509050000) q69) => have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509050000) _ q69 q73 q70 :);
                                             have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) _ p _ q63 q74 q64 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ skips _ q69
                                             (@Transfer.Prog.models_empty q62.stage) q70 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q69 i)) q84 q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i => Fin (q67 i - 1 + 1) × Fin (q69 i)) q78 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) q71 q90 :);
                                             have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Samples T) _ (fun i => q57
                                             (q62.run i) × Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) (@Transfer.Prog.models_empty q62.stage) q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                             (Samples T) _ (fun i => q57 (q62.run i) × Fin (q65 i) × Fin (q67 i - 1 + 1) × Fin (q69 i)) q93 q92 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q94 :);
                                             have q96 := (@Transfer.Prog.fits q62.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) × (ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin
                                             (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2 ≃ ρ.1.1.1.1.2 × Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2) (fun ρ => Equiv.prodCongr ρ.2 (Equiv.refl (Fin ρ.1.1.1.2 × Fin (ρ.1.1.2 - 1 + 1) × Fin ρ.1.2)))
                                             (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) × ℕ) (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ℕ) (fun ρ => ℕ)
                                             (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                             Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (QN 509600000)) (QN 509400000)) (QN 509050000)) p) (HPerm (Samples T)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q57
                                             (q62.run i)⟩, q65 i⟩, q67 i⟩, q69 i⟩, q63 i⟩) q75 q95 :); (Transfer.doneBase q62.stage _ q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℕ) q97 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℕ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type ℕ) q101 :) :); (Transfer.discharge _ _
                                             (HPerm T) _ _ q61 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q104 :)
                                           have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509600000) q2) => have q130 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1
                                             (QN 509400000) q4) => have q128 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 (QN 509050000) q6) => have q126 := (fun (q8 : ShelfModel.Sample → Type) (q9 : Rep q1 T q8) =>
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ q8 (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ T _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q125 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q8
                                             (q13.run i) ≃ q8 (q13.run i)) (q15 : Rep q13.stage p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q8 (q13.run i))
                                             (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q9 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q2 (q13.run i)))
                                             (@Transfer.Prog.models_empty q13.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage)
                                             (@Rep.reidx q1 _ _ _ q2 q3 q13))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat height 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q4 q5 q13)) (@Transfer.tr_std _ ℕ _)) :);
                                             have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q4 (q13.run i) - 1) (@Transfer.Prog.models_empty q13.stage) q18 :); have q20 := (Transfer.Prog.models_push _
                                             (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q19 (@Transfer.tr_std q13.stage ℕ 1) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q20 :);
                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _ (fun i => q4 (q13.run i) - 1 + 1) (@Transfer.Prog.models_empty q13.stage) q21 :);
                                             have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q4
                                             (q13.run i) - 1 + 1)) (@Transfer.Prog.models_empty q13.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q6
                                             (q13.run i))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx q1 _ _ _ q6 q7 q13))) :);
                                             have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i =>
                                             Fin (q4 (q13.run i) - 1 + 1) × Fin (q6 (q13.run i))) q17 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q2 (q13.run i)) × Fin (q4 (q13.run i) - 1 + 1) × Fin (q6 (q13.run i))) q16 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                             ρ.1.2 × ρ.2) _ _ q29 :); have q124 := (fun (q31 : Reidx q13.stage) (q32 : (i : ShelfModel.Sample) → q8 (q13.run (q31.run i)) × Fin (q2 (q13.run (q31.run i))) × Fin (q4 (q13.run
                                             (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))) (q33 : Rep q31.stage w q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ T _ (fun i => q8
                                             (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q9 q13) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ breadth _ (fun i => q2
                                             (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q13) q31) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :);
                                             have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Throw _ (fun i => Fin (q2 (q13.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) q37 :);
                                             have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q4 (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q5 q13) q31) :);
                                             have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q39 (@Transfer.tr_std q31.stage ℕ 1) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@instSubHy._proof_1 ℕ instSubNat height 1) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ courses _ (fun i => q4 (q13.run (q31.run i)) - 1)
                                             (@Transfer.Prog.models_empty q31.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q42 (@Transfer.tr_std q31.stage ℕ 1) :);
                                             have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat courses 1) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (courses + 1) _ (fun i => q4
                                             (q13.run (q31.run i)) - 1 + 1) (@Transfer.Prog.models_empty q31.stage) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :); have q47 := (Transfer.Prog.models_push _
                                             (fun ρ => Type) (GermKit.U.standard Type) _ Level _ (fun i => Fin (q4 (q13.run (q31.run i)) - 1 + 1)) (@Transfer.Prog.models_empty q31.stage) q46 :); have q48 := (Transfer.Prog.models_push _
                                             (fun ρ => ℕ) (fixed ℕ) _ skips _ (fun i => q6 (q13.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q7 q13) q31) :); have q49 := (Transfer.Prog.rep_readType _
                                             (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Jog _ (fun i => Fin (q6 (q13.run (q31.run i)))) q47 q49 :);
                                             have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (ProdObj Level Jog) _ (fun i =>
                                             Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))) q38 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :);
                                             have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Rain _ (fun i => Fin (q2 (q13.run (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run
                                             (q31.run i)))) q35 q53 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509600000) _ (fun i => q2 (q13.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q3 q13) q31) :);
                                             have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509400000) _ (fun i => q4 (q13.run (q31.run i))) q107 (Rep.reidx (Rep.reidx q5 q13) q31) :);
                                             have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509050000) _ (fun i => q6 (q13.run (q31.run i))) q108 (Rep.reidx (Rep.reidx q7 q13) q31) :);
                                             have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 ≃ ρ.1.1.1.2) (HPerm T) _ p _ (fun i => q14 (q31.run i)) q109 (Rep.reidx q15 q31) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (Transfer.doneClose _ _ q106) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Samples T) _ (fun i => q8 (q13.run (q31.run i)) × Fin (q2 (q13.run
                                             (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :);
                                             have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q54 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Samples T) _ (fun i => q8
                                             (q13.run (q31.run i)) × Fin (q2 (q13.run (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))) q112 q113 :); have q115 := (@Transfer.Prog.models_push q31.stage
                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Samples T) (Samples T)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Samples T)) (Samples T)) (repeatOn p) (fun i => ⟨⟨PUnit.unit, q8 (q13.run (q31.run i)) × Fin (q2
                                             (q13.run (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))⟩, q8 (q13.run (q31.run i)) × Fin (q2 (q13.run (q31.run i))) × Fin (q4 (q13.run
                                             (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))⟩) (fun i => Equiv.prodCongr (q14 (q31.run i)) (Equiv.refl (Fin (q2 (q13.run (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6
                                             (q13.run (q31.run i)))))) q114 q111 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Samples T) _ w _ q32 q115 q33 :); have q117 := (@Transfer.Prog.models_push q31.stage
                                             ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj T Rain) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) (HEquiv.eval (repeatOn p) w) (fun i => ⟨⟨PUnit.unit, q8 (q13.run (q31.run i))⟩, Fin (q2
                                             (q13.run (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))⟩) (fun i => DFunLike.coe (Equiv.prodCongr (q14 (q31.run i)) (Equiv.refl (Fin (q2 (q13.run
                                             (q31.run i))) × Fin (q4 (q13.run (q31.run i)) - 1 + 1) × Fin (q6 (q13.run (q31.run i)))))) (q32 i)) q54 (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q116) :);
                                             have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 T Rain w) _ (@Transfer.Prog.models_push _ _ _ _ _ w _ q32 q54 q33) :); have q119 := (Transfer.tr_eq _ _ (isnd (HEquiv.eval
                                             (repeatOn p) w)) (isnd w) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q117) q118 :); have q122 := (fun (q120 : ShelfModel.Sample) => @q0 (q2 (q13.run (q31.run q120))) (q4 (q13.run
                                             (q31.run q120))) (q6 (q13.run (q31.run q120))) (q8 (q13.run (q31.run q120))) (q14 (q31.run q120)) (q32 q120) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q119 q122) :) :);
                                             (Transfer.discharge _ _ (Samples T) _ _ q30 q124 :) :); (Transfer.discharge _ _ (HPerm T) _ _ q12 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q126 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q130 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q132 :)
                                           exact Transfer.doneClose _ _ q134); clear T repeatOn_snd p w; intro capture capture capture T p w); rfl

variable (hi : Bool) (U W : (room T pos).Ray)

def endpiece (t : T) (i : Throw) (j : Level) : V.Sub :=
  if hi then ((bins G).part i (U t) j).hi else ((bins G).part i (U t) j).lo

theorem legal_end : Legal (endpiece (pos:=pos) (T:=T) hi) := by
  unfold endpiece; (cases hi <;> simp; exacts [fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Sector.legal_lo J_3) (legal_auto V J_3)) (Plot.app
                      (Plot.app (Plot.app (Plot.app (Bins.legal_part (bins G) J_3) (legal_auto V J_3)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Ray.legal_val J_3)
                      (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                      (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›), fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a =>
                      Plot.app (Plot.app (Sector.legal_hi J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Plot.app (Bins.legal_part (bins G) J_3) (legal_auto V J_3)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
                      (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Plot.app (Plot.app (Ray.legal_val J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                      (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) ‹Plot x_3›)])

def corner : (room (Samples T) pos).Cut :=
  ⟨fun w => endpiece hi U (ifst w) (ifst (isnd w)) (level w), by unfold level; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_end hi J) (legal_auto U J)) (Transfer.Prog.plot_read
                                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                   ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                   (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
                                                                   (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                                                   Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J)
                                                                   (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
                                                                   ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
    (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))⟩

set_option maxHeartbeats 4000000 in
theorem corner_leak (e : U ≈ᵣ[rich G] W) :
    (corner hi U).leak (corner hi W) ≺ₐ[peak G] (countR G)⁻¹ := by
  suffices h : (bins G).ht * (countR G * (corner hi U).leak (corner hi W)) ≤
      U.over W + 2*((bins G).err*1) by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 := Cut.leak (corner hi U) (corner hi W)
     have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 509999900 rfl
     have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
     let q14 := Q 509600000
     let q15 := Tropic.Step.one q13
     have q16 := @Iff.mp _ (¬Tropic.Cmp q13 q14 (Q 509999900) q15) (@Iff.refl _) (Q_gap q11)
     let q17 := Scale.v locTier
     have q18 := Tropic.Step.cmp_link q13 q17 (Q 509999900) q15 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
     have q19 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
     have q20 := @Iff.mp _ (¬Tropic.Cmp q13 (Q 509999900) (Q 510000000) q15) (@Iff.refl _) (Q_gap q19)
     let q21 : (Hy ℝ) := hnatCast height
     let q22 := Scale.R.val (Scale.res G q21)
     let q23 := q21 - q22
     let q24 := Q 509400000
     let q25 := Tropic.Step.cost q13 q17
     let q26 := Scale.R.val (Scale.res G q17)
     let q27 := Scale.v polish
     let q28 := Scale.R.val (Scale.res G q27)
     let q29 := Tropic.Step.cost q13 q28
     let q30 := Q 509200000
     let q31 := (Scale.R.val (countR G))⁻¹
     let q32 := Scale.R.val q10
     let q33 := Scale.R.val (countR G) * q32
     let q34 := Scale.R.val (Bins.ht (bins G))
     let q35 := q34 * Scale.R.val (countR G * q10)
     let q36 := Scale.R.val (Ray.over U W)
     let q37 := q36 ^ 2
     let q38 := q30⁻¹
     have q39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q40 := q36 + Scale.R.val (2 * (Bins.err (bins G) * 1))
     let q41 := q17 - q26
     let q42 := Tropic.Step.cost q13 q27
     let q43 := Q 509000000
     let q44 := q27 - q28
     let q45 : (Hy ℝ) := hnatCast breadth
     let q46 := Tropic.Op.inv q13 q45
     let q47 := tread / q45
     let q48 := Scale.R.val (Scale.res G q47)
     let q49 := q47 - q48
     let q50 := tread - Scale.R.val (Scale.res G tread)
     have q51 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 1 (Q 510000000) 51 rfl rfl
     have q52 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 0 q15 51 rfl rfl
     let q53 := Tropic.Step.two q13
     let q54 := Tropic.Mag.join q13 q53 (Scale.v G)
     have q55 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q54)
     have q56 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) q55
     have q57 := @Iff.mp _ (¬Tropic.Cmp q13 q53 (Q 510000000) q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q58 := Tropic.checked q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h => q24))
                                         (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 (Q 509999900))
                                         fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                         (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30) fun h =>
                                         Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21 (fun h => q31)
       (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38)))) (Tropic.fork q13 33
       (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45) fun h => q46)
       (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1))))) 51 rfl rfl
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q51 q57 q18 _ q56 q58
     have q62 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 q24) q14) (Q 509999900)) (Scale.v G))
     have q63 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rightMark _ _ _ _ q62)
     have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q51 q57 q18 _ q63 q58
     have q65 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 5 (Tropic.Step.cost q13 q14) 51 rfl rfl
     have q66 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q62))
     have q67 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509600000 rfl
     have q68 := @Iff.mp _ (¬Tropic.Cmp q13 q24 q14 q15) (@Iff.refl _) (Q_gap q67)
     have q69 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ q14 (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q62)))
     have q70 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 4 q14 51 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q68) q69
     have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q65 q66) _ q70
     have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q71
     have q73 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 4 q14 51 rfl rfl
     have q74 := Tropic.checked q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h => q24))
                                         (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 (Q 509999900))
                                         fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                         (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30) fun h =>
                                         Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21 (fun h => q31)
       (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38)))) (Tropic.fork q13 33
       (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45) fun h => q46)
       (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))))))) 51 rfl rfl
     have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q72 q74
     have q76 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 7 (Tropic.Step.cost q13 (Q 509999900)) 51 rfl rfl
     have q77 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q62)
     have q78 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q13 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q16) q69
     have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q76 q77) _ q78
     have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q79
     have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) q16 q18 _ q80 (@Tropic.checked q13 _ _ 51 rfl rfl)
     have q82 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q75) q81
     have q83 := Tropic.Mag.joinOut _ _ _ _ q82 (@Tropic.Mag.forceOut q13 _ _ _ q15 _ q52 _ _ q51 q20 q18 _ q63 q58)
     have q84 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ q14 (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q62)))
     have q85 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                            q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                            (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                            (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30)
                                            fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21
       (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38))))
       (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45)
       fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 9 (Tropic.Step.cost q13 q24) 51 rfl rfl
     have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ (Tropic.Mag.marked _ _ _ _ _ q85 q84)
     have q87 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509400000 rfl
     have q88 := @Iff.mp _ (¬Tropic.Cmp q13 q30 q24 q15) (@Iff.refl _) (Q_gap q87)
     have q89 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24) (Tropic.Step.cmp_z _ _ _ _ q88) q69
     let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
     have q96 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q99 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q97 q98
     have q100 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q21 q24) (Tropic.X.NF.atom q13 q21) (Tropic.X.NF.atom q13 q24) q99
     have q101 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q21 q24) (@QN_cast _))
     have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q103 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
     have q104 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q102 q97 q103
     have q105 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q100 q101) q104
     have q106 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q107 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q97 q106
     have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q112 := fun (q60 : ¬Tropic.Cmp q13 (Scale.v G) q21 q15) => have q93 := (fun (q61 : Tropic.Cmp q13 q53 q21 q24) => have q90 := (Tropic.Mag.plus _ _ _ _ q89 _ (@Tropic.Mag.weak q13 _ _ q53 q21 _
       (@Tropic.spot_intro q13 _ 8 q21 51 rfl rfl) q24 _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q61 (@Tropic.Step.cmp_z q13 _ q21 q15 q60) q69) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _
       (@Tropic.spot_intro q13 _ 8 q21 51 rfl rfl) q60 q18 _ (Tropic.Mag.plus _ _ _ _ q86 _ q90) (@Tropic.checked q13 _ _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q91) :) :);
       have q95 := (Tropic.X.D.small q13 true q21 true q24 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q94) (Tropic.X.NF.atom q13 q24) q93 :); have q108 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q95 q96) q105 q107 :); have q110 := (Tropic.X.D.doneNeg _ _ _ _ _ q108 (Tropic.X.NF.atom q13 q21) q109 :); have q111 := (Tropic.Step.sign_zero q13 q21 (trop_hnatCast (QN 509400000)) q110 :);
       (Tropic.Step.cmp_z _ _ _ _ q60 q111 :)
     have q113 := Tropic.Op.impApp _ _ (@Scale.res_approx G q21) (Classical.byContradiction q112)
     have q114 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q15 q23) (@Iff.refl _) q113
     let q116 := Tropic.Step.zero q13
     let q119 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 q43) q30) q24) q14) (Q 509999900)) (Scale.v G)
     have q120 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q119)
     have q121 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) q120
     have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q51 q57 q18 _ q121 q58
     have q123 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q119 _ q14 (@Tropic.Mag.leftMark q13 q119 _ _ (@Tropic.Mag.leftMark q13 q119 _ _ (Tropic.Mag.rootMark q13 q119))))
     have q124 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 18 (Tropic.Step.cost q13 q30) 51 rfl rfl
     have q125 := Tropic.Mag.marked _ _ _ _ _ q124 (Tropic.Mag.rightMark _ _ _ _ q123)
     have q126 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509200000 rfl
     have q127 := @Iff.mp _ (¬Tropic.Cmp q13 q43 q30 q15) (@Iff.refl _) (Q_gap q126)
     have q128 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q119 _ q30 q123)
     have q129 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 17 q30 51 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q13 q30) (Tropic.Step.cmp_z _ _ _ _ q127) q128
     have q130 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ (Tropic.Mag.plus _ _ _ _ q125 _ q129)
     have q131 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 17 q30 51 rfl rfl
     have q132 := Tropic.checked q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h => q24))
                                          (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 (Q 509999900))
                                          fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                          (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30) fun h =>
                                          Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21 (fun h => q31)
       (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38)))) (Tropic.fork q13 33
       (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45) fun h => q46)
       (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 17))))))) 51 rfl rfl
     have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q131 q127 q18 _ q130 q132
     have q134 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q119 _ q14 (@Tropic.Mag.leftMark q13 q119 _ _ (@Tropic.Mag.leftMark q13 q119 _ _ (Tropic.Mag.rootMark q13 q119))))
     have q135 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q85 q134) _ (@Tropic.Mag.weak q13 _ q119 q53 q24 _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24)
       (Tropic.Step.cmp_z _ _ _ _ q88) q128)
     have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q135
     have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18 _ q136 (@Tropic.checked q13 _ _ 51 rfl rfl)
     have q138 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q133) q137
     have q139 := Tropic.Mag.marked _ _ _ _ _ q65 (@Tropic.Mag.rightMark q13 q119 _ q14 (@Tropic.Mag.leftMark q13 q119 _ _ (@Tropic.Mag.leftMark q13 q119 _ _ (Tropic.Mag.rootMark q13 q119))))
     have q140 := Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.weak q13 _ q119 q53 q14 _ q73 _ _ q65 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q68) q128)
     have q141 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q140
     have q142 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q141 q74
     have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ q119 _ _ q76 (@Tropic.Mag.rightMark q13 q119 _ _ (@Tropic.Mag.leftMark q13 q119 _ _ (Tropic.Mag.rootMark q13 q119)))) _ (@Tropic.Mag.weak q13 _ q119 q53 _ _
       (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q13 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q16) q128)
     have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q143
     have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) q16 q18 _ q144 (@Tropic.checked q13 _ _ 51 rfl rfl)
     have q146 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q142) q145
     have q147 := Tropic.Mag.joinOut _ _ _ _ q146 (@Tropic.Mag.forceOut q13 _ q119 _ q15 _ q52 _ _ q51 q20 q18 _ q121 q58)
     have q149 := Tropic.Mag.ofUnit _ _ q54 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofInv q13 _ q30 _ q131 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q127)))
     have q154 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 34 q45 51 rfl rfl
     have q155 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 35 q46 51 rfl rfl
     have q160 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q54)
     have q166 := fun (q148 : ¬Tropic.Cmp q13 (Scale.v G) q47 q15) => have q153 := (fun (q150 : Tropic.Good q13 false false q45) => have q151 := (Iff.mpr (Tropic.Step.inv_good q13 q45 q46 rfl false false) q150 :);
       have q152 := (Tropic.Step.prod_right _ q38 _ q47 (Tropic.Op.divRow q13 q38 q45) q151 :); (Tropic.Step.cmp_z _ _ _ _ q148 q152 :) :); have q156 := (Tropic.Mag.ofInv _ _ _ _ q154 _ _ q155 (@Eq.refl (Hy ℝ) q46) q153 :);
       have q157 := (Tropic.Mag.ofUnit _ _ q54 _ (Tropic.Mag.negUnit _ _ _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q54 _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.ofOne q13 _ _ q52)) 3) _
       (Tropic.Mag.plus _ _ _ _ q149 _ q157) :); have q159 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat breadth) rfl) q153 :); have q161 := (Tropic.Mag.weak _ _ _ q53 _ _ q52 _ _ q154 q159 q18 q160 :);
       have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q13 _ q54 q43 q15 _ q52 q30 _ q131 q127 q18) _ q161 :); have q163 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.ofMul q13 _ q38 _
       (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q46 _ q155 q47 _ (@Tropic.spot_intro q13 _ 36 q47 51 rfl rfl) (Tropic.Op.divRow q13 q38 q45) (@Tropic.Step.cmp_z q13 _ q47 q15 q148))) _ q162 :);
       have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 36 q47 51 rfl rfl) q148 q18 _ (Tropic.Mag.plus _ _ _ _ q158 _ q163) (@Tropic.checked q13 _ _ 51 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q164) :)
     have q167 := Tropic.Op.impApp _ _ (@Scale.res_approx G q47) (Classical.byContradiction q166)
     have q168 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q15 q49) (@Iff.refl _) q167
     have q172 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q34 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
     have q173 := Tropic.Op.subRow q13 q34 (Scale.R.val (Scale.res G tread))
     have q174 := Tropic.X.NF.atom q13 (Scale.R.val (Scale.res G tread))
     have q175 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q177 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q175 q176
     have q178 := Tropic.X.NF.sub _ _ _ _ _ _ _ q173 (Tropic.X.NF.atom q13 q34) q174 q177
     have q180 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 q30) q24) q14) (Q 509999900)) (Scale.v G))
     have q181 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rightMark _ _ _ _ q180)
     have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q51 q57 q18 _ q181 q58
     have q183 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ q14 (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q180)))
     have q184 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 _ _ q14 (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q180)))
     have q185 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.leftMark _ _ _ _ q184)
     have q186 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q85 q183) _ q185
     have q187 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q186
     have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18 _ q187 (@Tropic.checked q13 _ _ 51 rfl rfl)
     have q189 := Tropic.Mag.marked _ _ _ _ _ q65 (@Tropic.Mag.rightMark q13 _ _ q14 (@Tropic.Mag.leftMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q180)))
     have q190 := Tropic.Mag.plus _ _ _ _ q189 _ (@Tropic.Mag.weak q13 _ _ q53 q14 _ q73 _ _ q65 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.leftMark _ _ _ _ q184))
     have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q190
     have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q191 q74
     have q193 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q182 q188) q192
     have q194 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ _ _ _ q76 (@Tropic.Mag.rightMark q13 _ _ _ (@Tropic.Mag.leftMark q13 _ _ _ q180))) _ (@Tropic.Mag.weak q13 _ _ q53 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) _ _ q76
       (Tropic.Step.cost_lb q13 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.leftMark _ _ _ _ q184))
     have q195 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q194
     have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) q16 q18 _ q195 (@Tropic.checked q13 _ _ 51 rfl rfl)
     have q197 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q196) (@Tropic.Mag.forceOut q13 _ _ _ q15 _ q52 _ _ q51 q20 q18 _ q181 q58)
     have q199 := Tropic.Mag.strong _ _ q54 _ _ _ q52 _ _ q131 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q18
     have q200 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q54 _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.ofOne q13 _ _ q52)) 2) _ (Tropic.Mag.plus _ _ _ _ q149 _ q199)
     have q203 := fun (q198 : ¬Tropic.Cmp q13 (Scale.v G) q38 q15) => have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q198 q18 _ q200 (@Tropic.checked q13 _ _ 51 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q201) :)
     have q204 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q203)
     have q205 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q15 q50) (@Iff.refl _) q204
     have q208 := fun (q206 : Tropic.Good q13 false false q38) => Tropic.Step.cmp_z _ _ _ _ q127 (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q30 q38 rfl _ _) q206)
     have q210 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 q30) q24) q14) (Q 509999900)) (Scale.v G)) _ (@Tropic.Mag.negUnit q13 _ _
       (@Tropic.Mag.ofOne q13 _ _ q52))
     have q211 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 q30) q24) q14) (Q 509999900)) (Scale.v G)) _ (@Tropic.Mag.ofInv q13 _ q30 _ q131 q38 _
       (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q127))
     have q216 := fun (q179 : Tropic.Promo q13 true q38 q50) => have q209 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q179) q208 :); have q212 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ _ q30 _ q124
       (@Tropic.Mag.rightMark q13 _ q53 q30 q184)) _ (@Tropic.Mag.plus q13 _ _ _ (@Tropic.Mag.weak q13 _ _ q53 q30 _ q131 _ _ q124 (Tropic.Step.cost_lb q13 q30) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.leftMark _ _ _ _ q184)) _
       (@Tropic.Mag.weak q13 _ _ q53 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q50 _ (@Tropic.spot_intro q13 _ 38 q50 51 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q179) q208 (Tropic.Mag.leftMark _ _ _ _ q184))) :);
       have q213 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q210 _ q211) _ q212 :); have q214 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 38 q50 51 rfl rfl) _ _ q52 q205 q209 _ q213
       (@Tropic.checked q13 _ _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q214) :)
     have q217 := Tropic.Op.subRow q13 q38 (Scale.R.val (Scale.res G tread))
     have q218 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q219 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q175 q218
     have q220 := Tropic.X.NF.sub _ _ _ _ _ _ _ q217 (Tropic.X.NF.atom q13 q38) q174 q219
     have q221 := Tropic.X.D.lack q13 q38 true q50 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13))))) q220 q216
     have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q222 q175 q103
     have q224 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q225 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))
     have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q224 q175 q225
     have q227 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q38 _ _ _ q178 q172) (Tropic.X.D.negate _ _ _ _ _ q221 q223) q226
     have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q230 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q231 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q232 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q230 q231
     have q233 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q237 := fun (q171 : ¬Tropic.Promo q13 true q38 q34) => have q229 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q13 q38 _ q34 _ (Tropic.X.NF.atom q13 q34) q171) q228 :); have q234 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q229 q227 q232) (Tropic.X.NF.atom q13 q38) q233 :); have q235 := (Iff.mp (Tropic.Step.inv_good q13 q30 q38 rfl true true) q234 :);
       (@Iff.mp (0 < q30) (¬Tropic.Good q13 true true q30) (Tropic.Op.ltNot q13 q116 q30) (@And.left _ _ (@Q_large _)) q235 :)
     have q238 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q237)
     have q249 := fun (q247 : ¬Tropic.Good q13 true false q34) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q237) (Tropic.Step.sign_cover _ _ q247)
     let q252 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Bins.err (bins G))) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
     have q253 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q252
     have q254 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q253 rfl
     let q255 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * 1))
     let q256 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q252
     have q257 := Tropic.Op.scaleMul q13 2 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Bins.err (bins G))) (@Scale.R.val G 1)) q255 1 2 rfl (Tropic.Op.castRow q13 2)
     have q258 := Tropic.Op.flipMul q13 (Scale.R.val (Bins.err (bins G))) q15 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Bins.err (bins G))) (@Scale.R.val G 1)) rfl
     have q259 := Tropic.Op.scaleMul _ _ _ _ _ _ q258 (Tropic.Op.oneRow q13)
     have q260 := Tropic.X.NF.atom q13 (Scale.R.val (Bins.err (bins G)))
     have q261 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
     have q262 := Tropic.X.NF.scale q13 (Scale.R.val (Bins.err (bins G))) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Bins.err (bins G))) (@Scale.R.val G 1)) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q252) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q252) 0 1 0 0 rfl q259 q260 q261
     have q263 := Tropic.X.NF.scale q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Bins.err (bins G))) (@Scale.R.val G 1)) q255 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
       (⟨1, 0, 0⟩) q252) q256 0 2 1 0 (@Eq.refl Bool true) q257 q262 q254
     let q264 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
     let q265 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q256 q264
     have q266 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q264 q256
     have q267 := Tropic.X.NF.add q13 q36 q255 q40 q264 q256 q265 (@Eq.refl (Hy ℝ) q40) (Tropic.X.NF.atom q13 q36) q263 q266
     have q268 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q252 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q270 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q268 q269 q103
     let q272 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
     let q273 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
     let q274 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) q273)
     have q275 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q273
     have q276 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q22 _ _ _ 1 q275
     have q277 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q276 rfl
     have q278 := Tropic.X.NF.mul q13 q22 q32 q33 q272 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q273) q274 (@Eq.refl (Hy ℝ) q33) (Tropic.X.NF.atom q13 q22) (Tropic.X.NF.atom q13 q32) q277
     have q279 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
     have q280 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q32 _ _ _ 1 q279
     have q281 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q22 _ _ _ 1 q280
     have q282 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q281 (@Eq.refl Bool true)
     have q283 := Tropic.X.NF.mul q13 q34 q33 q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) q274
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))))) rfl (Tropic.X.NF.atom q13 q34) q278 q282
     have q284 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q252 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q286 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))))
     have q287 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q285 q286
     have q288 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q284 q287 q286
     have q289 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q35 q40) q283 q267 q288
     have q290 := Tropic.Op.leSub q13 q35 q40
     have q291 := Iff.mp (@RTrop.le G _ _) h
     have q292 := (Iff.mp q290 (by exact_mod_cast q291) : (Tropic.Good q13 true true (Tropic.Op.sub q13 q35 q40)))
     have q293 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q294 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q285 q293 q103
     have q295 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q284 q294 q103
     have q296 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q289 q292) q295
     have q297 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))))
     have q298 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q285 q297
     have q299 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q284 q298 q297
     have q300 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q32 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q305 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q43 q30) q24
     let q306 := Tropic.Mag.join q13 q305 q14
     let q307 := Tropic.Mag.join q13 q306 q26
     have q308 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q307)
     have q309 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)
     have q310 := Tropic.Mag.marked _ _ _ _ _ q124 (Tropic.Mag.rightMark _ _ _ _ q309)
     have q311 := Tropic.Mag.plus _ _ _ _ q310 _ (@Tropic.Mag.weak q13 _ q307 q53 q30 _ q131 _ _ q124 (Tropic.Step.cost_lb q13 q30) (Tropic.Step.cmp_z _ _ _ _ q127) (@Tropic.Mag.twoMark q13 q307))
     have q312 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q311
     have q313 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q131 q127 q18 _ q312 q132
     have q314 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q307 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ (@Tropic.Mag.plus q13 _ q307 _ (@Tropic.Mag.marked q13 _ q307 q24 _ q85 (@Tropic.Mag.rightMark q13 q307 _ q24
       (Tropic.Mag.leftMark _ _ _ _ q308))) _ (@Tropic.Mag.weak q13 _ q307 q53 q24 _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q13 q307)))
     have q315 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18 _ q314 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q316 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q307 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ (@Tropic.Mag.plus q13 _ q307 _ (@Tropic.Mag.marked q13 _ q307 q14 _ q65 (@Tropic.Mag.rightMark q13 q307 q305 q14 q308)) _
       (@Tropic.Mag.weak q13 _ q307 q53 q14 _ q73 _ _ q65 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.twoMark q13 q307)))
     have q317 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q316 q74
     have q318 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q313 q315) q317
     have q321 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q306 _ q24 (@Tropic.Mag.leftMark q13 q306 q305 q14 (@Tropic.Mag.rootMark q13 q306)))
     have q322 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q124 q321) _ (@Tropic.Mag.weak q13 _ q306 q53 q30 _ q131 _ _ q124 (Tropic.Step.cost_lb q13 q30) (Tropic.Step.cmp_z _ _ _ _ q127) (@Tropic.Mag.twoMark q13 q306))
     have q323 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q306 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q322
     have q324 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q131 q127 q18 _ q323 q132
     have q325 := Tropic.Mag.marked _ _ _ _ _ q85 (@Tropic.Mag.rightMark q13 q306 _ q24 (@Tropic.Mag.leftMark q13 q306 q305 q14 (@Tropic.Mag.rootMark q13 q306)))
     have q326 := Tropic.Mag.plus _ _ _ _ q325 _ (@Tropic.Mag.weak q13 _ q306 q53 q24 _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q13 q306))
     have q327 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q306 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q326
     have q328 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18 _ q327 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ q306 q14 _ q65 (@Tropic.Mag.rightMark q13 q306 q305 q14 (@Tropic.Mag.rootMark q13 q306))) _ (@Tropic.Mag.weak q13 _ q306 q53 q14 _ q73 _ _ q65 (Tropic.Step.cost_lb q13 q14)
       (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.twoMark q13 q306))
     have q330 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q306 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q329
     have q331 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q330 q74
     have q332 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q324 q328) q331
     have q335 := fun (q333 : Tropic.Good q13 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q333)
     have q342 := fun (q320 : Tropic.Cmp q13 q53 q25 q15) => have q336 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl) _ _ q52 q320 q335 (Tropic.Mag.twoMark q13 q306) :); have q337 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q13 _ q306 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ q336 :); have q338 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl) _ q337
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); have q339 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) _ _ q52 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16) q338 :);
       have q340 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) q16 q18 _ q339 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q332 q340) :)
     have q345 := Tropic.Mag.rootMark q13 (Tropic.Mag.join q13 (Tropic.Mag.join q13 q53 (Q 509999900)) (Scale.v G))
     have q346 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ q52 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q20) (Tropic.Mag.rightMark _ _ _ _ q345)
     have q347 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q51 q57 q18 _ q346 q58
     have q348 := Tropic.Mag.joinOut _ _ _ _ q347 (@Tropic.Mag.forceOut q13 _ _ _ q15 _ q52 _ _ q51 q20 q18 _ q346 q58)
     have q351 := fun (q344 : ¬Tropic.Cmp q13 (Scale.v G) q17 q15) => have q349 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl) q344 q18 _ (@Tropic.Mag.weak q13 _ _ _ q17 _
       (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl) q15 _ q52 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q13 q53 q25 q17 (Tropic.Step.cost_ub _ _ q342) q335) (@Tropic.Mag.rightMark q13 _ q53 _ (@Tropic.Mag.leftMark q13 _ _ _ q345)))
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q348 q349) :)
     have q352 := Tropic.Op.impApp _ _ (@Scale.res_approx G q17) (Classical.byContradiction q351)
     have q353 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q15 q41) (@Iff.refl _) q352
     have q354 := Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.cost_ub _ _ q342) q335
     have q355 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.scaleLB q13 _ q54 q17 _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl))
     have q359 := fun (q343 : Tropic.Cmp q13 q53 q17 q41) => have q356 := (Tropic.Mag.plus _ _ _ _ q355 _ (@Tropic.Mag.plus q13 _ q54 _ (@Tropic.Mag.weak q13 _ q54 q53 q25 _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl) q17 _
       (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl) (Tropic.Step.cost_ub _ _ q342) q335 q160) _ (@Tropic.Mag.weak q13 _ q54 q53 q17 _ (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl) q41 _
       (@Tropic.spot_intro q13 _ 30 q41 51 rfl rfl) q343 q354 q160)) :); have q357 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 30 q41 51 rfl rfl) _ _ q52 q353 (Tropic.Step.cmp_link _ _ _ _ q343 q354) _ q356
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q357) :)
     have q360 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q361 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q362 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q360 q361
     have q363 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q17 q26) (Tropic.X.NF.atom q13 q17) (Tropic.X.NF.atom q13 q26) q362
     have q364 := Tropic.X.D.small q13 false q17 false q41 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q17 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13))))) q363 q359
     have q366 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q367 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q366 q361
     have q370 := fun (q319 : ¬Tropic.Cmp q13 q53 q17 q26) => have q365 := (Tropic.X.D.small q13 false q17 false q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (Tropic.X.NF.atom q13 q26) q319 :); have q368 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q365 q364 q367) (Tropic.X.NF.atom q13 q17) :);
       (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.cost_ub _ _ q342) q335 q368 :)
     have q371 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q370) q354
     have q372 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 12 q26 51 rfl rfl
     have q373 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 11 (Tropic.Step.cost q13 q26) 51 rfl rfl
     have q374 := Tropic.Mag.weak _ _ _ q53 _ _ q372 _ _ q373 (Tropic.Step.cost_lb q13 q26) q371 (Tropic.Mag.twoMark q13 q307)
     have q375 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ q307 q26 _ (@Tropic.spot_intro q13 _ 11 _ 51 rfl rfl) (@Tropic.Mag.rightMark q13 q307 q306 q26 (Tropic.Mag.rootMark q13 q307))) _ q374
     have q376 := Tropic.Mag.plus _ _ _ _ q375 _ (@Tropic.Mag.plus q13 _ q307 _ (@Tropic.Mag.weak q13 _ q307 q53 q25 _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl) q17 _ (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl)
       (Tropic.Step.cost_ub _ _ q342) q335 (Tropic.Mag.twoMark q13 q307)) _ (@Tropic.Mag.weak q13 _ q307 q53 q17 _ (@Tropic.spot_intro q13 _ 13 q17 51 rfl rfl) q26 _ q372 (Classical.byContradiction q370) q354 (Tropic.Mag.twoMark q13 q307)))
     have q377 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 10 q25 51 rfl rfl) _ q376 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q378 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) _ _ q52 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16) q377
     have q379 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 6 _ 51 rfl rfl) q16 q18 _ q378 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q382 := fun (q380 : Tropic.Cmp q13 q26 q15 (Scale.R.val (Ray.d2 U W))) => Iff.mp (Iff.refl (¬Grow (rich G) 1 (Ray.d2 U W))) e (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q380)
     have q387 := Tropic.Step.square q13 q36 q37 (Tropic.Op.powTwo q13 q36)
     have q388 := Tropic.Op.subRow q13 q37 (Scale.R.val (Ray.d2 U W))
     have q389 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
     have q390 := @Cash.Proof.preB _ (Tropic.X.NF.setup q13) q36 _ _ _ 1 1 q389
     have q391 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
     have q392 := Tropic.X.NF.mul _ q36 q36 q37 _ _ _ (Tropic.Op.powTwo q13 q36) (Tropic.X.NF.atom q13 q36) (Tropic.X.NF.atom q13 q36) q391
     have q393 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Ray.d2 U W)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q394 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q395 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q393 q394
     have q396 := Tropic.X.NF.sub _ _ _ _ _ _ _ q388 q392 (Tropic.X.NF.atom q13 (Scale.R.val (Ray.d2 U W))) q395
     have q397 := Tropic.Op.leSub q13 q37 (Scale.R.val (Ray.d2 U W))
     have q398 := @Iff.mp (Scale.R.val (Ray.over U W ^ 2) ≤ Scale.R.val (Ray.d2 U W) :) (Tropic.Good q13 true true (Tropic.Op.sub q13 q37 (Scale.R.val (Ray.d2 U W)))) q397 (@Iff.mp _ _ (@RTrop.le G _ _) (@over_sq G κ C _ U W))
     have q399 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q400 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q399 q393 q103
     have q401 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q37 _ _ _ q396 q398) q400
     have q402 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Ray.d2 U W)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q404 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q405 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q393 q404
     have q407 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q413 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 20 q22 51 rfl rfl
     have q414 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 21 q31 51 rfl rfl
     have q420 := fun (q418 : Tropic.Good q13 false false q43) => @Iff.mp (0 < q43) (¬Tropic.Good q13 true true q43) (Tropic.Op.ltNot q13 q116 q43) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q43 true q418)
     have q423 := fun (q421 : Tropic.Good q13 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q421)
     have q427 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 14 q29 51 rfl rfl
     have q432 := fun (q430 : Tropic.Good q13 false false q42) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q430)
     have q437 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 32 q43 51 rfl rfl
     have q438 := @Iff.mp _ (¬Tropic.Cmp q13 q53 q43 q15) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q439 := Tropic.checked q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h => q24))
                                          (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13 (Q 509999900))
                                          fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h => Tropic.Step.cost q13 q26)
                                          (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27) (Tropic.fork q13 17 (fun h => q30) fun h =>
                                          Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W)) fun h => q22) (Tropic.fork q13 21 (fun h => q31)
       (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h => q37) fun h => q38)))) (Tropic.fork q13 33
       (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35 (Tropic.fork q13 34 (fun h => q45) fun h => q46)
       (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 32))))) 51 rfl rfl
     have q441 := fun (q429 : Tropic.Cmp q13 q53 q42 q15) => have q433 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl) _ _ q52 q429 q432 (Tropic.Mag.rootMark q13 q53) :); have q434 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q13 _ q53 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ q433 :); have q435 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl) _ q434
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); have q436 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 32 q43 51 rfl rfl) _ _ q52 (@And.right _ _ (@QS_cmp _)) q420 q435 :);
       have q440 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q437 q438 q18 _ q436 q439 :); (Tropic.Mag.finish _ _ q440 :)
     have q446 := fun (q443 : ¬Tropic.Cmp q13 (Scale.v G) q27 q15) => have q444 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q443 q18 _ (@Tropic.Mag.weak q13 _ q119 q43 q27 _
       (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q15 _ q52 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q13 q53 q42 q27 (Tropic.Step.cost_ub _ _ q441) q432) (@Tropic.Mag.rightMark q13 q119 q53 q43
       (@Tropic.Mag.leftMark q13 q119 _ q30 q123))) (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q444) :)
     have q447 := Tropic.Op.impApp _ _ (@Scale.res_approx G q27) (Classical.byContradiction q446)
     have q448 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v G) q15 q44) (@Iff.refl _) q447
     have q449 := Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.cost_ub _ _ q441) q432
     have q450 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.scaleLB q13 _ q54 q27 _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl))
     have q454 := fun (q442 : Tropic.Cmp q13 q53 q27 q44) => have q451 := (Tropic.Mag.plus _ _ _ _ q450 _ (@Tropic.Mag.plus q13 _ q54 _ (@Tropic.Mag.weak q13 _ q54 q53 q42 _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl) q27 _
       (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) (Tropic.Step.cost_ub _ _ q441) q432 q160) _ (@Tropic.Mag.weak q13 _ q54 q53 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q44 _
       (@Tropic.spot_intro q13 _ 33 q44 51 rfl rfl) q442 q449 q160)) :); have q452 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 33 q44 51 rfl rfl) _ _ q52 q448 (Tropic.Step.cmp_link _ _ _ _ q442 q449) _ q451
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q452) :)
     let q455 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q456 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q457 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q458 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q456 q457
     have q459 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q27 q28) (Tropic.X.NF.atom q13 q27) (Tropic.X.NF.atom q13 q28) q458
     have q460 := Tropic.X.D.small q13 false q27 false q44 q455 q459 q454
     have q462 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q463 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q462 q457
     have q466 := fun (q428 : ¬Tropic.Cmp q13 q53 q27 q28) => have q461 := (Tropic.X.D.small q13 false q27 false q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (Tropic.X.NF.atom q13 q28) q428 :); have q464 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q461 q460 q463) (Tropic.X.NF.atom q13 q27) :);
       (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.cost_ub _ _ q441) q432 q464 :)
     have q467 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q466) q449
     have q468 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q13 _ 15 q28 51 rfl rfl) _ _ q427 (Tropic.Step.cost_lb q13 q28) q467 (Tropic.Mag.rootMark q13 q53)
     have q474 := fun (q417 : Tropic.Cmp q13 q53 q29 q15) => have q424 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 14 q29 51 rfl rfl) _ _ q52 q417 q423 (Tropic.Mag.rootMark q13 q53) :); have q425 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q13 _ q53 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ q424 :); have q426 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 14 q29 51 rfl rfl) _ q425
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); have q469 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q427 q426) _ q468 :); have q470 := (Tropic.Mag.plus _ _ _ _ q469 _ (@Tropic.Mag.plus q13 _ q53 _
       (@Tropic.Mag.weak q13 _ q53 q53 q42 _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl) q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) (Tropic.Step.cost_ub _ _ q441) q432 (Tropic.Mag.rootMark q13 q53)) _
       (@Tropic.Mag.weak q13 _ q53 q53 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q28 _ (@Tropic.spot_intro q13 _ 15 q28 51 rfl rfl) (Classical.byContradiction q466) q449 (Tropic.Mag.rootMark q13 q53))) :);
       have q471 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 31 q42 51 rfl rfl) _ q470 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); have q472 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q13 _ 32 q43 51 rfl rfl) _ _ q52 (@And.right _ _ (@QS_cmp _)) q420 q471 :); have q473 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q437 q438 q18 _ q472 q439 :); (Tropic.Mag.finish _ _ q473 :)
     have q475 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 15 q28 51 rfl rfl
     have q476 := Tropic.Mag.weak _ _ _ q53 _ _ q427 _ _ q475 (Tropic.Step.cost_ub _ _ q474) q423 (Tropic.Mag.twoMark q13 q307)
     have q477 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q307 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ q476
     have q480 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q54 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.scaleLB q13 _ q54 q28 _ q427)
     have q484 := fun (q479 : Tropic.Cmp q13 q53 q28 q44) => have q481 := (Tropic.Mag.plus _ _ _ _ q480 _ (@Tropic.Mag.plus q13 _ q54 _ (@Tropic.Mag.weak q13 _ q54 q53 q29 _ q427 q28 _ q475 (Tropic.Step.cost_ub _ _ q474) q423 q160) _
       (@Tropic.Mag.weak q13 _ q54 q53 q28 _ q475 q44 _ (@Tropic.spot_intro q13 _ 33 q44 51 rfl rfl) q479 q467 q160)) :); have q482 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 33 q44 51 rfl rfl) _ _ q52 q448
       (Tropic.Step.cmp_link _ _ _ _ q479 q467) _ q481 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q482) :)
     have q485 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q486 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q485 q456 q103
     have q487 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ q459 q484) q486
     have q489 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q490 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q485 q489
     have q493 := fun (q478 : ¬Tropic.Cmp q13 q53 q28 q27) => have q488 := (Tropic.X.D.small q13 false q28 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q27
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (Tropic.X.NF.atom q13 q27) q478 :); have q491 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q488 q487 q490) (Tropic.X.NF.atom q13 q28) :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q466) q449 q491 :)
     have q494 := Tropic.Mag.weak _ _ _ _ _ _ q475 _ _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) (Classical.byContradiction q493) q467 (Tropic.Mag.twoMark q13 q307)
     have q495 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q307 q43 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q15 _ q52 (@And.left _ _ (@QS_cmp _)) q449 (@Tropic.Mag.leftMark q13 q307 q43 q30 q309)) _ q494
     have q496 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q13 _ 14 q29 51 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q477 _ q495) (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q501 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 24 q34 51 rfl rfl
     have q502 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 23 q33 51 rfl rfl
     have q503 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 25 q35 51 rfl rfl
     have q506 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 26 q36 51 rfl rfl
     have q507 := Tropic.spot_intro q13 ({ base := 51, env := Tropic.fork q13 18 (Tropic.fork q13 8 (Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q15) fun h => Q 510000000) (Tropic.fork q13 2 (fun h => q23) fun h =>
                                             q24)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h => q14) fun h => Tropic.Step.cost q13 q14) (Tropic.fork q13 6 (fun h => Q 509999900) (Tropic.fork q13 7 (fun h => Tropic.Step.cost q13
                                             (Q 509999900)) fun h => q21)))) (Tropic.fork q13 13 (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => Tropic.Step.cost q13 q24) fun h => q25) (Tropic.fork q13 11 (fun h =>
                                             Tropic.Step.cost q13 q26) (Tropic.fork q13 12 (fun h => q26) fun h => q17))) (Tropic.fork q13 15 (Tropic.fork q13 14 (fun h => q29) fun h => q28) (Tropic.fork q13 16 (fun h => q27)
                                             (Tropic.fork q13 17 (fun h => q30) fun h => Tropic.Step.cost q13 q30))))) (Tropic.fork q13 28 (Tropic.fork q13 23 (Tropic.fork q13 20 (Tropic.fork q13 19 (fun h => Scale.R.val (Ray.d2 U W))
       fun h => q22) (Tropic.fork q13 21 (fun h => q31) (Tropic.fork q13 22 (fun h => q32) fun h => q33))) (Tropic.fork q13 25 (Tropic.fork q13 24 (fun h => q34) fun h => q35) (Tropic.fork q13 26 (fun h => q36) (Tropic.fork q13 27 (fun h =>
       q37) fun h => q38)))) (Tropic.fork q13 33 (Tropic.fork q13 30 (Tropic.fork q13 29 (fun h => q40) fun h => q41) (Tropic.fork q13 31 (fun h => q42) (Tropic.fork q13 32 (fun h => q43) fun h => q44))) (Tropic.fork q13 35
       (Tropic.fork q13 34 (fun h => q45) fun h => q46) (Tropic.fork q13 36 (fun h => q47) (Tropic.fork q13 37 (fun h => q49) fun h => q50))))) }) 27 q37 51 rfl rfl
     have q512 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q307 _ (@Tropic.Mag.ofInv q13 _ q30 _ q131 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q127))) 2
     have q513 := Tropic.Mag.plus _ _ _ _ q512 _ (@Tropic.Mag.plus q13 _ q307 _ (@Tropic.Mag.times q13 _ q307 _ q310 2) _ (@Tropic.Mag.times q13 _ q307 _ (@Tropic.Mag.weak q13 _ q307 q53 q30 _ q131 _ _ q124 (Tropic.Step.cost_lb q13 q30)
       (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q13 q307)) 2))
     have q522 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q13 _ q48) (@Iff.mp _ _ (@RTrop.eq G _ _) (@err G qi1)))
     have q523 := Tropic.Op.subRow q13 (Scale.R.val (Bins.err (bins G))) q48
     have q524 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q525 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q252)
     have q526 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q524 q525
     have q527 := Tropic.X.NF.sub _ _ _ _ _ _ _ q523 q260 (Tropic.X.NF.atom q13 q48) q526
     have q528 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q253 rfl
     have q529 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
     have q530 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) q529 (@Eq.refl Bool true)
     have q531 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q252)
     have q532 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q530 q528 q531
     have q533 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q40 _ _ _ q527 q522) q532
     have q534 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q252))
     have q536 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
     have q537 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q38 _ _ _ 1 q536
     have q538 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q537 (@Eq.refl Bool true)
     have q539 := Tropic.X.NF.mul _ q38 _ q47 _ _ _ (Tropic.Op.divRow q13 q38 q45) (Tropic.X.NF.atom q13 q38) (Tropic.X.NF.atom q13 q46) q538
     have q541 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q13 q305 _ q24 (@Tropic.Mag.rootMark q13 q305))
     have q542 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q124 q541) _ (@Tropic.Mag.weak q13 _ q305 q53 q30 _ q131 _ _ q124 (Tropic.Step.cost_lb q13 q30) (Tropic.Step.cmp_z _ _ _ _ q127) (@Tropic.Mag.twoMark q13 q305))
     have q543 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q305 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q542
     have q544 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q131 q127 q18 _ q543 q132
     have q545 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q13 _ q305 q24 _ q85 (@Tropic.Mag.rightMark q13 q305 _ q24 (@Tropic.Mag.rootMark q13 q305))) _ (@Tropic.Mag.weak q13 _ q305 q53 q24 _
       (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) _ _ q85 (Tropic.Step.cost_lb q13 q24) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q13 q305))
     have q546 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q305 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ q545
     have q547 := Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18 _ q546 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q548 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q305 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.weak q13 _ q305 q53 q29 _ q427 q28 _ q475 (Tropic.Step.cost_ub _ _ q474) q423
       (@Tropic.Mag.twoMark q13 q305))
     have q549 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q13 q305 _ q24 (@Tropic.Mag.rootMark q13 q305))
     have q550 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) _ _ q52 (@And.left _ _ (@QS_cmp _)) q449 q549
     have q551 := Tropic.Mag.plus _ _ _ _ q550 _ (@Tropic.Mag.weak q13 _ q305 q53 q28 _ q475 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) (Classical.byContradiction q493) q467 (@Tropic.Mag.twoMark q13 q305))
     have q552 := Tropic.Mag.forceMark _ _ _ _ _ q427 _ (Tropic.Mag.plus _ _ _ _ q548 _ q551) (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q558 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q559 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q560 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q558 q559
     have q561 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q45 q14) (Tropic.X.NF.atom q13 q45) (Tropic.X.NF.atom q13 q14) q560
     have q562 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q45 q14) (@QN_cast _))
     have q563 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q565 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q566 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q567 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q565 q566
     have q571 := fun (q557 : ¬Tropic.Cmp q13 q53 q14 q45) => have q564 := (Tropic.X.D.small q13 true q14 true q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q45 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (Tropic.X.NF.atom q13 q45) q557 :); have q568 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q564 q563) (Tropic.X.D.good _ _ q14 _ _ _ q561 q562) q567 :);
       have q569 := (Tropic.X.D.doneNeg _ _ _ _ _ q568 (Tropic.X.NF.atom q13 q14) q558 :); (@Iff.mp (0 < q14) (¬Tropic.Good q13 true true q14) (Tropic.Op.ltNot q13 q116 q14) (@And.left _ _ (@Q_large _)) q569 :)
     have q572 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q571) (Tropic.Step.cmp_z _ _ _ _ q68)
     have q573 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q154 _ _ q155 rfl q572)
     have q576 := fun (q574 : Tropic.Good q13 false false q46) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q571) (Tropic.Step.cmp_z _ _ _ _ q68) (@Iff.mp _ _ (Tropic.Step.inv_good q13 q45 q46 rfl false false) q574)
     have q577 := Tropic.Step.prod_nz q13 q38 q46 q47 (Tropic.Op.divRow q13 q38 q45) q208 q576
     have q578 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) _ _ q155 _ _ (@Tropic.spot_intro q13 _ 36 q47 51 rfl rfl) (Tropic.Op.divRow q13 q38 q45) q577
     have q579 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q305 _ q578) _ (@Tropic.Mag.weak q13 _ q305 q53 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q34 _ q501 q238 q208 (@Tropic.Mag.twoMark q13 q305))
     have q580 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q305 _ q573) _ q579
     let q586 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13))))
     have q588 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13))))
     have q589 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q588 (@Eq.refl Bool true)
     have q590 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q586
     have q591 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q524 q590
     have q592 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q47 q48) q539 (Tropic.X.NF.atom q13 q48) q591
     have q594 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q588 rfl
     have q595 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q529 rfl
     have q596 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q46
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13))))
     have q597 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q594 q595 q596
     have q598 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q13)))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q599 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q600 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q598 q599
     have q602 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q603 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q252)
     have q604 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q602 q603
     have q605 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q252) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
     have q606 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q604 q605
     have q607 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q284 q285 q103
     have q614 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.weak q13 _ q119 q53 q29 _ q427 q28 _ q475 (Tropic.Step.cost_ub _ _ q474) q423 q128)
     have q615 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q119 q43 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) q15 _ q52 (@And.left _ _ (@QS_cmp _)) q449 (@Tropic.Mag.rightMark q13 q119 q53 q43
       (@Tropic.Mag.leftMark q13 q119 _ q30 q123))) _ (@Tropic.Mag.weak q13 _ q119 q53 q28 _ q475 q27 _ (@Tropic.spot_intro q13 _ 16 q27 51 rfl rfl) (Classical.byContradiction q493) q467 q128)
     have q616 := Tropic.Mag.forceMark _ _ _ _ _ q427 _ (Tropic.Mag.plus _ _ _ _ q614 _ q615) (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true))
     have q621 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _ (@Tropic.Mag.ofInv q13 _ q30 _ q131 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q127))) _ (Tropic.Mag.plus _ _ _ _ q125 _ q129)
     have q630 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q631 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q632 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q631 q98
     have q633 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q21 q22) (Tropic.X.NF.atom q13 q21) (Tropic.X.NF.atom q13 q22) q632
     have q635 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q102 q631 q103
     have q636 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q13 q21 q24) (@QN_cast _))
     have q637 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q272 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q94)
     have q638 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q94) q272)
     have q639 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q109 q637 q638
     have q641 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q94)
     have q642 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q631 q641
     have q651 := fun (q1 : ¬Much (peak G) q10 (countR G)⁻¹) => have q241 := (fun (q240 : ¬Grow (peak G) (countR G)⁻¹ q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q240) :); have q242 := (@Iff.mp _ (Tropic.Cmp q13 q28 q31 q32) (@RTrop.grow G
       (peak G) ((countR G)⁻¹) q10) (Classical.byContradiction q241) :); have q628 := (fun (q117 : Tropic.Promo q13 true q24 q22) => have q239 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117)
       (Tropic.Step.cmp_z _ _ _ _ q88) :); have q245 := (fun (q243 : Tropic.Good q13 false false q31) => Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q117) (Tropic.Step.cmp_z _ _ _ _ q88) (@Iff.mp _ _
       (@Tropic.Step.inv_good q13 q22 q31 rfl _ _) q243) :); have q246 := (Tropic.Step.prod_nz q13 q22 q32 q33 rfl q239 (Tropic.Step.cmp_link _ _ _ _ q242 q245) :); have q385 := (Tropic.Step.prod_nz q13 q34 q33 q35 rfl
       (Tropic.Step.cmp_link _ q53 _ _ q238 q208) q246 :); have q415 := (Tropic.Mag.ofInv _ _ _ _ q413 _ _ q414 (@Eq.refl (Hy ℝ) q31) q239 :); have q416 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q307 _ q415) 2 :);
       have q497 := (Tropic.Mag.weak _ _ _ _ _ _ q414 _ _ (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q242 q245 q496 :); have q498 := (Tropic.Mag.plus _ _ _ _ q416 _ (Tropic.Mag.times _ _ _ _ q497 2) :);
       have q499 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q307 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ q498 :); have q500 := (Tropic.Mag.ofUnit _ _ q307 _ (@Tropic.Mag.negUnit q13 _ _
       (@Tropic.Mag.ofMul q13 _ q22 _ q413 q32 _ (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q33 _ (@Tropic.spot_intro q13 _ 23 q33 51 (@Eq.refl (Hy ℝ) q33) rfl) (@Eq.refl (Hy ℝ) q33) q246)) :);
       have q504 := (Tropic.Mag.ofMul _ _ _ _ q501 _ _ q502 _ _ q503 (@Eq.refl (Hy ℝ) q35) q385 :); have q505 := (Tropic.Mag.ofUnit _ _ q307 _ (Tropic.Mag.negUnit _ _ _ q504) :); have q553 := (Tropic.Mag.weak _ _ _ _ _ _ q414 _ _
       (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q242 q245 q552 :); have q554 := (Tropic.Mag.ofUnit _ _ q305 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q22 _ q413 q32 _ (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q33 _ q502
       (@Eq.refl (Hy ℝ) q33) q246)) :); have q555 := (Tropic.Mag.plus _ _ _ _ q554 _ (@Tropic.Mag.ofUnit q13 _ q305 _ (Tropic.Mag.negUnit _ _ _ q504)) :); have q556 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q13 _ q305 _
       (@Tropic.Mag.ofUnit q13 _ q305 _ (@Tropic.Mag.ofOne q13 _ _ q52)) _ (@Tropic.Mag.ofUnit q13 _ q305 _ q415)) _ (Tropic.Mag.plus _ _ _ _ q553 _ q555) :); have q613 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ q119 _
       (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofOne q13 _ _ q52))) _ (@Tropic.Mag.ofUnit q13 _ q119 _ q415) :); have q617 := (Tropic.Mag.weak _ _ _ _ _ _ q414 _ _ (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q242 q245 q616 :);
       have q618 := (Tropic.Mag.ofUnit _ _ q119 _ (@Tropic.Mag.negUnit q13 _ _ (@Tropic.Mag.ofMul q13 _ q22 _ q413 q32 _ (@Tropic.spot_intro q13 _ 22 q32 51 rfl rfl) q33 _ q502 (@Eq.refl (Hy ℝ) q33) q246)) :);
       have q619 := (Tropic.Mag.plus _ _ _ _ q618 _ (@Tropic.Mag.ofUnit q13 _ q119 _ (Tropic.Mag.negUnit _ _ _ q504)) :); have q620 := (Tropic.Mag.plus _ _ _ _ q613 _ (Tropic.Mag.plus _ _ _ _ q617 _ q619) :); have q626 := (fun
       (q118 : Tropic.Good q13 true false q31) => have q250 := (Tropic.Step.prod_sign q13 q22 q32 q33 rfl false false (@Iff.mp _ _ (@Tropic.Step.inv_good q13 q22 q31 rfl _ _) q118) (@Iff.mp _ _ (@RTrop.le G _ q10)
       (@Cut.nonneg G κ C _ _ _)) :); have q251 := (Tropic.Step.prod_sign q13 q34 q33 q35 rfl false false (Classical.byContradiction q249) q250 :); have q303 := (fun (q170 : ¬Tropic.Promo q13 true q35 q40) =>
       have q271 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q13 q35 true q40 q265 q267 q170) q270 :); have q301 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q271 q296 q299) q283 q300 :);
       (Tropic.Step.prod_nz q13 q34 q33 q35 rfl (Tropic.Step.cmp_link _ q53 _ _ q238 q208) q246 (Tropic.Step.sign_zero _ _ q251 q301) :) :); have q384 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q303) :); have q520 := (fun
       (q304 : Tropic.Cmp q13 q53 q40 q36) => have q386 := (Tropic.Step.cmp_link _ _ _ _ q304 (Tropic.Step.cmp_link _ q53 _ _ q384 q385) :); have q410 := (fun (q383 : ¬Tropic.Cmp q13 q53 q37 (Scale.R.val (Ray.d2 U W))) =>
       have q403 := (Tropic.X.D.small q13 true q37 true (Scale.R.val (Ray.d2 U W)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val (Ray.d2 U W)) (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (Tropic.X.NF.atom q13 (Scale.R.val (Ray.d2 U W))) q383 :); have q406 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q403 q402) q401 q405 :);
       have q408 := (Tropic.Step.sign_zero _ _ q387 (Tropic.X.D.doneNeg _ _ _ _ _ q406 q392 q407) :); (Tropic.Step.prod_nz q13 q36 q36 q37 (Tropic.Op.powTwo q13 q36) q386 q386 q408 :) :); have q411 := (Tropic.Step.prod_nz q13 q36 q36 q37
       (Tropic.Op.powTwo q13 q36) q386 q386 :); have q412 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q410) q411 :); have q508 := (Tropic.Mag.ofMul _ _ _ _ q506 _ _ q506 _ _ q507 (Tropic.Op.powTwo q13 q36) q411 :);
       have q509 := (Tropic.Mag.ofUnit _ _ q307 _ (Tropic.Mag.negUnit _ _ _ q508) :); have q510 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q505 2) _ q509 :); have q511 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.times _ _ _ _ q500 2) _ q510 :); have q514 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q307 _ (@Tropic.Mag.weak q13 _ q307 q53 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q34 _ q501 q238 q208
       (Tropic.Mag.twoMark q13 q307)) 2) _ (@Tropic.Mag.weak q13 _ q307 q53 q37 _ q507 _ _ (@Tropic.spot_intro q13 _ 19 _ 51 rfl rfl) (Classical.byContradiction q410) q411 (Tropic.Mag.twoMark q13 q307)) :);
       have q515 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q13 _ q307 _ (@Tropic.Mag.weak q13 _ q307 q53 q35 _ q503 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51 (@Eq.refl (Hy ℝ) q40) rfl) q384 q385 (Tropic.Mag.twoMark q13 q307)) 2) _
       (@Tropic.Mag.times q13 _ q307 _ (@Tropic.Mag.weak q13 _ q307 q53 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51 (@Eq.refl (Hy ℝ) q40) rfl) q36 _ q506 q304 (Tropic.Step.cmp_link _ q53 _ _ q384 q385) (Tropic.Mag.twoMark q13 q307)) 2) :);
       have q516 := (Tropic.Mag.plus _ _ _ _ q513 _ (Tropic.Mag.plus _ _ _ _ q514 _ q515) :); have q517 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q499 _ q511) _ q516 :); have q518 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q13 _ 19 _ 51 rfl rfl) _ _ q52 q382 q412 _ q517 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); have q519 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q318 q379) q518 :);
       (Tropic.Mag.finish _ _ q519 :) :); have q521 := (Tropic.X.D.small q13 true q40 true q36 q264 (Tropic.X.NF.atom q13 q36) q520 :); have q535 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q521 q269) q533 q534 :);
       have q585 := (fun (q540 : Tropic.Cmp q13 q53 q40 q47) => have q581 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q13 _ q305 q53 q35 _ q503 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51 (@Eq.refl (Hy ℝ) q40) rfl) q384 q385
       (@Tropic.Mag.twoMark q13 q305)) _ (@Tropic.Mag.plus q13 _ q305 _ (@Tropic.Mag.weak q13 _ q305 q53 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51 (@Eq.refl (Hy ℝ) q40) rfl) q47 _ (@Tropic.spot_intro q13 _ 36 q47 51 rfl rfl) q540
       (Tropic.Step.cmp_link _ q53 _ _ q384 q385) (@Tropic.Mag.twoMark q13 q305)) _ (@Tropic.Mag.weak q13 _ q305 q53 q14 _ q73 q45 _ q154 (Classical.byContradiction q571) (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.twoMark q13 q305))) :);
       have q582 := (Tropic.Mag.plus _ _ _ _ q556 _ (Tropic.Mag.plus _ _ _ _ q580 _ q581) :); have q583 := (Tropic.Mag.forceOut _ _ _ _ _ _ q52 _ _ q73 q68 q18 _ q582 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :);
       have q584 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q544 q547) q583 :); (Tropic.Mag.finish _ _ q584 :) :); have q587 := (Tropic.X.D.small q13 true q40 true q47 q586 q539 q585 :); have q610 := (fun
       (q169 : ¬Tropic.Promo q13 false q40 q49) => have q593 := (Tropic.X.D.lack q13 q40 false q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q586 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q13) q48 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) q592 q169 :); have q601 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q587 q589)
       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q593 q597) q600 :); have q608 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q535 q601 q606) q267 q607 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q303) q608 :) :);
       have q611 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q610) :); have q612 := (Tropic.Step.cmp_link _ q53 _ _ q611 (Tropic.Step.cmp_link _ q53 _ _ q384 q385) :); have q622 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.weak q13 _ q119 q53 q38 _ (@Tropic.spot_intro q13 _ 28 q38 51 rfl rfl) q34 _ q501 q238 q208 q128) _ (@Tropic.Mag.plus q13 _ q119 _ (@Tropic.Mag.weak q13 _ q119 q53 q35 _ q503 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51
       (@Eq.refl (Hy ℝ) q40) rfl) q384 q385 q128) _ (@Tropic.Mag.weak q13 _ q119 q53 q40 _ (@Tropic.spot_intro q13 _ 29 q40 51 (@Eq.refl (Hy ℝ) q40) rfl) q49 _ (@Tropic.spot_intro q13 _ 37 q49 51 rfl rfl) q611
       (Tropic.Step.cmp_link _ q53 _ _ q384 q385) q128)) :); have q623 := (Tropic.Mag.plus _ _ _ _ q620 _ (Tropic.Mag.plus _ _ _ _ q621 _ q622) :); have q624 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q13 _ 37 q49 51 rfl rfl) _ _ q52 q168 q612 _ q623 (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q624) :) :); have q627 := (Iff.mp
       (Tropic.Step.inv_good q13 q22 q31 rfl true true) (Tropic.Step.sign_cover _ _ q626) :); (Tropic.Step.promo_sign _ _ _ _ q117 q627 :) :); have q629 := (Tropic.X.D.lack q13 q24 true q22 q272 (Tropic.X.NF.atom q13 q22) q628 :);
       have q646 := (fun (q115 : ¬Tropic.Promo q13 true q24 q23) => have q634 := (Tropic.X.D.lack q13 q24 true q23 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))) q633 q115 :); have q640 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q634 q635) (Tropic.X.D.good _ _ q24 _ _ _ q100 q636) q639 :);
       have q643 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q629 q630) q640 q642 :); have q644 := (Tropic.X.D.doneNeg _ _ _ _ _ q643 (Tropic.X.NF.atom q13 q24) q97 :); (@Iff.mp (0 < q24) (¬Tropic.Good q13 true true q24)
       (Tropic.Op.ltNot q13 q116 q24) (@And.left _ _ (@Q_large _)) q644 :) :); have q647 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q646) :); have q648 := (Tropic.Step.cmp_link _ q53 _ _ q647
       (Tropic.Step.cmp_z _ _ _ _ q88) :); have q649 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 _ 2 q23 51 rfl rfl) _ _ q52 q114 q648 _ (@Tropic.Mag.plus q13 _ q54 _ (@Tropic.Mag.strong q13 _ q54 q30 q15 _ q52 q24 _
       (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q88 q18) _ (@Tropic.Mag.weak q13 _ q54 q53 q24 _ (@Tropic.spot_intro q13 _ 3 q24 51 rfl rfl) q23 _ (@Tropic.spot_intro q13 _ 2 q23 51 rfl rfl) q647 (Tropic.Step.cmp_z _ _ _ _ q88) q160))
       (@Tropic.checked q13 _ _ 51 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q59 q649) :)
     exact Classical.byContradiction q651)
  have a := pay_room (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Sub.legal_leak J_3) (legal_auto V J_3)) (Plot.app
                                (Plot.app (Plot.app (Plot.app (legal_end hi J_3) (legal_auto U J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app
                                (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.app (Plot.app (Plot.app (legal_end hi J_3) (legal_auto W J_3)) (Plot.app (Plot.asLegal ‹Plot x› J_3)
    (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) pos (fun t i j _ => (endpiece hi U t i j).leak (endpiece hi W t i j))
  change countR G * (corner hi U).leak (corner hi W) = _ at a
  rw [a]; (suffices q0 : ∀ (w : NSA.Obj.El T), @LE.le (Scale.R G) _ (Bins.ht (bins G) * ravg fun (i : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => Sub.leak (endpiece hi U w i j)
             (endpiece hi W w i j)) (@HAdd.hAdd (Scale.R G) (Scale.R G) (Scale.R G) _ (@Flag.over G κ C V (U.val w) (W.val w)) (2 * (Bins.err (bins G) * dim V))) from (by
              set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 qi2 qi3 qi4
              let q6 : (Space.{1}) := internalSpace Dyn
              let q37 := Space.hom q6 (Space.witness q6)
              let q40 := Space.hom q6 q37
              have q44 := fun (q1 : Probe) => have q42 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El T) (q5 : Plot q4) => have q39 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj))
                (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Throw) (q10 : Plot q9) => have q36 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Level) (q14 : Plot q13) => have q34 := (fun
                (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El Jog) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q20 := (@legal_auto _ _ _
                (@Ray.instAllLegal G κ C (room T pos)) U q15 :); have q21 := (Plot.app (@legal_end _ qi1 _ _ _ _ qi2 qi3 qi4 pos hi q15) q20 :); have q22 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :);
                have q23 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q22 :); have q24 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q23 :); have q25 := (Plot.app q21 (Plot.app (Plot.asLegal q5 q15) q24) :);
                have q26 := (Plot.app q25 (Plot.app (Plot.asLegal q10 q15) q23) :); have q27 := (Plot.app q26 (Plot.app (Plot.asLegal q14 q15) q22) :); have q28 := (Plot.app (Plot.app (@Sub.legal_leak G κ C q15) q19) q27 :);
                have q29 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) W q15 :); have q30 := (Plot.app (@legal_end _ qi1 _ _ _ _ qi2 qi3 qi4 pos hi q15) q29 :); have q31 := (Plot.app q30 (Plot.app
                (Plot.asLegal q5 q15) q24) :); have q32 := (Plot.app q31 (Plot.app (Plot.asLegal q10 q15) q23) :); have q33 := (Plot.app q32 (Plot.app (Plot.asLegal q14 q15) q22) :); (Plot.app q28 q33 :) :); (@plot_fun q11 (fun i =>
                NSA.Obj.El Jog) (fun i x => Scale.R G) q6 (Space.witness q6) (fun i => instLawElInternalSpaceDyn Jog) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => Sub.leak (endpiece hi U (q4 (ieval q8 (ieval q12 i))) (q9
                (ieval q12 i)) (q13 i)) (endpiece hi W (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i))) q34 :) :); (@plot_fun q7 (fun i => NSA.Obj.El Level) (fun i x => NSA.Obj.El Jog → Scale.R G) q6 q37 (fun i =>
                instLawElInternalSpaceDyn Level) (fun i x => instLawForallHom) (fun i j x => Sub.leak (endpiece hi U (q4 (ieval q8 i)) (q9 i) j) (endpiece hi W (q4 (ieval q8 i)) (q9 i) j)) q36 :) :); (@plot_fun q2 (fun i =>
                NSA.Obj.El Throw) (fun i x => NSA.Obj.El Level → NSA.Obj.El Jog → Scale.R G) q6 q40 (fun i => instLawElInternalSpaceDyn Throw) (fun i x => instLawForallHom) (fun i i_1 j x => Sub.leak (endpiece hi U (q4 i) i_1 j)
                (endpiece hi W (q4 i) i_1 j)) q39 :) :); (@plot_fun q1 (fun i => NSA.Obj.El T) (fun i x => NSA.Obj.El Throw → NSA.Obj.El Level → NSA.Obj.El Jog → Scale.R G) q6 (Space.hom q6 q40) (fun i => instLawElInternalSpaceDyn T)
                                                            (fun i x => instLawForallHom) (fun i t i_1 j x => Sub.leak (endpiece hi U t i_1 j) (endpiece hi W t i_1 j)) q42 :)
              have q45 := @pay_room._proof_1 _ qi1 _ qi2 qi3 qi4 _ _ _ pos _ q44
              have q46 := Stat.mul (@stat_one G κ C (room T pos)) (Bins.err (bins G))
              have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              have q48 := Stat.add (@Ray.stat_over G κ C (room T pos) U W) (Stat.mul q46 2)
              exact Stat.le (Stat.mul (eval_stat q45) (Bins.ht (bins G))) q48 (id q0))); intro t
  simp only [ravg_const, ← mul_assoc]
  cases hi
  · exact Bins.lo_leak ..
  · exact Bins.hi_leak ..

theorem pull_corner (p) :
    (corner hi U).pull (repeatOn p) = corner hi (U.pull p) := by
  ext1; funext w
  change endpiece hi U (ifst (repeatOn p w)) (ifst (isnd (repeatOn p w))) (level _) = _
  rw [repeatOn_fst]; unfold level; rw [repeatOn_snd]; rfl

/-- Tray endpoints follow tape permutation since grading thresholds are
uniformly shifted (thickening error fine here). -/
theorem edges (p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full) :
    (z.tray.lo.pull (repeatOn p)).gap z.tray.lo ≺ₐ[peak G] z.tray.share ∧
    (z.tray.hi.pull (repeatOn p)).gap z.tray.hi ≺ₐ[peak G] z.tray.share := by
  have b hi : ((corner hi (z.X full)).pull (repeatOn p)).gap (corner hi (z.X full))
        ≺ₐ[peak G] z.tray.share := by
    rw [pull_corner,Cut.gap,z.share]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 := Cut.leak (corner hi (Ray.pull p (X z full))) (corner hi (X z full))
     let q11 := Cut.leak (corner hi (X z full)) (corner hi (Ray.pull p (X z full)))
     let q12 := q10 + q11
     have q14 := @Scale.instIsStrictOrderedRingR G
     let q15 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q14 }
     let q16 := Tropic.Step.two q15
     let q17 : (Tropic.Basis q15) := { base := 7, env := Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q11) fun h => (countR G)⁻¹) (Tropic.fork q15 2 (fun h => q12) fun h => q10) }
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q17 3 q10 7 rfl rfl) _ _ (Tropic.spot_intro q15 q17 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q15 q17 2 q12 7 rfl rfl) (@Eq.refl (Scale.R G) q12)
     have q19 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzNeg _ _ _ q18)
     have q21 := Tropic.spot_intro q15 q17 1 ((countR G)⁻¹) 7 rfl rfl
     have q24 := @corner_leak _ qi1 _ _ _ _ qi2 qi3 qi4 pos hi _ _ (Ray.Near.symm fix)
     have q25 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.res G (Scale.v polish)) (countR G)⁻¹ q11) (@Iff.refl _) q24
     have q35 := Tropic.Mag.rootMark q15 (Scale.res G (Scale.v polish))
     have q37 := Tropic.Mag.twoMark q15 (Scale.res G (Scale.v polish))
     have q39 := Tropic.checked q15 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q41 := fun (q1 : ¬Much (peak G) q12 (countR G)⁻¹) => have q23 := (fun (q22 : ¬Tropic.Cmp q15 (Scale.res G (Scale.v polish)) (countR G)⁻¹ q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) :); have q28 := (fun (q20 : Tropic.Cmp q15 q16 q12 q10) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q17 3 q10 7 rfl rfl) _ _ q21 (@Iff.mp _ _
       (@Iff.refl _) (@corner_leak G qi1 κ C V T qi2 qi3 qi4 pos hi _ _ fix)) (Tropic.Step.cmp_link _ _ _ _ q20 q26) _ (@Tropic.Mag.plus q15 q17 _ _ (@Tropic.Mag.weak q15 q17 _ _ _ _ q21 q12 _ (Tropic.spot_intro q15 q17 2 q12 7 rfl rfl)
       (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rootMark q15 _)) _ (@Tropic.Mag.weak q15 q17 _ q16 q12 _ (Tropic.spot_intro q15 q17 2 q12 7 rfl rfl) q10 _
       (Tropic.spot_intro q15 q17 3 q10 7 rfl rfl) q20 q26 (@Tropic.Mag.twoMark q15 _))) (@Tropic.checked q15 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :); have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q15 q17 3 q10 7 rfl rfl) q28 :); have q33 := (fun (q13 : ¬Tropic.Cmp q15 q16 q12 q11) => have q30 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q17 0 q11 7 rfl rfl) q13 :);
       have q31 := (Tropic.Lin.plus q15 q17 false q12 (Tropic.Pack.spot (Nat.pow 7 3)) q29 (Tropic.Pack.spot (Nat.pow 7 0)) q30 :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q15 _ 2 q12 7 rfl rfl) _
       (Tropic.Lin.plus _ _ _ _ _ q19 _ q31) 0 (@Tropic.checked q15 q17 _ 7 rfl rfl) q26 :) :); have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _
       (Tropic.spot_intro q15 q17 2 q12 7 rfl rfl) (Classical.byContradiction q23) (Tropic.Step.cmp_z _ _ _ _ q25) q35 :); have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q17 2 q12 7 rfl rfl) _ _
       (Tropic.spot_intro q15 q17 0 q11 7 rfl rfl) (Classical.byContradiction q33) q26 q37 :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q17 0 q11 7 rfl rfl) _ _ q21 q25 q34 _
       (Tropic.Mag.plus _ _ _ _ q36 _ q38) q39 :); (Tropic.Mag.finish _ _ q40 :)
     exact Classical.byContradiction q41)
  exact ⟨b false, b true⟩

omit [Deep G] in
private theorem shift (X : V.Flag) (a) (m : G.Mod a) :
    X + V.const a m = X.shift a m := by (suffices q0 : ∀ (x y : NSA.Obj.El (fixed ℝ)), Scale.Mod G x → Scale.Mod G y → x + a = x + a from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            have q1 := Stage.Eval.add (@Stage.Eval.x G κ C V X X (stageOf X X)) (@Stage.Eval.const _ κ C V X X (stageOf X X) _ m)
                                            have q2 := Stage.Eval.shift (@Stage.Eval.x G κ C V X X (stageOf X X)) _ m
                                            exact Stage.finish _ (Stage.Two.goal (Stage.Eval.eq_iff q1 q2)) q0)); intros; rfl

theorem dress_see (P : V.Sector) (f s j k) (X : V.Flag) :
    P.see (dress f s j k X) = dress f s j k (P.see X) := by
  unfold dress Sector.see
  rw [shift,shift,CutMap.map_rescore,CutMap.map_shift]

open Notch

def raw (s : Bit) : (room (Samples T) pos).Ray :=
  ⟨fun w => dress (dial G s) s (level w) (notch w) (U (ifst w)), by unfold level notch; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_dress J) (Plot.app ((room
    (Samples T) pos).legal_V J) ‹Plot x›)) (legal_auto (dial G s) J)) (legal_auto s J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ)
    (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty skips) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Level) (HFin skips)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ HFin skips)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T)
                                                                        (Throw ×ᵢ Level ×ᵢ HFin skips)) J) ‹Plot x›))))))))) (Plot.app (Plot.app (Ray.legal_val J) (legal_auto U J)) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (room T pos).Ω) Rain) J) ‹Plot x›)))⟩

/-- Factor quantization via applying to input with layer parameter,
then clamping. -/
theorem wrap (s) : z.tune U s = z.tray.see (raw U s) := by
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), @Eq (Obj.Flag (Sector.obj (piece z w))) ((tune z U s).val w) (Sector.see (piece z w) ((raw U s).val w)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi2 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi4 q7
      have q9 := @id (∀ (w : NSA.Obj.El (Tray.lab (tray z)).Ω), (tune z U s).val w = (Tray.see (tray z) (raw U s)).val w) q0
      exact Ray.pilot_eq _ _ q9)); intro
  exact (dress_see ..).symm

theorem raw_pull (s p) : (raw U s).pull (repeatOn p) = raw (U.pull p) s := by
  unfold raw level notch
  (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), dress (dial G s) s (ifst (isnd (isnd (HEquiv.eval (repeatOn p) w)))) (hval (isnd (isnd (isnd (HEquiv.eval (repeatOn p) w))))) (U.val (ifst (HEquiv.eval (repeatOn p) w))) = dress (dial G s) s
     (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))) (U.val (HEquiv.eval p (ifst w))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
      have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
      have q3 := @instHFiniteProdObj _ _ qi2 q2
      have q4 := @testable_prod _ _ instTestableLevel instTestableJog
      have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
      have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
      have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
      have q8 := @instNonemptyElProdObj _ _ qi4 q7
      let q9 := ProdObj Level Jog
      let q10 := ProdObj Throw q9
      let q11 := ProdObj Level (HFin skips)
      let q12 := ProdObj Throw q11
      have q24 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q25 := GermKit.U.standard Type
      let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty Level) Jog
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty Throw) q9
      let q32 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty T) q10
      have q40 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty Level) (HFin skips)
      let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty Throw) q11
      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty T) q12
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q25 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q25 Transfer.Prog.empty (room T pos).Ω) Rain
      have q66 := fun (q13 : Probe) => have q64 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q13.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El (room (Samples T) pos).Ω) (q17 : Plot q16) => have q18 := (Plot.app (@legal_V G κ C (room
        (Samples T) pos) q14) q17 :); have q19 := (@legal_auto _ _ _ (@Curve.instAllLegal G) (dial G s) q14 :); have q20 := (Plot.app (Plot.app (@legal_dress _ qi1 κ C q14) q18) q19 :); have q21 := (Plot.app q20 (@legal_auto _ _ _
        (NSA.instAllLegalEl Bit) s q14) :); have q23 := (fun (q22 : NSA.Obj.El q14.obj) => @ifst._proof_1 Level Jog (isnd (isnd (q16 q22))) :); have q28 := (fun (q27 : NSA.Obj.El q14.obj) => @isnd._proof_1 Throw q9 (isnd (q16 q27)) :);
        have q31 := (fun (q30 : NSA.Obj.El q14.obj) => @isnd._proof_1 T q10 (q16 q30) :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q32 q14) q17 :); have q34 := (@Transfer.Prog.plot_push _ _
        (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (q16 i)) (@legal_auto _ _ _ q24 q29 q14) (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q33) :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (isnd
        (q16 i))) (@legal_auto _ _ _ q24 q26 q14) (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q34) :); have q36 := (@Plot.app _ _ _ _ _ _ _ _ q21 (fun i => ifst (isnd (isnd (q16 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q35) :);
        have q39 := (fun (q37 : NSA.Obj.El q14.obj) => @hval._proof_1 skips (isnd (isnd (isnd (q16 q37)))) :); have q41 := (@legal_auto _ _ _ q40 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty skips) q14 :);
        have q44 := (fun (q42 : NSA.Obj.El q14.obj) => @isnd._proof_1 Level (HFin skips) (isnd (isnd (q16 q42))) :); have q47 := (fun (q46 : NSA.Obj.El q14.obj) => @isnd._proof_1 Throw q11 (isnd (q16 q46)) :); have q50 := (fun
        (q49 : NSA.Obj.El q14.obj) => @isnd._proof_1 T q12 (q16 q49) :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q51 q14) q17 :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ (fun i => isnd (q16 i)) (@legal_auto _ _ _ q24 q48 q14) (@Transfer.Prog.plot_read _ _ _ _ _ _ q50 q52) :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (isnd (q16 i)))
        (@legal_auto _ _ _ q24 q45 q14) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q53) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => isnd (isnd (isnd (q16 i)))) q41
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q54) :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q36 (fun i => hval (isnd (isnd (isnd (q16 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q39 q55) :); have q57 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) U q14 :); have q58 := (Plot.app (@Ray.legal_val G κ C (room T pos) q14) q57 :); have q60 := (fun (q59 : NSA.Obj.El q14.obj) => @ifst._proof_1 ((room T pos).Ω) Rain (q16 q59) :);
        have q62 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q61 q14) q17 :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q58 (fun i => ifst (q16 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q62) :);
        (Plot.app q56 q63 :) :); (@plot_fun q13 (fun i => NSA.Obj.El (room (Samples T) pos).Ω) (fun i x => Obj.Flag ((room (Samples T) pos).V x)) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn (room
                                    (Samples T) pos).Ω) (fun i x => Flag.instLawSpace) (fun i w => dress (dial G s) s (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))) (U.val (ifst w))) q64 :)
      have q67 := @id (Legal fun w => dress (dial G s) s (ifst (isnd (isnd w))) (notch w) (U.val (ifst w))) q66
      have q68 := id q67
      have q112 := fun (q69 : Probe) => have q110 := (fun (q70 : Probe) (q71 : NSA.Obj.El (Arr q70.obj q69.obj)) (q72 : NSA.Obj.El q70.obj → NSA.Obj.El (room (Samples T) pos).Ω) (q73 : Plot q72) => have q74 := (Plot.app (@legal_V G κ C
        (room (Samples T) pos) q70) q73 :); have q75 := (@legal_auto _ _ _ (@Curve.instAllLegal G) (dial G s) q70 :); have q76 := (Plot.app (Plot.app (@legal_dress _ qi1 κ C q70) q74) q75 :); have q77 := (Plot.app q76 (@legal_auto _ _ _
        (NSA.instAllLegalEl Bit) s q70) :); have q79 := (fun (q78 : NSA.Obj.El q70.obj) => @ifst._proof_1 Level Jog (isnd (isnd (q72 q78))) :); have q81 := (fun (q80 : NSA.Obj.El q70.obj) => @isnd._proof_1 Throw q9 (isnd (q72 q80)) :);
        have q83 := (fun (q82 : NSA.Obj.El q70.obj) => @isnd._proof_1 T q10 (q72 q82) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q32 q70) q73 :); have q85 := (@Transfer.Prog.plot_push _ _
        (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (q72 i)) (@legal_auto _ _ _ q24 q29 q70) (@Transfer.Prog.plot_read _ _ _ _ _ _ q83 q84) :); have q86 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (isnd
        (q72 i))) (@legal_auto _ _ _ q24 q26 q70) (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q85) :); have q87 := (@Plot.app _ _ _ _ _ _ _ _ q77 (fun i => ifst (isnd (isnd (q72 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q86) :);
        have q90 := (fun (q88 : NSA.Obj.El q70.obj) => @hval._proof_1 skips (isnd (isnd (isnd (q72 q88)))) :); have q91 := (@legal_auto _ _ _ q40 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty skips) q70 :);
        have q94 := (fun (q92 : NSA.Obj.El q70.obj) => @isnd._proof_1 Level (HFin skips) (isnd (isnd (q72 q92))) :); have q96 := (fun (q95 : NSA.Obj.El q70.obj) => @isnd._proof_1 Throw q11 (isnd (q72 q95)) :); have q98 := (fun
        (q97 : NSA.Obj.El q70.obj) => @isnd._proof_1 T q12 (q72 q97) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q51 q70) q73 :); have q100 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ (fun i => isnd (q72 i)) (@legal_auto _ _ _ q24 q48 q70) (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q99) :); have q101 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (isnd (q72 i)))
        (@legal_auto _ _ _ q24 q45 q70) (@Transfer.Prog.plot_read _ _ _ _ _ _ q96 q100) :); have q102 := (@Transfer.Prog.plot_push _ _ (fun ρ => Fin ρ.2) _ _ (fun i => isnd (isnd (isnd (q72 i)))) q91
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q94 q101) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q87 (fun i => hval (isnd (isnd (isnd (q72 i))))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q90 q102) :); have q104 := (@legal_auto _ _ _
        (@Ray.instAllLegal G κ C (room T pos)) (Ray.pull p U) q70 :); have q105 := (Plot.app (@Ray.legal_val G κ C (room T pos) q70) q104 :); have q107 := (fun (q106 : NSA.Obj.El q70.obj) => @ifst._proof_1 ((room T pos).Ω) Rain
        (q72 q106) :); have q108 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) (@legal_auto _ _ _ q24 q61 q70) q73 :); have q109 := (@Plot.app _ _ _ _ _ _ _ _ q105 (fun i => ifst (q72 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q107 q108) :); (Plot.app q103 q109 :) :); (@plot_fun q69 (fun i => NSA.Obj.El (room (Samples T) pos).Ω) (fun i x => Obj.Flag ((room (Samples T) pos).V x)) (internalSpace Dyn) (Flag.space C)
                                                                                           (fun i => instLawElInternalSpaceDyn (room (Samples T) pos).Ω) (fun i x => Flag.instLawSpace) (fun i w => dress (dial G s) s (ifst (isnd (isnd w)))
                                                                                           (hval (isnd (isnd (isnd w)))) ((Ray.pull p U).val (ifst w))) q110 :)
      have q113 := @id (Legal fun w => dress (dial G s) s (ifst (isnd (isnd w))) (notch w) ((Ray.pull p U).val (ifst w))) q112
      have q114 := id q113
      have q115 := @id (∀ (w : NSA.Obj.El (room (Samples T) pos).Ω), Ray.val (Ray.pull (repeatOn p) { val := fun (w : NSA.Obj.El (room (Samples T) pos).Ω) => dress (dial G s) s (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))) (U.val
                                                                                                        (ifst w)), legal := q68 : Ray (room
        (Samples T) pos) }) w = Ray.val { val := fun (w : NSA.Obj.El (room (Samples T) pos).Ω) => dress (dial G s) s (ifst (isnd (isnd w))) (hval (isnd (isnd (isnd w)))) ((Ray.pull p U).val (ifst w)), legal := q114 } w) q0
      exact Ray.pilot_eq _ _ q115)); intro
  rw [repeatOn_snd,repeatOn_fst]

omit [Deep G] in
private theorem slide (A B C D F : E.Cut) :
    (A ⊓ B ⊔ C).gap (A ⊓ D ⊔ F) ≤ B.gap D + C.gap F := by
  have e : A.gap A = 0 := by rw [Cut.gap,Cut.leak_zero le_rfl,zero_add]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Cut.gap (A ⊓ B ⊔ C) (A ⊓ D ⊔ F)
   let q3 := Cut.gap B D + Cut.gap C F
   have q4 := @Scale.instIsStrictOrderedRingR G
   let q5 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q4 }
   let q6 := Tropic.Op.sub q5 q2 q3
   let q7 := Cut.gap (A ⊓ B) (A ⊓ D)
   let q8 := q7 + Cut.gap C F
   let q9 := Tropic.Op.sub q5 q2 q8
   let q10 := Tropic.Op.sub q5 q7 (Cut.gap A A + Cut.gap B D)
   let q11 : (Tropic.Basis q5) := { base := 23, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Cut.gap B D) fun h => Cut.gap C F) (Tropic.fork q5 2 (fun h => q3) (Tropic.fork q5 3 (fun h => q6) fun h => q2)))
                                      (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q7) (Tropic.fork q5 6 (fun h => q8) fun h => q9)) (Tropic.fork q5 8 (fun h => Cut.gap A A) (Tropic.fork q5 9 (fun h => Cut.gap A A + Cut.gap B D) fun h =>
     q10))) }
   have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 3 q6 23 rfl rfl) _ _ (Tropic.spot_intro q5 q11 2 q3 23 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 q3)
   have q13 := Tropic.spot_intro q5 q11 1 (Cut.gap C F) 23 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 5 q7 23 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q5 q11 6 q8 23 rfl rfl) (@Eq.refl (Scale.R G) q8)
   have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ q14
   have q16 := Tropic.spot_intro q5 q11 0 (Cut.gap B D) 23 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ q13 _ _ (Tropic.spot_intro q5 q11 2 q3 23 rfl rfl) rfl
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q15
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 7 q9 23 rfl rfl) _ _ (Tropic.spot_intro q5 q11 6 q8 23 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 23 rfl rfl) (Tropic.Op.subRow q5 q2 q8)
   have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rzPlus q5 q11 _ (@Tropic.Lin.radd q5 q11 _ _ (@Tropic.spot_intro q5 q11 8 _ 23 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q5 q11 9 _ 23 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q11 q10 _
     (@Tropic.spot_intro q5 q11 10 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 9 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 5 q7 23 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
   have q21 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   have q22 := @Iff.mp _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 q2 q8) (@Cut.gap_sup G κ qi1 E (A ⊓ B) C (A ⊓ D) F)
   have q23 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q11 7 q9 23 rfl rfl) q22
   have q24 := Tropic.Lin.plus q5 q11 true q6 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
     (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) q21 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 7))) q23
   have q25 := Tropic.spot_intro q5 q11 8 (Cut.gap A A) 23 rfl rfl
   have q26 := Tropic.Lin.ofGood q5 q11 true q6 true (Cut.gap A A) (Tropic.Pack.spot (Nat.pow 23 8)) q25 (Tropic.Step.of_zero q5 (Cut.gap A A) true e)
   have q27 := Tropic.Op.leSub q5 q7 (Cut.gap A A + Cut.gap B D)
   have q28 := @Iff.mp _ (Tropic.Good q5 true true q10) q27 (@Cut.gap_inf G κ qi1 E A B A D)
   have q29 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q11 10 q10 23 rfl rfl) q28
   have q30 := Tropic.Lin.plus q5 q11 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q29
   have q35 := fun (q1 : ¬q2 ≤ q3) => have q33 := (fun (q31 : Tropic.Good q5 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q2 q3) q31) :);
     (Tropic.Lin.finish q5 q11 true q6 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro _ _ 3 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
        (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q30) 0 (@Tropic.checked q5 q11 _ 23 rfl rfl) q33 :)
   exact Classical.byContradiction q35)

/-- Exact permutation of input: matching follows since at worst the
clamping endpoints don't match. -/
theorem follow_pull (s p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full) :
    z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune (U.pull p) s) := by
  intro i
  let A := ((raw U s).cut i).pull (repeatOn p)
  rw [wrap,wrap,Tray.see_cut,Tray.see_cut,Tray.up_down,Tray.up_down,← raw_pull]
  change (A ⊓ (z.tray.hi.pull (repeatOn p)) ⊔ z.tray.lo.pull (repeatOn p)).gap
    (A ⊓ z.tray.hi ⊔ z.tray.lo) ≺ₐ[_] _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := tray z
   let q11 := Cut.pull (repeatOn p) (Tray.hi q10)
   let q12 := Cut.pull (repeatOn p) (Tray.lo q10)
   let q13 := Cut.gap (A ⊓ q11 ⊔ q12) (A ⊓ Tray.hi q10 ⊔ Tray.lo q10)
   let q14 := Tray.share q10
   have q16 := @Scale.instIsStrictOrderedRingR G
   let q17 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q16 }
   let q18 := Tropic.Step.two q17
   let q19 := Cut.gap q12 (Tray.lo q10)
   let q20 := Cut.gap q11 (Tray.hi q10)
   let q21 := q20 + q19
   let q22 := Tropic.Op.sub q17 q13 q21
   let q23 : (Tropic.Basis q17) := { base := 11, env := Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => q14) fun h => q13)) (Tropic.fork q17 3 (fun h => q20) (Tropic.fork q17 4 (fun h => q21) fun h =>
     q22)) }
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q23 3 q20 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 0 q19 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 4 q21 11 rfl rfl) (@Eq.refl (Scale.R G) q21)
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q17 q23 5 q22 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 4 q21 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 2 q13 11 rfl rfl) (Tropic.Op.subRow q17 q13 q21)
   have q26 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   have q32 := fun (q30 : Tropic.Good q17 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q17 true true q14) (Tropic.Op.ltNot q17 (Tropic.Step.zero q17) q14) (@Tray.share_pos G κ C (room (Samples T) pos) q10)
     (Tropic.Step.of_zero q17 q14 true q30)
   have q39 := @slide G κ C (room (Samples T) pos) A q11 q12 (Tray.hi q10) (Tray.lo q10)
   have q40 := @Iff.mp _ (Tropic.Good q17 true true q22) (Tropic.Op.leSub q17 q13 q21) q39
   have q41 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q17 q23 5 q22 11 rfl rfl) q40
   have q50 := @Iff.mp _ (¬Tropic.Cmp q17 (Scale.res G (Scale.v polish)) q14 q19) (@Iff.refl _) (@And.left _ _ (@edges G qi1 κ C V T qi2 qi3 qi4 pos z p fix))
   have q51 := Tropic.Mag.rootMark q17 (Scale.res G (Scale.v polish))
   have q53 := Tropic.Mag.twoMark q17 (Scale.res G (Scale.v polish))
   have q55 := Tropic.checked q17 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
   have q57 := fun (q1 : ¬Much (peak G) q13 q14) => have q29 := (fun (q28 : ¬Tropic.Cmp q17 (Scale.res G (Scale.v polish)) q14 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q28) :); have q33 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q29) q32 :); have q35 := (fun (q27 : Tropic.Cmp q17 q18 q13 q20) => have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q23 3 q20 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 1 q14 11 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@edges G qi1 κ C V T qi2 qi3 qi4 pos z p fix))) (Tropic.Step.cmp_link _ _ _ _ q27 q33) _ (@Tropic.Mag.plus q17 q23 _ _ (@Tropic.Mag.weak q17 q23 _ _ q14 _
     (Tropic.spot_intro q17 q23 1 q14 11 rfl rfl) q13 _ (Tropic.spot_intro q17 q23 2 q13 11 rfl rfl) (Classical.byContradiction q29) q32 (@Tropic.Mag.rootMark q17 _)) _ (@Tropic.Mag.weak q17 q23 _ q18 q13 _
     (Tropic.spot_intro q17 q23 2 q13 11 rfl rfl) q20 _ (Tropic.spot_intro q17 q23 3 q20 11 rfl rfl) q27 q33 (@Tropic.Mag.twoMark q17 _))) (@Tropic.checked q17 q23 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
     have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q23 3 q20 11 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q36 :); have q46 := (fun
     (q43 : Tropic.Good q17 true true q13) => have q44 := (Tropic.Step.sign_zero q17 q13 (@Cut.gap_nonneg G κ C _ _ _) q43 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q32 q44 :) :); have q48 := (fun
     (q15 : ¬Tropic.Cmp q17 q18 q13 q19) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q17 q23 0 q19 11 rfl rfl) q15 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q41 :); (Tropic.Lin.finish q17 q23 true q13 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro q17 _ 2 q13 11 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q42) 0 (@Tropic.checked q17 q23 _ 11 rfl rfl) q46 :) :); have q49 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q48) q33 :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q23 1 q14 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 2 q13 11 rfl rfl) (Classical.byContradiction q29) q32 q51 :);
     have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q23 2 q13 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 0 q19 11 rfl rfl) (Classical.byContradiction q48) q33 q53 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q17 q23 0 q19 11 rfl rfl) _ _ (Tropic.spot_intro q17 q23 1 q14 11 rfl rfl) q50 q49 _ (Tropic.Mag.plus _ _ _ _ q52 _ q54) q55 :); (Tropic.Mag.finish _ _ q56 :)
   exact Classical.byContradiction q57)

omit [Deep G] in
private theorem triangle (A B C : E.Cut) : A.gap C ≤ A.gap B + B.gap C := by
  unfold Cut.gap; (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q2 := Cut.leak A C + Cut.leak C A
                   let q3 := Cut.leak A B + Cut.leak B A
                   let q4 := q3 + (Cut.leak B C + Cut.leak C B)
                   have q5 := @Scale.instIsStrictOrderedRingR G
                   let q6 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q5 }
                   let q7 := Tropic.Op.sub q6 q2 q4
                   let q8 := Tropic.Op.sub q6 (Cut.leak A C) (Cut.leak A B + Cut.leak B C)
                   let q9 := Tropic.Op.sub q6 (Cut.leak C A) (Cut.leak C B + Cut.leak B A)
                   let q10 : (Tropic.Basis q6) := { base := 31, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Cut.leak A C) (Tropic.fork q6 1 (fun h => Cut.leak C A) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3
                                                      (fun h => Cut.leak A B) fun h => Cut.leak B A) (Tropic.fork q6 5 (fun h => q3) fun h => Cut.leak B C))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Cut.leak C B)
                     fun h => Cut.leak B C + Cut.leak C B) (Tropic.fork q6 9 (fun h => q4) fun h => q7)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Cut.leak A B + Cut.leak B C) fun h => q8) (Tropic.fork q6 13 (fun h =>
                     Cut.leak C B + Cut.leak B A) fun h => q9))) }
                   have q11 := Tropic.spot_intro q6 q10 0 (Cut.leak A C) 31 rfl rfl
                   have q12 := Tropic.spot_intro q6 q10 1 (Cut.leak C A) 31 rfl rfl
                   have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ (Tropic.spot_intro q6 q10 2 q2 31 rfl rfl) (@Eq.refl (Scale.R G) q2)
                   have q14 := Tropic.spot_intro q6 q10 3 (Cut.leak A B) 31 rfl rfl
                   have q15 := Tropic.spot_intro q6 q10 4 (Cut.leak B A) 31 rfl rfl
                   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q6 q10 5 q3 31 rfl rfl) (@Eq.refl (Scale.R G) q3)
                   have q17 := Tropic.Lin.rzNeg q6 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q16
                   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 6 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 7 _ 31 rfl rfl) _ _
                     (@Tropic.spot_intro q6 q10 8 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q3 _ (Tropic.spot_intro q6 q10 5 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 8 _ 31 rfl rfl) q4 _
                     (@Tropic.spot_intro q6 q10 9 q4 31 rfl rfl) rfl))
                   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q17) _ q18
                   have q20 := Tropic.spot_intro q6 q10 6 (Cut.leak B C) 31 rfl rfl
                   have q21 := Tropic.spot_intro q6 q10 11 (Cut.leak A B + Cut.leak B C) 31 rfl rfl
                   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q10 _ (@Tropic.Lin.radd q6 q10 q7 _ (@Tropic.spot_intro q6 q10 10 q7 31 rfl rfl) q4 _ (@Tropic.spot_intro q6 q10 9 q4 31 rfl rfl) q2 _
                     (Tropic.spot_intro q6 q10 2 q2 31 rfl rfl) (@Tropic.Op.subRow q6 q2 q4))) _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q20 _ _ q21 rfl)
                   have q23 := Tropic.Op.subRow q6 (Cut.leak A C) (Cut.leak A B + Cut.leak B C)
                   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 12 q8 31 rfl rfl) _ _ q21 _ _ q11 q23
                   have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzPlus q6 q10 _ (@Tropic.Lin.radd q6 q10 _ _ (@Tropic.spot_intro q6 q10 7 _ 31 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q6 q10 13 _ 31 rfl rfl) rfl) _
                     (@Tropic.Lin.radd q6 q10 q9 _ (@Tropic.spot_intro q6 q10 14 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q6 q10 13 _ 31 rfl rfl) _ _ q12 (@Tropic.Op.subRow q6 _ _)))
                   have q26 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q25)
                   have q27 := Tropic.Op.leSub q6 (Cut.leak A C) (Cut.leak A B + Cut.leak B C)
                   have q28 := @Iff.mp _ (Tropic.Good q6 true true q8) q27 (@Cut.triangle G κ qi1 E A B C)
                   have q29 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q10 12 q8 31 rfl rfl) q28
                   have q30 := Tropic.Op.leSub q6 (Cut.leak C A) (Cut.leak C B + Cut.leak B A)
                   have q31 := @Iff.mp _ (Tropic.Good q6 true true q9) q30 (@Cut.triangle G κ qi1 E C B A)
                   have q32 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q6 q10 14 q9 31 rfl rfl) q31
                   have q33 := Tropic.Lin.plus q6 q10 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q32
                   have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q26) _ q33
                   have q39 := fun (q1 : ¬q2 ≤ q4) => have q37 := (fun (q35 : Tropic.Good q6 true true q7) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q4) q35) :);
                     (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 31 10)) (@Tropic.spot_intro _ _ 10 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6))
                        (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 8)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 9)))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14))
                        (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 31 14))))) q34 0 (@Tropic.checked q6 q10 _ 31 rfl rfl) q37 :)
                   exact Classical.byContradiction q39)

/-- Approximate case: two close inputs give close tunes within same tray
by soft quantization and grading contraction. -/
theorem follows (s p) (fix : (z.X full).pull p ≈ᵣ[rich G] z.X full)
    (e : U.pull p ≈ᵣ[rich G] W) :
    z.tray.Follows (peak G) (repeatOn p) (z.tune U s) (z.tune W s) := by
  intro i
  let a := (z.tray.up ((z.tune U s).cut i)).pull (repeatOn p)
  let b := (z.tune (U.pull p) s).cut i
  let c := (z.tune W s).cut i
  change a.gap (z.tray.up c) ≺ₐ[_] _
  have h : a.gap (z.tray.up b) ≺ₐ[peak G] z.tray.share := z.follow_pull U s p fix i
  have g : b.gap c ≺ₐ[peak G] 1 :=
    Cut.gap_wall.mpr ((z.tune_near s (e.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 _ _ _
                                                  let q2 := Q 509100000
                                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                  let q6 := Tropic.Step.one q5
                                                  let q8 := Q 509000000
                                                  have q10 := fun (q7 : Tropic.Good q5 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q5 true true q8) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q8) (@And.left _ _ (@Q_large _))
                                                    (Tropic.Step.of_zero q5 q8 true q7)
                                                  have q11 := Tropic.Step.cmp_link q5 (Scale.v polish) q8 q6 (@And.right _ _ (@QS_cmp _)) q10
                                                  have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                                  have q13 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999900) (Q 510000000) q6) (@Iff.refl _) (Q_gap q12)
                                                  have q14 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G)) q2) (Q 509400000))
                                                  have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                                                  let q16 := Scale.R.val (Scale.res G q2)
                                                  let q17 := q2 - q16
                                                  let q18 := Scale.v locTier
                                                  let q19 := Tropic.Step.cost q5 q18
                                                  let q20 := Scale.R.val (Scale.res G q18)
                                                  let q21 := q18 - q20
                                                  let q22 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q6) fun h => q16)) (Tropic.fork q5 4
                                                                                     (Tropic.fork q5 3 (fun h => Q 510000000) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509400000))) (Tropic.fork q5 10
                                                    (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => Tropic.Step.cost q5 (Q 509400000)) fun h => Q 509999900) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Q 509999900)) fun h => q19))
                                                    (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Step.cost q5 q20) fun h => q20) (Tropic.fork q5 13 (fun h => q18) fun h => q21))) }
                                                  have q23 := Tropic.spot_intro q5 q22 3 (Q 510000000) 9 rfl rfl
                                                  have q24 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q15)
                                                  have q25 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) 9 rfl rfl
                                                  have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q23 q13 q11 _ q24 q25
                                                  have q27 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509100000 rfl
                                                  have q28 := @Iff.mp _ (¬Tropic.Cmp q5 q8 q2 q6) (@Iff.refl _) (Q_gap q27)
                                                  let q29 := Tropic.Step.two q5
                                                  have q30 := Tropic.spot_intro q5 q22 5 (Tropic.Step.cost q5 q2) 9 rfl rfl
                                                  have q31 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G)) q2) (Q 509400000))
                                                  have q32 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q5 q2) (Tropic.Step.cmp_z _ _ _ _ q28) q31
                                                  have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ q2 _ (@Tropic.spot_intro q5 q22 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 (Tropic.Mag.leftMark _ _ _ _ q14))) _ q32
                                                  have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl))) _ q33
                                                  have q36 := Tropic.spot_intro q5 q22 6 (Q 509400000) 9 rfl rfl
                                                  have q37 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509400000 rfl
                                                  have q38 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509400000) q6) (@Iff.refl _) (Q_gap q37)
                                                  have q39 := Tropic.Mag.weak _ _ _ q29 _ _ q36 _ _ (@Tropic.spot_intro q5 q22 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q38) q31
                                                  have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ _ _ (@Tropic.spot_intro q5 q22 7 _ 9 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q14)) _ q39
                                                  have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl))) _ q40
                                                  have q42 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 6))))))) 9 rfl rfl
                                                  have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q36 q38 q11 _ q41 q42
                                                  have q45 := Tropic.spot_intro q5 q22 8 (Q 509999900) 9 rfl rfl
                                                  have q46 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509999900 rfl
                                                  have q47 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509400000) (Q 509999900) q6) (@Iff.refl _) (Q_gap q46)
                                                  have q48 := Tropic.Mag.weak _ _ _ q29 _ _ q45 _ _ (@Tropic.spot_intro q5 q22 9 _ 9 rfl rfl) (Tropic.Step.cost_lb q5 (Q 509999900)) (Tropic.Step.cmp_z _ _ _ _ q47) q31
                                                  have q49 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q22 _ _ _ (@Tropic.spot_intro q5 q22 9 _ 9 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ q15)) _ q48
                                                  have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ (@Tropic.Mag.ofOne q5 q22 _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl))) _ q49
                                                  have q51 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 9)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 8))))))) 9 rfl rfl
                                                  have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q45 q47 q11 _ q50 q51
                                                  have q54 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) q3 q11 _ q34 (@Tropic.checked q5 q22 _ 9 rfl rfl) :); have q44 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q35) q43 :);
                                                    (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q44 q52) :)
                                                  have q55 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q54)
                                                  have q56 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q17) (@Iff.refl _) q55
                                                  have q58 := Tropic.Lin.ofZero _ _ false q16 _ (@Tropic.Lin.rzNeg q5 q22 _ (@Tropic.Lin.radd q5 q22 q17 _ (@Tropic.spot_intro q5 q22 0 q17 9 rfl rfl) q16 _
                                                    (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q16)))
                                                  have q60 := Tropic.spot_intro q5 q22 11 (Tropic.Step.cost q5 q20) 9 rfl rfl
                                                  have q61 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509400000) q20) q2)
                                                  have q62 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q61)
                                                  have q67 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G))
                                                  have q68 := Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q67)
                                                  have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q23 q13 q11 _ q68 q25
                                                  have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl)
                                                  have q72 := Tropic.Mag.ofUnit _ _ (Q 509400000) _ (Tropic.Mag.negUnit _ _ _ q71)
                                                  have q75 := fun (q73 : Tropic.Good q5 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
                                                  have q80 := fun (q70 : Tropic.Cmp q5 q29 q19 q6) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) q70 q75
                                                    (Tropic.Mag.twoMark q5 (Q 509400000)) :); have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q76)
                                                    (@Tropic.checked q5 q22 _ 9 rfl rfl) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) (@And.right _ _ (@QS_cmp _))
                                                    (Tropic.Step.cmp_z _ _ _ _ q47) q77 :); have q79 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q45 q47 q11 _ q78
                                                    (@Tropic.checked q5 q22 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q79 :)
                                                  have q81 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q80) q75
                                                  have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) (@And.left _ _ (@QS_cmp _)) q81
                                                    (@Tropic.Mag.leftMark q5 _ _ _ q67)
                                                  have q85 := fun (q66 : ¬Tropic.Cmp q5 (Scale.v G) q18 q6) => have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) q66 q11 _ q82 (@Tropic.checked q5 q22 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q83) :)
                                                  have q86 := Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q85)
                                                  have q87 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q21) (@Iff.refl _) q86
                                                  have q88 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q71)
                                                  have q89 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl)
                                                  have q92 := fun (q65 : Tropic.Cmp q5 q29 q18 q21) => have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) _ (@Tropic.Mag.plus q5 q22 _ _
                                                    (@Tropic.Mag.weak q5 q22 _ q29 q19 _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) (Tropic.Step.cost_ub _ _ q80) q75
                                                    (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q22 _ q29 q18 _ (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) q21 _ (Tropic.spot_intro q5 q22 14 q21 9 rfl rfl) q65 q81
                                                    (@Tropic.Mag.twoMark q5 _))) :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 14 q21 9 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) q87
                                                    (Tropic.Step.cmp_link _ _ _ _ q65 q81) _ q90 (@Tropic.checked q5 q22 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
                                                  have q93 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 14 q21 9 rfl rfl) q92
                                                  have q97 := fun (q63 : ¬Tropic.Cmp q5 q29 q18 q20) => have q64 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 12 q20 9 rfl rfl) q63 :);
                                                    have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 12))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 14))) q93 :);
                                                    have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q22 _ q18 _ (@Tropic.Lin.radd q5 q22 q21 _ (@Tropic.spot_intro q5 q22 14 q21 9 rfl rfl) q20 _
                                                    (Tropic.spot_intro q5 q22 12 q20 9 rfl rfl) q18 _ (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) (@Tropic.Op.subRow q5 q18 q20))) _ q94 :);
                                                    (Tropic.Lin.finish q5 q22 false q18 true (Tropic.Pack.spot (Nat.pow 9 13)) (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 9 14)) (Tropic.Pack.spot (Nat.pow 9 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 9 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 14))))) q95 0 (@Tropic.checked q5 q22 _ 9 rfl rfl) q81 :)
                                                  have q98 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97) q81
                                                  have q99 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509400000) q20) q2)
                                                  have q100 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q5 q22 12 q20 9 rfl rfl) _ _ q60 (Tropic.Step.cost_lb q5 q20) q98 q99
                                                  have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q60 q62) _ q100
                                                  have q102 := Tropic.Mag.plus _ _ _ _ q101 _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q29 q19 _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl) q18 _
                                                    (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) (Tropic.Step.cost_ub _ _ q80) q75 q99) _ (@Tropic.Mag.weak q5 q22 _ q29 q18 _ (Tropic.spot_intro q5 q22 13 q18 9 rfl rfl) q20 _
                                                    (Tropic.spot_intro q5 q22 12 q20 9 rfl rfl) (Classical.byContradiction q97) q81 q99))
                                                  have q103 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q22 10 q19 9 rfl rfl) _ q102 (@Tropic.checked q5 q22 _ 9 rfl rfl)
                                                  have q104 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q47) q103
                                                  have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q45 q47 q11 _ q104 (@Tropic.checked q5 q22 _ 9 rfl rfl)
                                                  have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ q71) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.marked q5 q22 _ _ _ (@Tropic.spot_intro q5 q22 7 _ 9 rfl rfl)
                                                    (@Tropic.Mag.leftMark q5 _ _ q20 (Tropic.Mag.leftMark _ _ _ _ q61))) _ (@Tropic.Mag.weak q5 q22 _ q29 _ _ q36 _ _ (@Tropic.spot_intro q5 q22 7 _ 9 rfl rfl) (Tropic.Step.cost_lb q5
                                                    (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q38) q99))
                                                  have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _ q36 q38 q11 _ q110 q42
                                                  have q122 := Tropic.checked q5 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9 2)))))) 9 rfl rfl
                                                  have q124 := fun (q1 : ¬Grow (rich G) (pearl G) 1) => have q107 := (fun (q106 : Tropic.Cmp q5 q20 q16 q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q106) :); have q113 := (fun
                                                    (q59 : Tropic.Cmp q5 q29 q16 q2) => have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.ofUnit q5 q22 _ _ q71) _ (@Tropic.Mag.marked q5 q22 _ q2 _ q30
                                                    (@Tropic.Mag.rightMark q5 _ _ q2 q61))) _ (@Tropic.Mag.plus q5 q22 _ _ (@Tropic.Mag.weak q5 q22 _ q29 q2 _ (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q5 q2)
                                                    (Tropic.Step.cmp_z _ _ _ _ q28) q99) _ (@Tropic.Mag.weak q5 q22 _ q29 q16 _ (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) q2 _ (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) q59
                                                    (@Tropic.Step.cmp_z q5 q20 q16 q6 q107) q99)) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) q107 q11 _ q108 (@Tropic.checked q5 q22 _ 9 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q109) q111 :);
                                                    (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q22 4 q2 9 rfl rfl) q113 :); have q118 := (fun
                                                    (q57 : ¬Tropic.Cmp q5 q29 q16 q17) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q22 0 q17 9 rfl rfl) q57 :); have q116 := (Tropic.Lin.plus _ _ _ _
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) q114 (Tropic.Pack.spot (Nat.pow 9 0)) q115 :); (Tropic.Lin.finish q5 q22 false q16 true (Tropic.Pack.spot (Nat.pow 9 2))
                                                    (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.spot (Nat.pow 9 0))))
                                                    (Tropic.Lin.plus _ _ _ _ _ q58 _ q116) 0 (@Tropic.checked q5 q22 _ 9 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q107) :) :); have q119 := (Tropic.Step.cmp_link _ _ _ _
                                                    (Classical.byContradiction q118) (Tropic.Step.cmp_z _ _ _ _ q107) :); have q120 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) _ _
                                                    (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) q107 q11 :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q22 2 q16 9 rfl rfl) _ _ (Tropic.spot_intro q5 q22 0 q17 9 rfl rfl)
                                                    (Classical.byContradiction q118) (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q5 q22 0 q17 9 rfl rfl) _ _ (Tropic.spot_intro q5 q22 1 q6 9 rfl rfl) q56 q119 _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) q122 :); (Tropic.Mag.finish _ _ q123 :)
                                                  exact Classical.byContradiction q124)))).high
      (z.tune_whole ..).integral (z.tune_whole ..).integral i)
  have u : (z.tray.up b).gap (z.tray.up c) = z.tray.share * b.gap c := by
    rw [Cut.gap,Tray.leak_up,Tray.leak_up,← mul_add]; rfl
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := Tray.up (tray z) c
   let q11 := Cut.gap a q10
   let q12 := Tray.share (tray z)
   have q14 := @Scale.instIsStrictOrderedRingR G
   let q15 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q14 }
   let q17 := Tropic.Step.two q15
   let q18 := q12 * Cut.gap b c
   let q19 := Tropic.Step.one q15
   let q20 := Cut.gap (Tray.up (tray z) b) q10
   let q21 := Cut.gap a (Tray.up (tray z) b)
   let q22 := Tropic.Op.sub q15 q11 (q21 + q20)
   let q23 : (Tropic.Basis q15) := { base := 15, env := Tropic.fork q15 4 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => Cut.gap b c) fun h => q19) (Tropic.fork q15 2 (fun h => q12) (Tropic.fork q15 3 (fun h => q11) fun h => q18)))
                                       (Tropic.fork q15 6 (Tropic.fork q15 5 (fun h => Tropic.Op.sub q15 q20 q18) fun h => q20) (Tropic.fork q15 7 (fun h => q21) (Tropic.fork q15 8 (fun h => q21 + q20) fun h => q22))) }
   have q24 := Tropic.spot_intro q15 q23 5 (Tropic.Op.sub q15 q20 q18) 15 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro q15 q23 4 q18 15 rfl rfl) _ _ (Tropic.spot_intro q15 q23 6 q20 15 rfl rfl) (Tropic.Op.subRow q15 q20 q18)
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q23 q21 _ (@Tropic.spot_intro q15 q23 7 q21 15 rfl rfl) q20 _ (Tropic.spot_intro q15 q23 6 q20 15 rfl rfl) _ _ (@Tropic.spot_intro q15 q23 8 _ 15 rfl rfl) rfl) _
     (@Tropic.Lin.radd q15 q23 q22 _ (@Tropic.spot_intro q15 q23 9 q22 15 rfl rfl) _ _ (@Tropic.spot_intro q15 q23 8 _ 15 rfl rfl) q11 _ (@Tropic.spot_intro q15 q23 3 q11 15 rfl rfl) (@Tropic.Op.subRow q15 q11 _))
   have q27 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
   let q30 := Scale.res G (Scale.v polish)
   have q33 := @Tray.share_pos G κ C (room (Samples T) pos) (tray z)
   have q35 := fun (q32 : Tropic.Good q15 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q15 true true q12) (Tropic.Op.ltNot q15 (Tropic.Step.zero q15) q12) q33 (Tropic.Step.of_zero q15 q12 true q32)
   have q37 := @Iff.mp _ (¬Tropic.Cmp q15 q30 q12 q21) (@Iff.refl _) h
   have q40 := Tropic.checked q15 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) 15 rfl rfl
   have q46 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q20 q18) u)
   have q47 := @triangle G κ C (room (Samples T) pos) a (Tray.up (tray z) b) q10
   have q48 := @Iff.mp _ (Tropic.Good q15 true true q22) (@Tropic.Op.leSub q15 q11 _) q47
   have q49 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q15 q23 9 q22 15 rfl rfl) q48
   have q50 := Tropic.Lin.ofGood q15 q23 true q11 true (Tropic.Op.sub q15 q20 q18) (Tropic.Pack.spot (Nat.pow 15 5)) q24 q46
   have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) q49
   have q54 := @Cut.gap_nonneg G κ C (room (Samples T) pos) a q10
   have q62 := Tropic.Mag.ofOne q15 q23 (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q15 q23 1 q19 15 rfl rfl)
   have q63 := Tropic.Mag.negUnit q15 q23 (Tropic.Pack.spot (Nat.pow 15 1)) q62
   have q64 := Tropic.Mag.ofUnit q15 q23 q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q63
   have q66 := Tropic.spot_intro q15 q23 0 (Cut.gap b c) 15 rfl rfl
   have q71 := @Iff.mp _ (¬Tropic.Cmp q15 q30 q19 (Cut.gap b c)) (@Iff.refl _) g
   have q72 := Tropic.checked q15 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot
     (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
   have q74 := fun (q1 : ¬Much (peak G) q11 q12) => have q31 := (fun (q29 : ¬Tropic.Cmp q15 q30 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q35 :);
     have q38 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q23 2 q12 15 rfl rfl) _ _ (Tropic.spot_intro q15 q23 3 q11 15 rfl rfl) (Classical.byContradiction q31) q35 (Tropic.Mag.rootMark q15 q30) :); have q42 := (fun
     (q28 : Tropic.Cmp q15 q17 q11 q21) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q23 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q15 q23 7 q21 15 rfl rfl) q28 q36 (Tropic.Mag.twoMark q15 q30) :);
     have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q23 7 q21 15 rfl rfl) _ _ (Tropic.spot_intro q15 q23 2 q12 15 rfl rfl) q37 (Tropic.Step.cmp_link _ _ _ _ q28 q36) _ (Tropic.Mag.plus _ _ _ _ q38 _ q39) q40 :);
     (Tropic.Mag.finish _ _ q41 :) :); have q43 := (Tropic.Lin.ofSmall q15 q23 true q11 true q21 (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q15 q23 7 q21 15 rfl rfl) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ q27
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q43 :); have q56 := (fun (q53 : Tropic.Good q15 true true q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q35 (Tropic.Step.sign_zero q15 q11 q54 q53) :);
     have q58 := (fun (q16 : ¬Tropic.Cmp q15 q17 q11 q18) => have q45 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q23 4 q18 15 rfl rfl) q16 :); have q52 := (Tropic.Lin.plus q15 q23 true q11 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 4))) q45 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) q51 :); (Tropic.Lin.finish q15 q23 true q11 true (Tropic.Pack.spot
     (Nat.pow 15 3)) (@Tropic.spot_intro q15 _ 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q52) 0
     (@Tropic.checked q15 q23 _ 15 rfl rfl) q56 :) :); have q61 := (fun (q13 : Tropic.Good q15 false false (Cut.gap b c)) => have q59 := (Tropic.Step.prod_right q15 q12 (Cut.gap b c) q18 rfl q13 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q58) q36 q59 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q23 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q15 q23 4 q18 15 rfl rfl) (Classical.byContradiction q58) q36
     (Tropic.Mag.twoMark q15 q30) :); have q67 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q36 :); have q68 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q23 2 q12 15 rfl rfl) _ _ q66 _ _
     (Tropic.spot_intro q15 q23 4 q18 15 rfl rfl) rfl q67 :); have q69 := (Tropic.Mag.ofUnit _ _ q30 _ q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q64 _ q38) _ (Tropic.Mag.plus _ _ _ _ q69 _ q65) :);
     have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ q66 _ _ (Tropic.spot_intro q15 q23 1 q19 15 rfl rfl) q71 q61 _ q70 q72 :); (Tropic.Mag.finish _ _ q73 :)
   exact Classical.byContradiction q74)
