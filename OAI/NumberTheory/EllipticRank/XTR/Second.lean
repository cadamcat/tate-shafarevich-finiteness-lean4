-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.FirstSpec
public import OAI.NumberTheory.EllipticRank.XTR.Output
import OAI.NumberTheory.EllipticRank.XTR.Launch.Anchor
import OAI.NumberTheory.EllipticRank.XTR.Launch.Project

namespace OAI.NumberTheory.RankCircuits.XTR
open Player NSA HX Growth Dither

set_option synthInstance.maxSize 4096

public theorem Fields.output {G H : Scale} {κ : HX.Sig G} {μ : HX.Sig H}
    {C : HX G κ} {B : HX H μ} {O : C.Obj} {P : Recipient B}
    (f : Fields O P) : Output P := by
  have : Deep G := ⟨f.coarse⟩
  have : Deep H := ⟨le_trans f.coarse f.fine⟩

  intro I finite small m fee
  obtain ⟨k,seating⟩ := seat small
  obtain ⟨menu,script⟩ := compile small m fee
  have size : locTier.Mod (HFinset.card menu) := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (HFinset.card menu)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := ScaleSeq.Q 509999900
     have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@ScaleSeq.Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
     let q9 := Scale.v (ScaleSeq.QS 509999900)
     let q10 := Tropic.Step.one q5
     have q11 := Tropic.Step.cmp_link q5 q9 q6 q10 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q8
     let q12 : (Hy ℝ) := hnatCast (Lookup.hlength tracks (hcard I))
     have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q12) }) 0 q10 7 rfl rfl
     have q14 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q12) }) 1 q6 7 rfl rfl
     let q15 := Tropic.Step.two q5
     have q16 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q10) (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))
     have q17 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q8 (@Tropic.Mag.rightMark q5 _ q15 q9 (@Tropic.Mag.rootMark q5 _))
     have q18 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q10) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q12) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
     have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q14 q16 q11 _ q17 q18
     have q26 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := Tropic.Op.aliasEq q5 (hnatCast 1) q10 Cash.NSARules.nat_one
     have q28 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
     have q29 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     let q30 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
     have q31 := Tropic.X.NF.scale q5 q10 (hnatCast 1) q30 q30 0 1 0 0 rfl q27 (Tropic.X.NF.one q5) q29
     let q32 := q12 + hnatCast 1
     let q33 := @Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
     let q34 := @Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q30 q33
     have q35 := @Cash.Proof.ajs (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q33 q30
     have q36 := Tropic.X.NF.add q5 q12 (hnatCast 1) q32 q33 q30 q34 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q32) (Tropic.X.NF.atom q5 q12) q31 q35
     have q37 := @Cash.Proof.aj (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q30 q33
     have q38 := @Cash.Proof.epsL (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
     have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
     have q40 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q29 q39 q37
     have q41 := Tropic.X.NF.scale q5 q32 (hnatCast (Lookup.hlength tracks (hcard I) + 1)) q34 q34 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q36 q40
     have q42 := Tropic.Op.subRow q5 q2 (hnatCast (Lookup.hlength tracks (hcard I) + 1))
     have q43 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q44 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
     have q45 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q44
     have q46 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q47 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
     have q48 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q45 q46 q47
     have q49 := Tropic.X.NF.sub _ _ _ _ _ _ _ q42 (Tropic.X.NF.atom q5 q2) q41 q48
     have q50 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card menu) (Lookup.hlength tracks (hcard I) + 1)
     have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (Lookup.hlength tracks (hcard I) + 1)))) q50 (Scripts.size script)
     have q52 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
     have q53 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q43 q53 q52
     have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q54 q46 q52
     have q56 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q49 q51) q55
     have q58 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
       (⟨0, 1, 0⟩) rfl
     have q59 := @Cash.Proof.azr (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q30 (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
       (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
     have q60 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q46 q59
     have q62 := @Cash.Proof.azl (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
       (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
     have q63 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q43 q62
     have q65 := @Cash.Proof.cLeaf (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (NSA.Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
       (⟨1, 0, 0⟩) rfl
     have q74 := fun (q1 : ¬Scale.Mod locTier q2) => have q24 := (fun (q21 : Tropic.Cmp q5 q15 q2 q10) => have q22 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) q1 q11 _
       (@Tropic.Mag.weak q5 _ _ q15 q2 _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) q10 _ q13 q21 (@Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Tropic.Mag.leftMark q5 _ q15 q9 (@Tropic.Mag.rootMark q5 _))) (@Tropic.checked q5 _ _ 7 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q22) :) :); have q25 := (Tropic.X.D.small _ true _ true q10 _ (Tropic.X.NF.one q5) q24 :); have q68 := (fun (q20 : ¬Tropic.Cmp q5 q15 q2 q12) =>
       have q57 := (Tropic.X.D.small q5 true q2 true q12 q33 (Tropic.X.NF.atom q5 q12) q20 :); have q61 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q57 q58) q56 q60 :); have q64 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q25 q26) q61 q63 :); have q66 := (Tropic.X.D.doneNeg _ _ _ _ _ q64 (Tropic.X.NF.atom q5 q2) q65 :); have q67 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (HFinset.card menu)) q66 :);
       (Tropic.Step.cmp_z q5 q9 q2 q10 q1 q67 :) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q5 _ 3 q12 7 rfl rfl) _ _ q13 (Player.cost small) q69 (@Tropic.Mag.rightMark q5 _ q15 q9 (@Tropic.Mag.rootMark q5 _)) :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.weak q5 _ _ q15 q2 _
       (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) q12 _ (@Tropic.spot_intro q5 _ 3 q12 7 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_z q5 q9 q2 q10 q1) (@Tropic.Mag.leftMark q5 _ q15 q9 (@Tropic.Mag.rootMark q5 _))) :);
       have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) q1 q11 _ q71 (@Tropic.checked q5 _ _ 7 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q72) :)
     exact Classical.byContradiction q74)

  obtain ⟨V,R,fr,X,stack,row,located⟩ := f.produces Dot (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (Hy ℝ) := hnatCast (hcard Dot)
                                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                             let q6 := ScaleSeq.Q 503000000
                                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _
                                                               (@ScaleSeq.Q_large _)) (Tropic.Step.of_zero q5 q6 true q3)
                                                             let q9 := Tropic.Step.one q5
                                                             have q10 := Tropic.Step.cmp_link q5 (Scale.v accuracy) q6 q9 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q8
                                                             let q12 := Tropic.Step.two q5
                                                             let q13 : (Hy ℝ) := hnatCast (hcard Block)
                                                             let q14 : (Hy ℝ) := hnatCast (hcard Pairing)
                                                             let q15 : (Hy ℝ) := hnatCast (hcard Bit)
                                                             let q16 : (Hy ℝ) := hnatCast (hcard Bank)
                                                             have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q18 : (Tropic.Basis q5) := { base := 25, env := Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q2) (Tropic.fork q5 2 (fun h =>
                                                                                                q13) (Tropic.fork q5 3 (fun h => q14) fun h => q13 * q14))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q15) (Tropic.fork q5 6 (fun h => q16)
                                                                                                fun h => q15 * q16)) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (ScaleSeq.Q 506000000)) (Tropic.fork q5 9 (fun h => ScaleSeq.Q 506000000)
                                                                                                fun h => Tropic.Step.cost q5 (ScaleSeq.Q 509700000))))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => ScaleSeq.Q 509700000)
                                                               (Tropic.fork q5 12 (fun h => ScaleSeq.Q 509999900) fun h => Tropic.Op.sub q5 q2 (q13 * q14))) (Tropic.fork q5 14 (fun h => Tropic.Op.sub q5 q14 (q15 * q16)) (Tropic.fork q5 15
                                                               (fun h => Tropic.Op.sub q5 q13 (hnatCast repeats)) fun h => hnatCast repeats))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => Tropic.Op.sub q5 (hnatCast repeats)
                                                               (ScaleSeq.Q 509700000)) (Tropic.fork q5 18 (fun h => 2) fun h => Tropic.Op.sub q5 q15 2)) (Tropic.fork q5 20 (fun h => Tropic.Op.sub q5 q16 (hnatCast N)) (Tropic.fork q5 21
                                                               (fun h => hnatCast N) fun h => Tropic.Op.sub q5 (hnatCast N) (ScaleSeq.Q 506000000))))) }
                                                             have q19 := Tropic.spot_intro q5 q18 13 (Tropic.Op.sub q5 q2 (q13 * q14)) 25 rfl rfl
                                                             have q20 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@card_prod_cast _ _))
                                                             have q31 := Tropic.spot_intro q5 q18 4 (q13 * q14) 25 rfl rfl
                                                             let q33 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v locTier) (ScaleSeq.Q 506000000)) (ScaleSeq.Q 509700000)
                                                             have q35 := Tropic.spot_intro q5 q18 14 (Tropic.Op.sub q5 q14 (q15 * q16)) 25 rfl rfl
                                                             have q36 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q14 _) (@card_prod_cast _ _))
                                                             have q51 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q33 _ _ (@Tropic.Mag.rootMark q5 q33))
                                                             have q52 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) q51
                                                             have q53 := Tropic.spot_intro q5 q18 9 (ScaleSeq.Q 506000000) 25 rfl rfl
                                                             have q54 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 506000000 rfl
                                                             have q55 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (ScaleSeq.Q 506000000) q9) (@Iff.refl _) (ScaleSeq.Q_gap q54)
                                                             have q56 := Tropic.Mag.weak _ _ _ q12 _ _ q53 _ _ (@Tropic.spot_intro q5 q18 8 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 (ScaleSeq.Q 506000000)) (Tropic.Step.cmp_z _ _ _ _ q55)
                                                               (Tropic.Mag.twoMark q5 q33)
                                                             have q57 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 10 _ 25 rfl rfl) (@Tropic.Mag.rightMark q5 q33 _ _ (@Tropic.Mag.rootMark q5 q33))
                                                             have q58 := Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q56 _ q57)
                                                             have q59 := Tropic.spot_intro q5 q18 11 (ScaleSeq.Q 509700000) 25 rfl rfl
                                                             have q60 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509700000 rfl
                                                             have q61 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 506000000) (ScaleSeq.Q 509700000) q9) (@Iff.refl _) (ScaleSeq.Q_gap q60)
                                                             have q62 := Tropic.Mag.weak _ _ _ q12 _ _ q59 _ _ (@Tropic.spot_intro q5 q18 10 _ 25 rfl rfl) (Tropic.Step.cost_lb q5 (ScaleSeq.Q 509700000)) (Tropic.Step.cmp_z _ _ _ _ q61)
                                                               (Tropic.Mag.twoMark q5 q33)
                                                             have q64 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 15 _ 25 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 q18 16 _ 25 rfl rfl) q13 _ (Tropic.spot_intro q5 q18 2 q13 25 rfl rfl) (@Tropic.Op.subRow q5 q13 _)) _ (@Tropic.Lin.radd q5 q18 _ _
                                                               (@Tropic.spot_intro q5 q18 17 _ 25 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro q5 q18 16 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                             have q65 := Tropic.spot_intro q5 q18 15 (Tropic.Op.sub q5 q13 (hnatCast repeats)) 25 rfl rfl
                                                             have q66 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) (@card_fin_cast _))
                                                             have q67 := Tropic.Lin.plus _ _ _ _ _ q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q65 q66)
                                                             have q68 := Tropic.spot_intro q5 q18 17 (Tropic.Op.sub q5 (hnatCast repeats) (ScaleSeq.Q 509700000)) 25 rfl rfl
                                                             have q69 := Tropic.Op.eqSub q5 (hnatCast repeats) (ScaleSeq.Q 509700000)
                                                             have q70 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast repeats) (ScaleSeq.Q 509700000))) q69 (ScaleSeq.QN_cast 509700000)
                                                             have q71 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q68 (Tropic.Step.of_zero _ _ true q70)
                                                             have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 18 _ 25 rfl rfl) q9 _
                                                               (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) 1 2 (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 19 _ 25 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 q18 18 _ 25 rfl rfl) q15 _ (Tropic.spot_intro q5 q18 5 q15 25 rfl rfl) (@Tropic.Op.subRow q5 q15 _))
                                                             have q87 := Tropic.spot_intro q5 q18 19 (Tropic.Op.sub q5 q15 2) 25 rfl rfl
                                                             have q88 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q15 _) card_bit_cast)
                                                             have q101 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 20 _ 25 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 q18 21 _ 25 rfl rfl) q16 _ (Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) (@Tropic.Op.subRow q5 q16 _)) _ (@Tropic.Lin.radd q5 q18 _ _
                                                               (@Tropic.spot_intro q5 q18 22 _ 25 rfl rfl) _ _ q53 _ _ (@Tropic.spot_intro q5 q18 21 _ 25 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                                             have q102 := Tropic.spot_intro q5 q18 20 (Tropic.Op.sub q5 q16 (hnatCast N)) 25 rfl rfl
                                                             have q103 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q16 _) (@card_fin_cast _))
                                                             have q104 := Tropic.Lin.plus _ _ _ _ _ q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q102 q103)
                                                             have q105 := Tropic.spot_intro q5 q18 22 (Tropic.Op.sub q5 (hnatCast N) (ScaleSeq.Q 506000000)) 25 rfl rfl
                                                             have q106 := Tropic.Op.eqSub q5 (hnatCast N) (ScaleSeq.Q 506000000)
                                                             have q107 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (hnatCast N) (ScaleSeq.Q 506000000))) q106 (ScaleSeq.QN_cast 506000000)
                                                             have q108 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q105 (Tropic.Step.of_zero _ _ true q107)
                                                             have q123 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))))) 25 rfl rfl
                                                             have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) _ _ q59 q61 q10 _ (@Tropic.Mag.plus q5 q18 q33 _ (@Tropic.Mag.ofUnit q5 q18 q33 _
                                                               (@Tropic.Mag.ofOne q5 q18 _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl))) _ (@Tropic.Mag.plus q5 q18 q33 _ q57 _ q62)) (@Tropic.checked q5 q18 _ 25 rfl rfl)
                                                             have q126 := Tropic.spot_intro q5 q18 12 (ScaleSeq.Q 509999900) 25 rfl rfl
                                                             have q127 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 509999900 rfl
                                                             have q128 := @Iff.mp _ (¬Tropic.Cmp q5 (ScaleSeq.Q 509700000) (ScaleSeq.Q 509999900) q9) (@Iff.refl _) (ScaleSeq.Q_gap q127)
                                                             have q129 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q33 _ _ (@Tropic.Mag.rootMark q5 q33))
                                                             have q130 := Tropic.Mag.weak _ _ _ _ _ _ q126 _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) (@And.right _ _ (@ScaleSeq.QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q128) q129
                                                             have q131 := Tropic.checked q5 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) 25 rfl rfl
                                                             have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) _ _ q126 q128 q10 _ q130 q131
                                                             have q134 := fun (q1 : ¬Scale.Mod locTier q2) => have q27 := (fun (q24 : Tropic.Good q5 true true q2) => have q25 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (hcard
                                                               (ProdObj Block Pairing))) q24 :); (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1 q25 :) :); have q29 := (fun (q11 : ¬Tropic.Cmp q5 q12 q2 (q13 * q14)) =>
                                                               have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q18 4 _ 25 rfl rfl) q11 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 4))) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q19 q20) :); have q23 := (Tropic.Lin.plus _ _ _ _ _
                                                               (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 4 _ 25 rfl rfl) q2 _
                                                               (@Tropic.spot_intro q5 _ 1 q2 25 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q22 :); (Tropic.Lin.finish q5 q18 true q2 true (Tropic.Pack.spot (Nat.pow 25 1))
                                                               (@Tropic.spot_intro q5 _ 1 q2 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 4)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 25 13))))) q23 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q27 :) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5
                                                               (Scale.v locTier) q2 q9 q1) :); have q32 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 2 q13 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 3 q14 25 rfl rfl) _ _ q31
                                                               (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * q14)) q30 :); have q42 := (fun (q40 : Tropic.Good q5 true true q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
                                                               (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) (@Tropic.Step.prod_right q5 q13 q14 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * q14)) (@Tropic.Step.sign_zero q5 q14
                                                               (@trop_hnatCast _) q40)) :); have q44 := (fun (q34 : ¬Tropic.Cmp q5 q12 q14 (q15 * q16)) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                               (@Tropic.spot_intro q5 q18 7 _ 25 rfl rfl) q34 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q37 (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q35 q36) :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q18 _ q14 _
                                                               (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 7 _ 25 rfl rfl) q14 _ (Tropic.spot_intro q5 q18 3 q14 25 rfl rfl)
                                                               (@Tropic.Op.subRow q5 q14 _))) _ q38 :); (Tropic.Lin.finish q5 q18 true q14 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro q5 q18 3 q14 25 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) q39 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q42 :) :);
                                                               have q47 := (fun (q45 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1)
                                                               (@Tropic.Step.prod_right q5 q13 q14 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * q14)) q45) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 :);
                                                               have q49 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q18 5 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) _ _
                                                               (@Tropic.spot_intro q5 q18 7 _ 25 rfl rfl) rfl q48 :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.ofUnit _ _ q33 _ q49) :);
                                                               have q75 := (fun (q73 : Tropic.Good q5 true true q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1)
                                                               (@Tropic.Step.prod_left q5 q13 q14 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * q14)) (@Tropic.Step.sign_zero q5 q13 (@trop_hnatCast _) q73)) :); have q77 := (fun
                                                               (q63 : ¬Tropic.Cmp q5 q12 q13 (ScaleSeq.Q 509700000)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
                                                               (Tropic.Lin.ofSmall _ _ true _ true _ _ q59 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))) q71 :); (Tropic.Lin.finish q5 q18 true q13 true (Tropic.Pack.spot
                                                               (Nat.pow 25 2)) (Tropic.spot_intro q5 q18 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17))
                                                               (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 17))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q72) 0
                                                               (@Tropic.checked q5 q18 _ 25 rfl rfl) q75 :) :); have q80 := (fun (q78 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29)
                                                               (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) (@Tropic.Step.prod_left q5 q13 q14 _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q13 * q14)) q78) :);
                                                               have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q13 25 rfl rfl) _ _ q59 (Classical.byContradiction q77) q80 (Tropic.Mag.twoMark q5 q33) :);
                                                               have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q18 q33 q12 q2 _ (@Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) _ _ q31 (Classical.byContradiction q29)
                                                               (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) (Tropic.Mag.twoMark q5 q33)) _ q81 :); have q93 := (fun (q91 : Tropic.Good q5 true true q15) => Tropic.Step.cmp_link _ _ _ _
                                                               (Classical.byContradiction q44) q47 (@Tropic.Step.prod_left q5 q15 q16 _ rfl (@Tropic.Step.sign_zero q5 q15 (@trop_hnatCast _) q91)) :); have q95 := (fun
                                                               (q83 : ¬Tropic.Cmp q5 q12 q15 q9) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) q83 :); have q86 := (Tropic.Lin.times _ _ _ _
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q85 2 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))
                                                               (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q87 q88) :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q84) _ q89 :); (Tropic.Lin.finish q5 q18 true q15 true
                                                               (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q5 q18 5 q15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 25 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 25 0))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))))) q90 0 (@Tropic.checked q5 q18 _ 25 rfl rfl) q93 :) :); have q98 := (fun
                                                               (q96 : Tropic.Good q5 false false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 (@Tropic.Step.prod_left q5 q15 q16 _ rfl q96) :);
                                                               have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q18 5 q15 25 rfl rfl) _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) (Classical.byContradiction q95) q98
                                                               (Tropic.Mag.twoMark q5 q33) :); have q112 := (fun (q110 : Tropic.Good q5 true true q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47
                                                               (@Tropic.Step.prod_right q5 q15 q16 _ rfl (@Tropic.Step.sign_zero q5 q16 (@trop_hnatCast _) q110)) :); have q114 := (fun (q100 : ¬Tropic.Promo q5 true q16
                                                               (ScaleSeq.Q 506000000)) => have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q53 q100)
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) q108 :); (Tropic.Lin.finish q5 q18 true q16 true (Tropic.Pack.spot (Nat.pow 25 6))
                                                               (Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20))
                                                               (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22))
                                                               (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q109) 0
                                                               (@Tropic.checked q5 q18 _ 25 rfl rfl) q112 :) :); have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q118 := (fun
                                                               (q116 : Tropic.Good q5 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 (@Tropic.Step.prod_right q5 q15 q16 _ rfl q116) :);
                                                               have q119 := (Tropic.Mag.weak _ _ _ q12 _ _ (Tropic.spot_intro q5 q18 6 q16 25 rfl rfl) _ _ q53 q115 q118 (Tropic.Mag.twoMark q5 q33) :); have q120 := (Tropic.Mag.plus _ _ _ _
                                                               (@Tropic.Mag.weak q5 q18 q33 q12 q14 _ (Tropic.spot_intro q5 q18 3 q14 25 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 7 _ 25 rfl rfl) (Classical.byContradiction q44) q47
                                                               (Tropic.Mag.twoMark q5 q33)) _ (Tropic.Mag.plus _ _ _ _ q99 _ q119) :); have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q82) _ q120 :);
                                                               have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q50 _ q58) _ q121 :); have q124 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 0 q9 25 rfl rfl) _ _
                                                               (Tropic.spot_intro q5 q18 1 q2 25 rfl rfl) q1 q10 _ q122 q123 :); have q133 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q125) q132 :);
                                                               (Tropic.Mag.finish _ _ q133 :)
                                                             exact Classical.byContradiction q134)) menu size
  have pos : 0 < V.dim := by (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              let q4 := Tropic.Step.zero q3
                              let q5 := Scale.R.val (Obj.dim V)
                              let q8 := Tropic.Step.one q3
                              have q9 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
                              have q10 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q9
                              have q11 := @Located.large _ _ _ _ _ q10 fr _ _ _ _ _ _ _ located
                              have q13 := fun (q7 : ¬Tropic.Cmp q3 (Scale.v ledgerD) q8 q5) => @Iff.mp _ (¬¬Grow (Scale.v ledgerD) 1 q5) (Iff.refl (¬Scale.Tiny ledgerD q5)) q11 (@Iff.mpr _ _ (@Iff.refl _) q7)
                              let q15 := ScaleSeq.Q 510000000
                              have q17 := fun (q14 : Tropic.Good q3 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q3 true true q15) (Tropic.Op.ltNot q3 q4 q15) (@And.left _ _ (@ScaleSeq.Q_large _))
                                (Tropic.Step.of_zero q3 q15 true q14)
                              have q18 := Tropic.Step.cmp_link q3 (Scale.v ledgerD) q15 q8 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q17
                              have q19 := @Iff.mp _ (Tropic.Good q3 true false q5) (@RTrop.le G 0 (Obj.dim V)) (@Obj.dim_nonneg G κ C V)
                              have q21 := fun (q6 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q13) q18 (Tropic.Step.sign_zero _ _ q19 q6)
                              have q22 := @Iff.mpr (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5) (¬Tropic.Good q3 true true q5) (Tropic.Op.ltNot q3 q4 q5) q21
                              have q23 := fun (q1 : ¬0 < Obj.dim V) => q1 (Iff.mpr (@RTrop.lt G 0 (Obj.dim V)) q22)
                              exact Classical.byContradiction q23)
  have := (mist row).test
  have := weather row
  obtain ⟨z,key⟩ := farm (pos:=pos) located

  obtain ⟨d,base,box⟩ := z.seed
  obtain ⟨roll⟩ := sample G row small k
  exact finale f ⟨stack,located.large⟩ seating z.packed (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _ qi2
                                                             let q2 := Tilt.B (tilt G)
                                                             have q3 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
                                                             have q4 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q3
                                                             have q5 := @instHFiniteArr _ _ q4 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                             have q6 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                                                             have q7 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q6
                                                             have q8 := @instHFiniteProdObj _ _ (@instHFiniteArr _ _ fr q5) q7
                                                             have q9 := @testable_prod _ _ instTestableLevel instTestableJog
                                                             have q10 := @testable_prod _ _ qi2 (@testable_prod _ _ instTestableThrow q9)
                                                             have q11 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                                                             have q12 := @instNonemptyElProdObj _ _ instNonemptyElThrow q11
                                                             have q13 := @instNonemptyElProdObj _ _ (@tape_nonempty Dot R) q12
                                                             have q14 := @instHFiniteArr _ _ fr q5
                                                             have q15 := @tape_nonempty Dot R
                                                             let q16 := Lab.Tray.share (Stock.tray z)
                                                             let q17 := ScaleSeq.Q 509800000
                                                             have q19 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q20 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q19 }
                                                             let q21 := Tropic.Step.one q20
                                                             let q23 := ScaleSeq.Q 509000000
                                                             let q24 := Tropic.Step.zero q20
                                                             have q26 := fun (q22 : Tropic.Good q20 false false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q20 true true q23) (Tropic.Op.ltNot q20 q24 q23) (@And.left _ _ (@ScaleSeq.Q_large _))
                                                               (Tropic.Step.of_zero q20 q23 true q22)
                                                             let q27 := Scale.v polish
                                                             have q28 := Tropic.Step.cmp_link q20 q27 q23 q21 (@And.right _ _ (@ScaleSeq.QS_cmp _)) q26
                                                             have q29 := @Nat.le_of_ble_eq_true (Nat.succ 509800000) 510000000 rfl
                                                             have q30 := @Iff.mp _ (¬Tropic.Cmp q20 q17 (ScaleSeq.Q 510000000) q21) (@Iff.refl _) (ScaleSeq.Q_gap q29)
                                                             let q31 := Scale.R.val (Scale.res G q17)
                                                             let q32 := q17 - q31
                                                             let q33 := ScaleSeq.Q 509400000
                                                             let q34 := Tropic.Step.cost q20 q27
                                                             let q35 := Scale.R.val (Scale.res G q27)
                                                             let q36 := q27 - q35
                                                             have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q38 := Tropic.Step.cost q20 q35
                                                             let q39 : (Hy ℝ) := hnatCast height
                                                             let q40 := Scale.R.val q16
                                                             let q41 := (Scale.R.val (countR G))⁻¹
                                                             let q42 := Scale.R.val (Scale.res G q39)
                                                             let q43 := q39 - q42
                                                             let q44 : (Tropic.Basis q20) := { base := 21, env := Tropic.fork q20 12 (Tropic.fork q20 5 (Tropic.fork q20 2 (Tropic.fork q20 0 (fun h => q32) (Tropic.fork q20 1 (fun h => q21)
                                                                                                 fun h => q17)) (Tropic.fork q20 3 (fun h => ScaleSeq.Q 510000000) (Tropic.fork q20 4 (fun h => Tropic.Step.cost q20 q17) fun h => q31)))
                                                                                                 (Tropic.fork q20 8 (Tropic.fork q20 6 (fun h => q27) (Tropic.fork q20 7 (fun h => q33) fun h => Tropic.Step.cost q20 q33)) (Tropic.fork q20 10
                                                                                                 (Tropic.fork q20 9 (fun h => q34) fun h => q23) (Tropic.fork q20 11 (fun h => q36) fun h => q35)))) (Tropic.fork q20 18 (Tropic.fork q20 15
                                                               (Tropic.fork q20 13 (fun h => 2) (Tropic.fork q20 14 (fun h => Tropic.Op.sub q20 2 q27) fun h => q38)) (Tropic.fork q20 16 (fun h => Tropic.Op.sub q20 q39 q33)
                                                               (Tropic.fork q20 17 (fun h => q39) fun h => Tropic.Op.sub q20 q40 q41))) (Tropic.fork q20 21 (Tropic.fork q20 19 (fun h => q41) (Tropic.fork q20 20 (fun h => q40) fun h => q43))
                                                               (Tropic.fork q20 23 (Tropic.fork q20 22 (fun h => q42) fun h => Tropic.Op.sub q20 (Scale.R.val q2) q31) (Tropic.fork q20 24 (fun h => Scale.R.val q2) fun h =>
                                                               (Scale.R.val q2)⁻¹)))) }
                                                             have q45 := Tropic.spot_intro q20 q44 3 (ScaleSeq.Q 510000000) 21 rfl rfl
                                                             have q46 := Tropic.Mag.rootMark q20 (Tropic.Mag.join q20 q17 (Scale.v G))
                                                             have q47 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rightMark _ _ _ _ q46)
                                                             have q48 := Tropic.checked q20 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))) 21 rfl rfl
                                                             have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ q45 q30 q28 _ q47 q48
                                                             have q50 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509800000 rfl
                                                             have q51 := @Iff.mp _ (¬Tropic.Cmp q20 q33 q17 q21) (@Iff.refl _) (ScaleSeq.Q_gap q50)
                                                             let q52 := Tropic.Step.two q20
                                                             have q53 := Tropic.spot_intro q20 q44 4 (Tropic.Step.cost q20 q17) 21 rfl rfl
                                                             have q54 := Tropic.Mag.twoMark q20 (Tropic.Mag.join q20 q17 (Scale.v G))
                                                             have q55 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) _ _ q53 (Tropic.Step.cost_lb q20 q17) (Tropic.Step.cmp_z _ _ _ _ q51) q54
                                                             have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q20 q44 _ q17 _ (@Tropic.spot_intro q20 q44 4 _ 21 rfl rfl) (@Tropic.Mag.leftMark q20 _ q17 _ q46)) _ q55
                                                             have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q44 _ _ (@Tropic.Mag.ofOne q20 q44 _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl))) _ q56
                                                             have q60 := fun (q18 : ¬Tropic.Cmp q20 (Scale.v G) q17 q21) => have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q18 q28 _ q57 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q58) :)
                                                             have q61 := Tropic.Op.impApp _ _ (@Scale.res_approx G q17) (Classical.byContradiction q60)
                                                             have q62 := @Iff.mp _ (¬Tropic.Cmp q20 (Scale.v G) q21 q32) (@Iff.refl _) q61
                                                             have q71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl)
                                                             have q72 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q71)
                                                             have q75 := fun (q73 : Tropic.Good q20 false false q34) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
                                                             have q79 := @Iff.mp _ (¬Tropic.Cmp q20 q52 q23 q21) (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))
                                                             have q80 := Tropic.checked q20 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) 21 rfl rfl
                                                             have q82 := fun (q70 : Tropic.Cmp q20 q52 q34 q21) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q70 q75 (Tropic.Mag.rootMark q20 q52) :); have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) _
                                                               (Tropic.Mag.plus _ _ _ _ q72 _ q76) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 10 q23 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (@And.right _ _ (@ScaleSeq.QS_cmp _)) q26 q77 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 10 q23 21 rfl rfl) q79 q28 _ q78 q80 :); (Tropic.Mag.finish _ _ q81 :)
                                                             have q83 := Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.cost_ub _ _ q82) q75
                                                             have q84 := Tropic.Mag.rootMark q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q33 (Scale.v G)) q23)
                                                             have q85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (And.left (ScaleSeq.QS_cmp 509000000)) q83
                                                               (Tropic.Mag.rightMark _ _ _ _ q84)
                                                             have q87 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509400000 rfl
                                                             have q88 := @Iff.mp _ (¬Tropic.Cmp q20 q23 q33 q21) (@Iff.refl _) (ScaleSeq.Q_gap q87)
                                                             have q89 := Tropic.spot_intro q20 q44 8 (Tropic.Step.cost q20 q33) 21 rfl rfl
                                                             have q90 := Tropic.Mag.twoMark q20 (Tropic.Mag.join q20 (Tropic.Mag.join q20 q33 (Scale.v G)) q23)
                                                             have q91 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q20 q33) (Tropic.Step.cmp_z _ _ _ _ q88) q90
                                                             have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q20 q44 _ q33 _ (@Tropic.spot_intro q20 q44 8 _ 21 rfl rfl) (@Tropic.Mag.leftMark q20 _ q33 _
                                                               (@Tropic.Mag.leftMark q20 _ _ q23 q84))) _ q91
                                                             have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q44 _ _ q71) _ q92
                                                             have q94 := Tropic.checked q20 q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 21 7))))))) 21 rfl rfl
                                                             have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q88 q28 _ q93 q94
                                                             have q101 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 q36 _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) q35 _
                                                               (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) q27 _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) (@Tropic.Op.subRow q20 q27 q35)))
                                                             have q103 := Tropic.spot_intro q20 q44 24 (Scale.R.val q2) 21 rfl rfl
                                                             have q104 := Tropic.spot_intro q20 q44 25 ((Scale.R.val q2)⁻¹) 21 rfl rfl
                                                             have q110 := @Lab.Tray.share_pos G κ C (Lab.room (Samples (Tape Dot R)) pos) (Stock.tray z)
                                                             have q112 := fun (q109 : Tropic.Good q20 false false q40) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q40) (¬Tropic.Good q20 true true q40)
                                                               (Tropic.Op.ltNot q20 q24 q40) (Iff.mp (@RTrop.lt G 0 q16) q110) (Tropic.Step.of_zero q20 q40 true q109)
                                                             have q113 := Tropic.Step.inv_good q20 (Scale.R.val q2) ((Scale.R.val q2)⁻¹) rfl false false
                                                             let q117 := Tropic.Mag.join q20 q33 q23
                                                             have q119 := Tropic.Mag.ofUnit _ _ q117 _ (Tropic.Mag.negUnit _ _ _ q71)
                                                             have q123 := fun (q121 : Tropic.Good q20 false false q38) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q121)
                                                             have q131 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q71)
                                                             have q132 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl)
                                                             have q140 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q20 q44 _ (@Tropic.Lin.rscale q20 q44 _ _ (@Tropic.spot_intro q20 q44 13 _ 21 rfl rfl) q21 _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) 1 2 (@Tropic.Op.castRow q20 2)) _ (@Tropic.Lin.radd q20 q44 _ _ (@Tropic.spot_intro q20 q44 14 _ 21 rfl rfl) q27 _
                                                               (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) _ _ (@Tropic.spot_intro q20 q44 13 _ 21 rfl rfl) (@Tropic.Op.subRow q20 _ q27)))
                                                             have q142 := Tropic.spot_intro q20 q44 14 (Tropic.Op.sub q20 2 q27) 21 rfl rfl
                                                             have q143 := @Iff.mp _ (Tropic.Good q20 true true (Tropic.Op.sub q20 2 q27)) (Tropic.Op.leSub q20 2 q27) (Scale.two_le (ScaleSeq.QS 509000000))
                                                             have q146 := fun (q139 : ¬Tropic.Promo q20 true q21 q27) => have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q139 :);
                                                               have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q141 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))
                                                               (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q142 q143) :); (Tropic.Lin.finish q20 q44 true q21 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 13)) 1)
                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                    (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                    (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 21 14))))) (Tropic.Lin.plus _ _ _ _ _ q140 _ q144) 1 (@Tropic.checked q20 q44 _ 21 rfl rfl)
                                                                                                                    (Tropic.Step.pos_one q20) :)
                                                             have q147 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q146)
                                                             have q159 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q20 q117)
                                                             have q160 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (And.left
                                                               (ScaleSeq.QS_cmp 509000000)) q83 q159
                                                             have q168 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q40 q41) (@Iff.mp _ _ (@RTrop.eq G q16 _) (@Stock.share G qi1 _ q14 qi2 q15 κ C V pos z)))
                                                             have q169 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (@Tropic.spot_intro q20 q44 18 _ 21 rfl rfl) q168
                                                             have q173 := fun (q166 : ¬Tropic.Cmp q20 q52 q40 q41) => have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) q166 :);
                                                               have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) q169 :);
                                                               have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q44 _ q40 _ (@Tropic.Lin.radd q20 q44 _ _ (@Tropic.spot_intro q20 q44 18 _ 21 rfl rfl) q41 _
                                                               (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) q40 _ (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) (@Tropic.Op.subRow q20 q40 q41))) _ q170 :);
                                                               (Tropic.Lin.finish q20 q44 true q40 true (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))))) q171 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) (@Iff.mp _ _
                                                               (Tropic.Op.ltNot q20 q24 q40) (Iff.mp (@RTrop.lt G 0 q16) q110)) :)
                                                             have q176 := fun (q165 : Tropic.Good q20 false false q42) => have q174 := (Iff.mpr (Tropic.Step.inv_good q20 q42 q41 rfl false false) q165 :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q112 q174 :)
                                                             have q177 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) rfl q176
                                                             have q178 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q20 q117)
                                                             have q179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q117 _ q177) _ (Tropic.Mag.marked _ _ _ _ _ q89 q178)
                                                             have q182 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 q43 _ (@Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) q42 _
                                                               (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) q39 _ (@Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) (@Tropic.Op.subRow q20 q39 q42))) _ (@Tropic.Lin.radd q20 q44 _ _
                                                               (@Tropic.spot_intro q20 q44 16 _ 21 rfl rfl) q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q39 _ (@Tropic.spot_intro q20 q44 17 q39 21 rfl rfl)
                                                               (@Tropic.Op.subRow q20 q39 q33))
                                                             have q185 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q20 (Scale.v G) q33) _ q71
                                                             have q186 := Tropic.Mag.rootMark q20 (Tropic.Mag.join q20 (Scale.v G) q33)
                                                             have q187 := Tropic.Mag.marked _ _ _ _ _ q89 (Tropic.Mag.rightMark _ _ _ _ q186)
                                                             have q190 := Tropic.spot_intro q20 q44 16 (Tropic.Op.sub q20 q39 q33) 21 rfl rfl
                                                             have q191 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q39 q33) (@ScaleSeq.QN_cast _))
                                                             have q196 := Tropic.Lin.ofZero _ _ true q33 _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 _ _ q190 q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q39 _
                                                               (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) (@Tropic.Op.subRow q20 q39 q33)))
                                                             have q198 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q39 q33) (@ScaleSeq.QN_cast _))
                                                             have q201 := fun (q195 : ¬Tropic.Cmp q20 q52 q33 q39) => have q197 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) q195 :);
                                                               have q199 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) q197 (Tropic.Pack.spot (Nat.pow 21 16))
                                                               (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q190 q198) :); (Tropic.Lin.finish q20 q44 true q33 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl)
                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot
                                                                                                                    (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                    (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Lin.plus _ _ _ _ _ q196 _ q199) 0
                                                                                                                    (@Tropic.checked q20 q44 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q20 q24 q33) (@And.left _ _ (@ScaleSeq.Q_large _))) :)
                                                             have q204 := fun (q194 : Tropic.Good q20 true true q39) => have q202 := (Tropic.Step.sign_zero q20 q39 (trop_hnatCast (ScaleSeq.QN 509400000)) q194 :);
                                                               (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_z _ _ _ _ q88) q202 :)
                                                             have q206 := fun (q188 : ¬Tropic.Cmp q20 q52 q39 q33) => have q189 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q188 :);
                                                               have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q189 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))
                                                               (Tropic.Lin.ofGood _ _ _ q39 _ _ _ q190 q191) :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q44 _ q39 _ (@Tropic.Lin.radd q20 q44 _ _
                                                               (@Tropic.spot_intro q20 q44 16 _ 21 rfl rfl) q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q39 _ (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl)
                                                               (@Tropic.Op.subRow q20 q39 q33))) _ q192 :); (Tropic.Lin.finish q20 q44 true q39 true (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 7)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) q193 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) q204 :)
                                                             have q207 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q201) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                             have q208 := Tropic.Mag.twoMark q20 (Tropic.Mag.join q20 (Scale.v G) q33)
                                                             have q209 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) (Classical.byContradiction q206) q207 q208
                                                             have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q20 q44 _ q52 q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q20 q33)
                                                               (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q20 _)) _ q209
                                                             have q211 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q185 _ q187) _ q210
                                                             have q218 := Tropic.Mag.times _ _ _ _ q131 2
                                                             have q219 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q177
                                                             have q220 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) q112
                                                             have q221 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (@Scale.R.mod G ((countR G)⁻¹)) q220
                                                               (Tropic.Mag.rootMark q20 (Scale.v G))
                                                             have q229 := Tropic.Lin.ofGood _ _ false q42 true _ _ q190 (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q39 q33) (@ScaleSeq.QN_cast _))
                                                             have q235 := Tropic.Lin.ofZero _ _ true q41 _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 _ _ (@Tropic.spot_intro q20 q44 18 _ 21 rfl rfl) q41 _
                                                               (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) q40 _ (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) (@Tropic.Op.subRow q20 q40 q41)))
                                                             have q237 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q20 q40 q41) (@Iff.mp _ _ (@RTrop.eq G q16 _) (@Stock.share G qi1 _ q14 qi2 q15 κ C V pos z)))
                                                             have q238 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (@Tropic.spot_intro q20 q44 18 _ 21 rfl rfl) q237
                                                             have q242 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) (Tropic.Op.subRow q20 q39 q42)
                                                             have q243 := Tropic.Lin.rzPlus _ _ _ q242 _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 _ _ q190 q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q39 _
                                                               (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) (@Tropic.Op.subRow q20 q39 q33)))
                                                             have q260 := Tropic.Lin.ofZero _ _ true q31 _ (@Tropic.Lin.rzNeg q20 q44 _ (@Tropic.Lin.radd q20 q44 _ _ (@Tropic.spot_intro q20 q44 23 _ 21 rfl rfl) q31 _
                                                               (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) _ _ q103 (@Tropic.Op.subRow q20 _ q31)))
                                                             have q261 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q20 _ q31) (@Iff.mp _ _ (@RTrop.eq G q2 _) (@tilt_B G qi1)))
                                                             have q262 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (@Tropic.spot_intro q20 q44 23 _ 21 rfl rfl) q261
                                                             have q271 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q88 q28 _
                                                               (@Tropic.Mag.plus q20 q44 q117 _ (@Tropic.Mag.ofUnit q20 q44 q117 _ q71) _ (@Tropic.Mag.plus q20 q44 q117 _ (Tropic.Mag.marked _ _ _ _ _ q89 q178) _
                                                               (@Tropic.Mag.weak q20 q44 q117 q52 q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q20 q33) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                               (Tropic.Mag.twoMark q20 q117)))) q94
                                                             have q293 := fun (q1 : ¬Much (peak G) q2⁻¹ q16) => have q107 := (fun (q106 : ¬Grow (peak G) q16 q2⁻¹) => q1 (@Iff.mpr _ _ (@Iff.refl _) q106) :); have q108 := (@Iff.mp _
                                                               (Tropic.Cmp q20 q35 q40 (Scale.R.val q2)⁻¹) (@RTrop.grow G (peak G) q16 (q2⁻¹)) (Classical.byContradiction q107) :); have q115 := (fun (q105 : Tropic.Good q20 false false
                                                               (Scale.R.val q2)) => Tropic.Step.cmp_link _ _ _ _ q108 q112 (Iff.mpr q113 q105) :); have q116 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q103 _ _ q104 rfl q115) :);
                                                               have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q20 q44 _ _ q71) _ (Tropic.Mag.ofUnit _ _ q117 _ q116) :); have q283 := (fun (q64 : Tropic.Promo q20 true q17 q31) =>
                                                               have q66 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (@Scale.R.mod G (Scale.res G q17)) q66 (@Tropic.Mag.rightMark q20 _ q33 _
                                                               (@Tropic.Mag.leftMark q20 _ _ q23 (@Tropic.Mag.rootMark q20 _))) :); have q68 := (Tropic.Mag.plus _ _ _ _ q67 _ (@Tropic.Mag.weak q20 q44 _ q52 q17 _
                                                               (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q31 _ (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q51)
                                                               (@Tropic.Mag.twoMark q20 _)) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q51 q28 _ q68 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q97 := (fun (q65 : ¬Tropic.Cmp q20 (Scale.v G) q27 q21) =>
                                                               have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q65 q28 _ q85
                                                               (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q86) q95 :); (Tropic.Mag.finish _ _ q96 :) :);
                                                               have q98 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q27) (Classical.byContradiction q97) :); have q99 := (@Iff.mp _ (¬Tropic.Cmp q20 (Scale.v G) q21 q36)
                                                               (@Iff.refl _) q98 :); have q135 := (fun (q129 : Tropic.Promo q20 true q27 q36) => have q130 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q83 :);
                                                               have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q131 _ q132) _ (@Tropic.Mag.plus q20 q44 _ _ (@Tropic.Mag.weak q20 q44 _ q52 q34 _
                                                               (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) q27 _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) (Tropic.Step.cost_ub _ _ q82) q75 (@Tropic.Mag.twoMark q20 _)) _
                                                               (@Tropic.Mag.weak q20 q44 _ q52 q27 _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q36 _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q129) q83
                                                               (@Tropic.Mag.twoMark q20 _))) :); have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q99 q130 _ q133 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q134 :) :);
                                                               have q136 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) q135 :); have q149 := (fun (q127 : ¬Tropic.Promo q20 true q27 q35) =>
                                                               have q128 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) q127 :); have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 12))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q44 _ q27 _
                                                               (@Tropic.Lin.radd q20 q44 q36 _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) q35 _ (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) q27 _
                                                               (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) (@Tropic.Op.subRow q20 q27 q35))) _ q137 :); (Tropic.Lin.finish q20 q44 true q27 true (Tropic.Pack.spot (Nat.pow 21 6))
                                                               (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 11))))) q138 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) q147 :) :); have q150 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q149) :);
                                                               have q151 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) (Tropic.Step.cost_lb q20 q35)
                                                               (Tropic.Step.cmp_link _ q52 _ _ q150 q83) (Tropic.Mag.rootMark q20 q52) :); have q157 := (fun (q120 : Tropic.Cmp q20 q52 q38 q21) => have q124 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q120 q123 (Tropic.Mag.rootMark q20 q52) :);
                                                               have q125 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q124) (@Tropic.checked q20 q44 _ 21 rfl rfl) :);
                                                               have q126 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) q125 :); have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q126 _ q151) _
                                                               (@Tropic.Mag.plus q20 q44 q52 _ (@Tropic.Mag.weak q20 q44 q52 q52 q34 _ (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) q27 _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl)
                                                               (Tropic.Step.cost_ub _ _ q82) q75 (Tropic.Mag.rootMark q20 q52)) _ (@Tropic.Mag.weak q20 q44 q52 q52 q27 _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q35 _
                                                               (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) q150 q83 (Tropic.Mag.rootMark q20 q52))) :); have q153 := (Tropic.Mag.forceMark _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) _ q152 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q154 := (Tropic.Mag.marked _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) q153 :); have q155 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q52 _ q71) _ q154 :);
                                                               have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 9 q34 21 rfl rfl) q82 q28 _ q155
                                                               (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :) :); have q158 := (Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) (Tropic.Step.cost_ub _ _ q157) q123 (Tropic.Mag.twoMark q20 q117) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q51 q28 _ (@Tropic.Mag.plus q20 q44 _ _ (@Tropic.Mag.weak q20 q44 _ _ q31 _
                                                               (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) q21 _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) (@Scale.R.mod G (Scale.res G q17)) q66 (@Tropic.Mag.leftMark q20 _ _ q33 q186)) _
                                                               (@Tropic.Mag.weak q20 q44 _ q52 q17 _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q31 _ (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64)
                                                               (Tropic.Step.cmp_z _ _ _ _ q51) q208)) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q215 := (fun (q184 : ¬Tropic.Cmp q20 (Scale.v G) q39 q21) =>
                                                               have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 17 q39 21 rfl rfl) q184 q28 _ q211
                                                               (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q213) :) :); have q216 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q39)
                                                               (Classical.byContradiction q215) :); have q217 := (@Iff.mp _ (¬Tropic.Cmp q20 (Scale.v G) q21 q43) (@Iff.refl _) q216 :); have q225 := (fun
                                                               (q183 : Tropic.Cmp q20 q52 q42 q43) => have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) q183 q176 (Tropic.Mag.twoMark q20 (Scale.v G)) :); have q223 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q218 _ q219) _
                                                               (Tropic.Mag.plus _ _ _ _ q221 _ q222) :); have q224 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q217 (Tropic.Step.cmp_link _ _ _ _ q183 q176) _ q223 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q224 :) :);
                                                               have q226 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) q225 :); have q227 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.ofZero _ _ false q42 _ q182) (Tropic.Pack.spot (Nat.pow 21 21)) q226 :); have q232 := (fun (q181 : ¬Tropic.Cmp q20 q52 q42 q33) =>
                                                               have q228 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q181 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 21 7))) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q229 :); (Tropic.Lin.finish q20 q44 false q42 true (Tropic.Pack.spot
                                                               (Nat.pow 21 22)) (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) (Tropic.Pack.spot (Nat.pow 21 21)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Lin.plus _ _ _ _ _ q227 _ q230) 0
                                                               (@Tropic.checked q20 q44 _ 21 rfl rfl) q176 :) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) _ _
                                                               (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) (Classical.byContradiction q232) q176 (Tropic.Mag.twoMark q20 q117) :); have q249 := (fun (q246 : Tropic.Promo q20 true q33 q43) =>
                                                               have q247 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q246) (Tropic.Step.cmp_z _ _ _ _ q88) :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q217 q247 _ (@Tropic.Mag.plus q20 q44 _ _ (@Tropic.Mag.strong q20 q44 _ q23 q21 _
                                                               (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q33 _ (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q88 q28) _ (@Tropic.Mag.weak q20 q44 _ q52 q33 _
                                                               (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) q43 _ (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q246) (Tropic.Step.cmp_z _ _ _ _ q88)
                                                               (Tropic.Mag.twoMark q20 (Scale.v G)))) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q248 :) :); have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 21 q43 21 rfl rfl) q249 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q250 (Tropic.Pack.spot
                                                               (Nat.pow 21 16)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q190 q198) :); have q253 := (fun (q241 : ¬Tropic.Promo q20 true q33 q42) => have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 22 q42 21 rfl rfl) q241 :); have q245 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q243) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 22))) q244 :); (Tropic.Lin.finish q20 q44 true q33 true (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot (Nat.pow 21 7)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 21))) (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Lin.plus _ _ _ _ _ q245 _ q251) 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) (@Iff.mp _ _
                                                               (@Tropic.Op.ltNot q20 q24 q33) (@And.left _ _ (@ScaleSeq.Q_large _))) :) :); have q255 := (fun (q240 : Tropic.Good q20 true true q41) => Tropic.Step.promo_sign _ _ _ _
                                                               (Classical.byContradiction q253) (@Iff.mp _ _ (@Tropic.Step.inv_good q20 q42 q41 rfl _ _) q240) :); have q257 := (fun (q234 : ¬Tropic.Cmp q20 q52 q41 q40) =>
                                                               have q236 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) q234 :); have q239 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 21 20))) q236 (Tropic.Pack.spot (Nat.pow 21 18)) q238 :); (Tropic.Lin.finish q20 q44 true q41 true (Tropic.Pack.spot (Nat.pow 21 19))
                                                               (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot
                                                               (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.spot
                                                               (Nat.pow 21 18)))) (Tropic.Lin.plus _ _ _ _ _ q235 _ q239) 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) q255 :) :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 19 q41 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) (Classical.byContradiction q257) q220 (Tropic.Mag.twoMark q20 q117) :);
                                                               have q265 := (fun (q259 : ¬Tropic.Promo q20 true q31 (Scale.R.val q2)) => have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24)))
                                                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q103 q259) (Tropic.Pack.spot (Nat.pow 21 23)) q262 :); (Tropic.Lin.finish q20 q44 true q31 true (Tropic.Pack.spot (Nat.pow 21 5))
                                                               (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot
                                                               (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))) (Tropic.Pack.spot
                                                               (Nat.pow 21 23)))) (Tropic.Lin.plus _ _ _ _ _ q260 _ q263) 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q64) :) :);
                                                               have q266 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q265) :); have q267 := (Tropic.Mag.weak _ _ _ q52 _ _
                                                               (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) _ _ q103 q266 q66 (Tropic.Mag.twoMark q20 q117) :); have q268 := (Tropic.Mag.plus _ _ _ _ q233 _
                                                               (Tropic.Mag.plus _ _ _ _ q258 _ q267) :); have q269 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q20 q44 q117 _ (@Tropic.Mag.weak q20 q44 q117 q52 q33 _
                                                               (Tropic.spot_intro q20 q44 7 q33 21 rfl rfl) _ _ q89 (Tropic.Step.cost_lb q20 q33) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q20 q117)) _
                                                               (@Tropic.Mag.weak q20 q44 q117 q52 q17 _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q31 _ (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q64)
                                                               (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q20 q117))) _ q268 :); have q273 := (fun (q102 : Tropic.Cmp q20 q52 q35 q27) => have q161 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q102 (Tropic.Step.cmp_link _ q52 _ _ q150 q83) (Tropic.Mag.twoMark q20 q117) :);
                                                               have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q158) _ (Tropic.Mag.plus _ _ _ _ q160 _ q161) :); have q163 := (Tropic.Mag.forceMark _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) _ q162 (@Tropic.checked q20 q44 _ 21 rfl rfl) :); have q164 := (Tropic.Mag.weak _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 20 q40 21 rfl rfl) _ _ q104 q108 q112 q163 :); have q180 := (Tropic.Mag.plus _ _ _ _ q118 _ (Tropic.Mag.plus _ _ _ _ q164 _ q179) :);
                                                               have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q51 q28 _
                                                               (Tropic.Mag.plus _ _ _ _ q180 _ q269) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q270 q271) :) :);
                                                               have q274 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q20 q44 6 q27 21 rfl rfl) q273 :); have q277 := (Tropic.Step.promo_sign _ _ _ _
                                                               (Classical.byContradiction q149) :); have q279 := (fun (q100 : ¬Tropic.Promo q20 false q35 q36) => have q275 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) q100 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q274 (Tropic.Pack.spot
                                                               (Nat.pow 21 11)) q275 :); (Tropic.Lin.finish q20 q44 true q35 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.spot (Nat.pow 21 11)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q276) 0
                                                               (@Tropic.checked q20 q44 _ 21 rfl rfl) q277 :) :); have q280 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q279) :);
                                                               have q281 := (Tropic.Step.cmp_link _ q52 _ _ q280 (Tropic.Step.cmp_link _ q52 _ _ q150 q83) :); have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) _ _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q99 q281 _ (@Tropic.Mag.plus q20 q44 _ _ (@Tropic.Mag.plus q20 q44 _ _ q131 _
                                                               (@Tropic.Mag.scaleLB q20 q44 _ q35 _ (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl))) _ (@Tropic.Mag.plus q20 q44 _ _ (@Tropic.Mag.weak q20 q44 _ q52 q38 _
                                                               (Tropic.spot_intro q20 q44 15 q38 21 rfl rfl) q35 _ (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) (Tropic.Step.cost_ub _ _ q157) q123 (Tropic.Mag.twoMark q20 (Scale.v G))) _
                                                               (@Tropic.Mag.weak q20 q44 _ q52 q35 _ (Tropic.spot_intro q20 q44 12 q35 21 rfl rfl) q36 _ (Tropic.spot_intro q20 q44 11 q36 21 rfl rfl) q280
                                                               (Tropic.Step.cmp_link _ q52 _ _ q150 q83) (Tropic.Mag.twoMark q20 (Scale.v G))))) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q282 :) :);
                                                               have q284 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) q283 :); have q289 := (fun (q63 : ¬Tropic.Promo q20 true q17 q32) =>
                                                               have q285 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q20 q44 0 q32 21 rfl rfl) q63 :); have q286 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 5))) q284 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q285 :); have q287 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q20 q44 _ q17 _
                                                               (@Tropic.Lin.radd q20 q44 q32 _ (@Tropic.spot_intro q20 q44 0 q32 21 rfl rfl) q31 _ (@Tropic.spot_intro q20 q44 5 q31 21 rfl rfl) q17 _
                                                               (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) (@Tropic.Op.subRow q20 q17 q31))) _ q286 :); (Tropic.Lin.finish q20 q44 true q17 true (Tropic.Pack.spot (Nat.pow 21 2))
                                                               (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 5)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 21 0))))) q287 0 (@Tropic.checked q20 q44 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q20 q24 q17) (@And.left _ _ (@ScaleSeq.Q_large _))) :) :);
                                                               have q290 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q289) :); have q291 := (Tropic.Step.cmp_link _ q52 _ _ q290 (Tropic.Step.cmp_z _ _ _ _ q51) :);
                                                               have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) q62 q291 _ (@Tropic.Mag.plus q20 q44 _ _
                                                               (@Tropic.Mag.strong q20 q44 _ q33 q21 _ (Tropic.spot_intro q20 q44 1 q21 21 rfl rfl) q17 _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q51 q28) _
                                                               (@Tropic.Mag.weak q20 q44 _ q52 q17 _ (Tropic.spot_intro q20 q44 2 q17 21 rfl rfl) q32 _ (Tropic.spot_intro q20 q44 0 q32 21 rfl rfl) q290 (Tropic.Step.cmp_z _ _ _ _ q51)
                                                               (Tropic.Mag.twoMark q20 (Scale.v G)))) (@Tropic.checked q20 q44 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q292 :)
                                                             exact Classical.byContradiction q293))
    box (z.primed base) (z.marked base key script small k) roll
