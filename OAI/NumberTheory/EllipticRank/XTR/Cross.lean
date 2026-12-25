-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.NSA.REval
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

public section
namespace OAI.NumberTheory.RankCircuits.NSA
open HMeasure Growth

variable {G H : Scale} {I : Obj} (μ : HMeasure I)
variable [SlimSupport μ] [G.ModMass μ] [H.ModMass μ]
variable {f : I → G.R} {g : I → H.R} {s : ℝˢ}

theorem reval_cross {L : ℝˢ} (hf : Legal f) (hg : Legal g)
    (hm : mass μ ≼ₐ[s] 1) (m : G.Mod s) (n : H.Mod s) (k : L ≼ₐ[s] 1)
    (h : ∀ i, (g i).val ≤ₐ[s] L * (f i).val) :
    (reval μ g).val ≤ₐ[s] L * (reval μ f).val := by
  obtain ⟨a,u⟩ := hf.approxRes_on μ
  obtain ⟨b,v⟩ := hg.approxRes_on μ
  have r := heval_ale μ (f := b) (g := fun i => L * a i) hm (by exact fun I_1 => legal_ieval_const b I_1)
    (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty L) J) (Plot.app (legal_ieval_const a J) ‹Plot x›)))
    (fun i hi => by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := ieval b i
                     let q3 := L * ieval a i
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     let q7 := ieval a i - Scale.R.val (f i)
                     have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q7) (@Iff.refl _) (u _ hi)
                     let q11 := q2 - q3
                     let q12 := max q11 0
                     let q13 := Tropic.Op.mul q5 L q7
                     let q15 := Tropic.Step.two q5
                     let q16 := Tropic.Step.zero q5
                     let q17 := Tropic.Op.sub q5 q12 q16
                     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q23 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                     have q24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q23 rfl
                     have q25 := Tropic.X.NF.scale q5 q6 2 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q24
                     have q28 := fun (q20 : ¬Tropic.Cmp q5 q15 2 q6) => have q22 := (Tropic.X.D.small _ false _ false q6 _ (Tropic.X.NF.one q5) q20 :); have q26 := (Tropic.X.D.donePos _ _ _ _
                       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q22 q24) q25 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q26) :)
                     have q31 := fun (q29 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q29)
                     have q32 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) q31
                     have q33 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q34 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q12 q16) (Tropic.X.NF.atom q5 q12) (@Eq.refl (Obj.El (fixed ℝ)) q16) q33
                     let q39 := @Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (ieval a i) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                     have q40 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q39
                     have q41 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) L _ _ _ 1 q40
                     have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                     let q43 := @Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                     let q44 := @Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q39)
                     have q45 := Tropic.X.NF.mul q5 L (ieval a i) q3 q43 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39) q44 rfl (Tropic.X.NF.atom q5 L) (Tropic.X.NF.atom q5 (ieval a i)) q42
                     have q46 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q39) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q47 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q48 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q46 q47
                     have q49 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q3) (Tropic.X.NF.atom q5 q2) q45 q48
                     have q50 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                       (⟨1, 0, 0⟩) rfl
                     have q51 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q39) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q51 q33
                     have q53 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q54 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q50 q52 q53
                     have q55 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q12 q11) (Tropic.X.NF.atom q5 q12) q49 q54
                     have q60 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                     have q61 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                       (⟨0, 1, 0⟩) rfl
                     have q62 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q61 q51 q60
                     have q63 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q50 q62 q60
                     let q66 := q2 - Scale.R.val (g i)
                     have q67 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v H) q6 q66) (@Iff.refl _) (v _ hi)
                     let q69 := Tropic.Step.cost q5 s
                     let q70 := L * Scale.R.val (f i)
                     let q71 := max (Scale.R.val (g i) - q70) 0
                     have q72 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) 1 q6 13 rfl rfl
                     have q73 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q72)
                     have q77 := fun (q75 : Tropic.Good q5 false false q69) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q75)
                     have q79 := Tropic.Mag.ofUnit q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) (Scale.v H) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) q73
                     have q85 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) 0 q69 13 rfl rfl
                     have q86 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) 2 s 13 rfl rfl
                     have q90 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) 4 q12 13 rfl rfl
                     have q95 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q96 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q95 q47
                     have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (Scale.R.val (g i))) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (Scale.R.val (g i))) q96
                     have q99 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                       (⟨0, 1, 0⟩) rfl
                     have q100 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q99 q95 q60
                     have q101 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L
                       (nat_lit 1) q39)) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5))))
                     have q102 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                       (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q39)) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i))
                       (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
                     have q103 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q101 q102
                     have q104 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre
                       (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q39)) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El
                       (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))))
                     have q105 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q99 q103 q104
                     have q108 := @Iff.mp _ (¬Tropic.Cmp q5 s q6 q71) (@Iff.refl _) (h i)
                     have q112 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q71 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q113 := Tropic.Op.subRow q5 q71 (Scale.R.val (g i) - q70)
                     let q114 := @Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (f i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))
                     have q115 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q114
                     have q116 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) L _ _ _ 1 q115
                     have q117 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
                     have q118 := Tropic.X.NF.mul q5 L (Scale.R.val (f i)) q70 q43 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q114) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
                       (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q114)) rfl (Tropic.X.NF.atom q5 L) (Tropic.X.NF.atom q5 (Scale.R.val (f i))) q117
                     have q119 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q114) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q120 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val
                       (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q121 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q119 q120
                     have q122 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 (Scale.R.val (g i)) q70) (Tropic.X.NF.atom q5 (Scale.R.val (g i))) q118 q121
                     have q123 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L (nat_lit 1) q114) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q124 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q123 q95 q60
                     have q125 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q71 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q126 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q124 q125
                     have q127 := Tropic.X.NF.sub _ _ _ _ _ _ _ q113 (Tropic.X.NF.atom q5 q71) q122 q126
                     have q128 := Tropic.X.D.good _ true q12 false _ _ q127 (Tropic.Op.maxX q5 (Scale.R.val (g i) - q70) q16)
                     have q129 := Tropic.Op.subRow q5 (ieval a i) (Scale.R.val (f i))
                     have q130 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q131 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39)
                     have q132 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q130 q131
                     have q133 := Tropic.X.NF.sub _ _ _ _ _ _ _ q129 (Tropic.X.NF.atom q5 (ieval a i)) (Tropic.X.NF.atom q5 (Scale.R.val (f i))) q132
                     have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q116 rfl
                     have q135 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) L
                       (nat_lit 1) q114)) q44
                     have q136 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q134 q42 q135
                     have q137 := Tropic.X.NF.mul q5 L q7 q13 q43 (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q114) (@Cash.Proof.leaf (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q39)) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) L (nat_lit 1) q114)) q44) (@Eq.refl (Obj.El (fixed ℝ)) q13) (Tropic.X.NF.atom q5 L) q133 q136
                     have q138 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val
                       (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) q44
                     have q139 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q44 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                       (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
                     have q140 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q123 q138 q139
                     have q141 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q44 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                       (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)
                       (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q71 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q142 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q140 q141
                     have q144 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q71 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q145 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q44 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩)
                       (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))))
                     have q146 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q144 q145
                     have q148 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q46 q148 q60
                     have q150 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1)
                       (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))
                     have q151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q149 q150
                     have q152 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))
                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q164 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q73
                     have q165 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))))) 13 rfl rfl
                     have q184 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) 3 q7 13 rfl rfl
                     have q185 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q69) fun h => q6) (Tropic.fork q5 2 (fun h => s) fun h => q7)) (Tropic.fork q5 5 (Tropic.fork q5 4
                       (fun h => q12) fun h => L) (Tropic.fork q5 6 (fun h => q13) (Tropic.fork q5 7 (fun h => q66) fun h => q71))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                       (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
                     have q187 := fun (q1 : ¬AlmostLE s q2 q3) => have q19 := (fun (q18 : ¬Tropic.Cmp q5 s q6 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q37 := (fun (q14 : ¬Tropic.Cmp q5 q15 q12 q17) =>
                       have q35 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q34 q14) (Tropic.X.NF.atom q5 q12) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q32 q35 :) :);
                       have q38 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q32 :); have q58 := (fun (q56 : ¬Tropic.Good q5 false false (Tropic.Op.sub q5 q12 q11)) => Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q37) q38 (Tropic.Op.maxComp q5 q11 q16 q56) :); have q59 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q58) :); have q64 := (Tropic.X.D.negate _ _ _ _ _
                       (Tropic.X.D.good _ _ q12 _ _ _ q55 q59) q63 :); have q94 := (fun (q65 : Tropic.Promo q5 true q12 q66) => have q68 := (Tropic.Step.cmp_link _ q15 _ _ (Tropic.Step.promo_cmp _ _ _ _ q65) q38 :); have q84 := (fun
                       (q74 : Tropic.Cmp q5 q15 q69 q6) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q69 13 rfl rfl) _ _ q72 q74 q77 (Tropic.Mag.twoMark q5 (Scale.v H)) :);
                       have q80 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q69 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q79 _ q78) (@Tropic.checked q5 _ _ 13 rfl rfl) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _
                       (@Tropic.spot_intro q5 _ 4 q12 13 rfl rfl) (Classical.byContradiction q19) q32 q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.weak q5 _ _ q15 q12 _ (@Tropic.spot_intro q5 _ 4 q12 13 rfl rfl) q66 _
                       (@Tropic.spot_intro q5 _ 7 q66 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q38 (Tropic.Mag.twoMark q5 (Scale.v H))) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 7 q66 13 rfl rfl) _ _ q72 q67 q68 _ q82 (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :) :); have q87 := (Tropic.Mag.weak _ _ _ q15 _ _ q85 _ _ q86
                       (Tropic.Step.cost_ub _ _ q84) q77 (Tropic.Mag.twoMark q5 (Scale.v H)) :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.weak q5 _ _ _ s _ q86 q6 _ q72 n (@Tropic.Step.cmp_link q5 q15 q69 s
                       (Tropic.Step.cost_ub _ _ q84) q77) (@Tropic.Mag.rootMark q5 _)) :); have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q79 _ q88)
                       (@Tropic.checked q5 _ _ 13 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ q90 (Classical.byContradiction q19) q32 q89 :); have q92 := (Tropic.Mag.plus _ _ _ _ q91 _
                       (@Tropic.Mag.weak q5 _ _ q15 q12 _ q90 q66 _ (@Tropic.spot_intro q5 _ 7 q66 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) q38 (Tropic.Mag.twoMark q5 (Scale.v H))) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                       (@Tropic.spot_intro q5 _ 7 q66 13 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 1 q6 13 rfl rfl) q67 q68 _ q92 (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :);
                       have q98 := (Tropic.X.D.lack q5 q12 true q66 (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
                       (Tropic.X.NF.setup q5) (Scale.R.val (g i)) (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5))))) q97 q94 :); have q106 := (Tropic.X.D.plus _ _ _ _ _ _ q64
                       (Tropic.X.D.negate _ _ _ _ _ q98 q100) q105 :); have q110 := (fun (q107 : Tropic.Cmp q5 q15 q12 q71) => have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 8 q71 13 rfl rfl) _ _ q72 q108
                       (Tropic.Step.cmp_link _ _ _ _ q107 q38) _ (@Tropic.Mag.plus q5 _ s _ (@Tropic.Mag.weak q5 _ s s q6 _ q72 q12 _ q90 (Classical.byContradiction q19) q32 (@Tropic.Mag.rootMark q5 s)) _
                       (@Tropic.Mag.weak q5 _ s q15 q12 _ q90 q71 _ (@Tropic.spot_intro q5 _ 8 q71 13 rfl rfl) q107 q38 (@Tropic.Mag.twoMark q5 s))) (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :) :);
                       have q111 := (Tropic.X.D.small q5 true q12 true q71 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q71 (nat_lit 1) (@Cash.Proof.eps
                       (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q71) q110 :); have q158 := (fun (q10 : ¬Tropic.Promo q5 false q12 q13) => have q143 := (Tropic.X.D.plus _ _ _ _ _ _ q128
                       (Tropic.X.D.lack _ _ _ _ _ q137 q10) q142 :); have q147 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q111 q112) q143 q146 :); have q153 := (Tropic.X.D.doneNeg _ _ _ _ _
                       (Tropic.X.D.plus _ _ _ _ _ _ q106 q147 q151) (Tropic.X.NF.atom q5 q12) q152 :); have q154 := (Tropic.X.D.good _ _ q17 _ _ (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                       (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5) q12 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q12) q153 :); have q155 := (Tropic.X.D.doneNeg _ _ _ _ _
                       (Tropic.X.D.negate _ _ _ _ _ q154 q61) q34 q152 :); have q156 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q5 q11 q16) q155 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q38 q156 :) :);
                       have q159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158) :); have q161 := (fun (q9 : Tropic.Good q5 false false q7) => Tropic.Step.cmp_link _ q15 _ _ q159 q38
                       (Tropic.Step.prod_right q5 L q7 q13 rfl q9) :); have q171 := (fun (q169 : Tropic.Good q5 false false L) => Tropic.Step.cmp_link _ q15 _ _ q159 q38 (Tropic.Step.prod_left q5 L q7 q13 rfl q169) :);
                       have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofMul q5 _ L _ (@Tropic.spot_intro q5 _ 5 L 13 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 3 q7 13 rfl rfl) q13 _
                       (@Tropic.spot_intro q5 _ 6 q13 13 (@Eq.refl (Obj.El (fixed ℝ)) q13) rfl) (@Eq.refl (Obj.El (fixed ℝ)) q13) (@Tropic.Step.cmp_link q5 q15 q12 q13 q159 q38))) _ (@Tropic.Mag.weak q5 _ _ q15 q12 _ q90 q13 _
                       (@Tropic.spot_intro q5 _ 6 q13 13 (@Eq.refl (Obj.El (fixed ℝ)) q13) rfl) q159 q38 (Tropic.Mag.twoMark q5 (Scale.v G))) :); have q176 := (fun (q162 : Tropic.Cmp q5 q15 q69 q6) =>
                       have q163 := (Tropic.Mag.weak _ _ _ _ _ _ q85 _ _ q72 q162 q77 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q166 := (Tropic.Mag.forceMark _ _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q164 _ q163) q165 :);
                       have q167 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ q90 (Classical.byContradiction q19) q32 q166 :); have q168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ q73) _ q167 :);
                       have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 L 13 rfl rfl) _ _ q72 k q171 q166 :); have q174 := (Tropic.Mag.plus _ _ _ _ q168 _ (Tropic.Mag.plus _ _ _ _ q172 _ q173) :);
                       have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q7 13 rfl rfl) _ _ q72 q8 q161 _ q174 (@Tropic.checked q5 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q175 :) :);
                       have q177 := (Tropic.Mag.weak _ _ _ q15 _ _ q85 _ _ q86 (Tropic.Step.cost_ub _ _ q176) q77 (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _
                       (@Tropic.Mag.weak q5 _ _ _ s _ q86 q6 _ q72 m (@Tropic.Step.cmp_link q5 q15 q69 s (Tropic.Step.cost_ub _ _ q176) q77) (@Tropic.Mag.rootMark q5 _)) :); have q179 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.ofUnit q5 _ _ _ q73) _ q178 :); have q180 := (Tropic.Mag.forceMark _ _ _ _ _ q85 _ q179 (@Tropic.checked q5 _ _ 13 rfl rfl) :); have q181 := (Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ q90
                       (Classical.byContradiction q19) q32 q180 :); have q182 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ q73) _ q181 :); have q183 := (Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.plus q5 _ _ _
                       (@Tropic.Mag.weak q5 _ _ s L _ (@Tropic.spot_intro q5 _ 5 L 13 rfl rfl) q6 _ q72 k q171 q180) _ q173) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ q184 _ _ q72 q8 q161 _ q183 q185 :);
                       (Tropic.Mag.finish _ _ q186 :)
                     exact Classical.byContradiction q187))
  rw [heval_mul μ L (by exact fun I_1 => legal_ieval_const a I_1)] at r
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Scale.R.val (reval μ g)
   let q3 := Scale.R.val (reval μ f)
   let q4 := L * q3
   have q6 := fun (q5 : Probe) => @legal_ieval_const I (fixed ℝ) a q5
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q10 := heval μ (ieval a)
   let q11 := q10 - q3
   have q12 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v G) q9 q11) (@Iff.refl _) (@reval_approx_on _ _ _ qi1 qi2 _ _ q6 u)
   let q15 := q2 - q4
   let q16 := max q15 0
   let q17 := Tropic.Op.mul q8 L q11
   let q19 := Tropic.Step.two q8
   let q20 := Tropic.Op.sub q8 q16 (Tropic.Step.zero q8)
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q26 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
   have q27 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q26 rfl
   have q28 := Tropic.X.NF.scale q8 q9 2 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)
     (⟨2, 0, 0⟩) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) 0 2 1 0 rfl (Tropic.Op.castRow q8 2) (Tropic.X.NF.one q8) q27
   have q31 := fun (q23 : ¬Tropic.Cmp q8 q19 2 q9) => have q25 := (Tropic.X.D.small _ false _ false q9 _ (Tropic.X.NF.one q8) q23 :); have q29 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q25 q27) q28 :);
     (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q29) :)
   have q34 := fun (q32 : Tropic.Good q8 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q8 2) (Tropic.Step.of_zero _ _ true q32)
   have q35 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q31) q34
   have q36 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q8)
   have q37 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q38 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)) _ (Tropic.Op.subRow q8 q16 (Tropic.Step.zero q8)) (Tropic.X.NF.atom q8 q16) q36 q37
   let q43 := @Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
   let q44 := @Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q3 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
   have q45 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q44
   have q46 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q45
   have q47 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Tropic.X.NF.mul q8 L q3 q4 q43 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) q44) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) L (nat_lit 1) q44)) (@Eq.refl (Obj.El (fixed ℝ)) q4) (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q3) q47
   have q49 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q50 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q51 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q49 q50
   have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q2 q4) (Tropic.X.NF.atom q8 q2) q48 q51
   have q53 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q54 q37
   have q56 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q53 q55 q56
   have q58 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q16 q15) (Tropic.X.NF.atom q8 q16) q52 q57
   have q64 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.z (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))
   have q65 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q65 q54 q64
   have q67 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q53 q66 q64
   let q70 := heval μ (ieval b)
   let q71 := L * q10
   let q72 := max (q70 - q71) 0
   let q73 := Tropic.Step.cost q8 s
   let q74 := q70 - q2
   have q75 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 7 q72 13 rfl rfl
   have q76 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 1 q9 13 rfl rfl
   have q77 := @Iff.mp _ (¬Tropic.Cmp q8 s q9 q72) (@Iff.refl _) r
   have q79 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 4)))))) 13 rfl rfl
   have q83 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1) (@Cash.Proof.eps (Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q8))))
   let q86 := @Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
   let q87 := @Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1)
     (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q88 := @Cash.Proof.epsL (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))
   have q89 := @Cash.Proof.preL _ (Tropic.X.NF.setup q8) L _ _ _ 1 q88
   have q90 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Tropic.X.NF.mul q8 L q10 q71 q43 q86 q87 (@Eq.refl (Obj.El (fixed ℝ)) q71) (Tropic.X.NF.atom q8 L) (Tropic.X.NF.atom q8 q10) q90
   have q92 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q92 q93
   have q95 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q70 q71) (Tropic.X.NF.atom q8 q70) q91 q94
   have q96 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q98 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q96 q97 q64
   have q99 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q100 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q98 q99
   have q101 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q72 (q70 - q71)) (Tropic.X.NF.atom q8 q72) q95 q100
   have q102 := Tropic.X.D.good _ true q16 false _ _ q101 (@Tropic.Op.maxX q8 _ _)
   have q105 := fun (q104 : Probe) => @legal_ieval_const I (fixed ℝ) b q104
   have q106 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v H) q9 q74) (@Iff.refl _) (@reval_approx_on _ _ _ qi1 qi3 _ _ q105 v)
   have q111 := fun (q109 : Tropic.Good q8 false false q73) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q109)
   have q119 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 0 q73 13 rfl rfl
   have q120 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 2 s 13 rfl rfl
   have q129 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q53 q129
   have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q70 q2) (Tropic.X.NF.atom q8 q70) (Tropic.X.NF.atom q8 q2) q130
   have q133 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q134 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q86
   have q135 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q133 q134
   have q136 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q8 q10 q3) (Tropic.X.NF.atom q8 q10) (Tropic.X.NF.atom q8 q3) q135
   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q8) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q46 rfl
   have q138 := @Cash.Proof.ajs (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q87 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44))
   have q139 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ q90 q137 q138
   have q140 := Tropic.X.NF.mul q8 L q11 q17 q43 (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q86 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) q44)) (@Cash.Proof.node (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44)) q87) (@Eq.refl (Obj.El (fixed ℝ)) q17)
     (Tropic.X.NF.atom q8 L) q136 q139
   have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q49 q97 q64
   have q143 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) q44))
   have q144 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))))
   have q145 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L
     (nat_lit 1) q44))) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q70 (nat_lit 1)
     (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L (nat_lit 1) (@Cash.Proof.pre (Obj.El
     (fixed ℝ)) (Tropic.X.NF.setup q8) q10 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))))
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q143 q144 q145
   have q147 := @Cash.Proof.aj (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) L
     (nat_lit 1) q44))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q148 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q100 q147
   have q150 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := @Cash.Proof.azr (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q152 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q8) _ _ _ _ _ q49 q151
   have q153 := @Cash.Proof.azl (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))
   have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q150 q152 q153
   have q155 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q8) _ _ _ _ _ _ _ q154 q155 q151
   have q157 := @Cash.Proof.cLeaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q168 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q76))
   have q177 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 5 L 13 rfl rfl
   have q178 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 3 q11 13 rfl rfl
   have q179 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) 6 q17 13 rfl rfl
   have q193 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16)
     fun h => L) (Tropic.fork q8 6 (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))))) 13 rfl rfl
   have q195 := fun (q1 : ¬AlmostLE s q2 q4) => have q22 := (fun (q21 : ¬Tropic.Cmp q8 s q9 q16) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q41 := (fun (q18 : ¬Tropic.Cmp q8 q19 q16 q20) => have q39 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.small _ false _ false _ _ q38 q18) (Tropic.X.NF.atom q8 q16) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q35 q39 :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q35 :);
     have q62 := (fun (q59 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q15)) => have q60 := (Tropic.Op.maxComp q8 q15 (Tropic.Step.zero q8) q59 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q42 q60 :) :);
     have q63 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q62) :); have q68 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q58 q63) q67 :); have q81 := (fun (q69 : Tropic.Cmp q8 q19 q16 q72) =>
     have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 _ s s q9 _ q76 q16 _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) (Classical.byContradiction q22) q35 (@Tropic.Mag.rootMark q8 s)) _ (@Tropic.Mag.weak q8 _ s q19 q16 _
     (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) q72 _ q75 q69 q42 (@Tropic.Mag.twoMark q8 s)) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ q75 _ _ q76 q77 (Tropic.Step.cmp_link _ _ _ _ q69 q42) _ q78 q79 :);
     (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.X.D.small q8 true q16 true q72 (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q72 (nat_lit 1)
     (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Tropic.X.NF.atom q8 _) q81 :); have q85 := (Tropic.X.D.plus _ _ _ _ _ _ q68 (Tropic.X.D.negate _ _ _ _ _ q82 q83) q84 :); have q128 := (fun
     (q103 : Tropic.Promo q8 false q16 q74) => have q107 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q103) q42 :); have q118 := (fun (q108 : Tropic.Cmp q8 q19 q73 q9) => have q112 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 0 q73 13 rfl rfl) _ _ q76 q108 q111 (Tropic.Mag.twoMark q8 (Scale.v H)) :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _
     (@Tropic.Mag.ofOne q8 _ _ q76))) _ q112 :); have q114 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q73 13 rfl rfl) _ q113 (@Tropic.checked q8 _ _ 13 rfl rfl) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _
     (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) (Classical.byContradiction q22) q35 q114 :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.weak q8 _ _ q19 q16 _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) q74 _
     (@Tropic.spot_intro q8 _ 8 q74 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q103) q42 (Tropic.Mag.twoMark q8 (Scale.v H))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 8 q74 13 rfl rfl) _ _ q76 q106 q107 _ q116 (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q121 := (Tropic.Mag.weak _ _ _ q19 _ _ q119 _ _ q120
     (Tropic.Step.cost_ub _ _ q118) q111 (Tropic.Mag.twoMark q8 (Scale.v H)) :); have q122 := (Tropic.Mag.plus _ _ _ _ q121 _ (@Tropic.Mag.weak q8 _ _ _ s _ q120 q9 _ q76 n (@Tropic.Step.cmp_link q8 q19 q73 s
     (Tropic.Step.cost_ub _ _ q118) q111) (@Tropic.Mag.rootMark q8 _)) :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q76))) _ q122 :);
     have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q73 13 rfl rfl) _ q123 (@Tropic.checked q8 _ _ 13 rfl rfl) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl)
     (Classical.byContradiction q22) q35 q124 :); have q126 := (Tropic.Mag.plus _ _ _ _ q125 _ (@Tropic.Mag.weak q8 _ _ q19 q16 _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) q74 _ (@Tropic.spot_intro q8 _ 8 q74 13 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q103) q42 (Tropic.Mag.twoMark q8 (Scale.v H))) :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 8 q74 13 rfl rfl) _ _ q76 q106 q107 _ q126 (@Tropic.checked q8 _ _ 13 rfl rfl) :);
     (Tropic.Mag.finish _ _ q127 :) :); have q132 := (Tropic.X.D.lack q8 q16 false q74 (@Cash.Proof.node (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨0, 1, 0⟩) (@Cash.Proof.pre
     (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q2 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ))
     (Tropic.X.NF.setup q8) q70 (nat_lit 1) (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8))))) q131 q128 :); have q163 := (fun (q14 : ¬Tropic.Promo q8 true q16 q17) => have q142 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q140 q14) q141 :); have q149 := (Tropic.X.D.plus _ _ _ _ _ _ q102 (Tropic.X.D.plus _ _ _ _ _ _ q132 q142 q146) q148 :); have q158 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q85 q149 q156)
     (Tropic.X.NF.atom q8 q16) q157 :); have q159 := (Tropic.X.D.good _ _ q20 _ _ (@Cash.Proof.leaf (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8) q16 (nat_lit 1)
     (@Cash.Proof.eps (Obj.El (fixed ℝ)) (Tropic.X.NF.setup q8)))) (Tropic.X.NF.atom q8 q16) q158 :); have q160 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q159 q65) q38 q157 :); have q161 := (Tropic.Step.sign_zero _ q20
     (Tropic.Op.maxY q8 q15 (Tropic.Step.zero q8)) q160 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q41) q42 q161 :) :); have q164 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163) :); have q166 := (fun
     (q13 : Tropic.Good q8 false false q11) => Tropic.Step.cmp_link _ q19 _ _ q164 q42 (Tropic.Step.prod_right q8 L q11 q17 rfl q13) :); have q175 := (fun (q173 : Tropic.Good q8 false false L) => Tropic.Step.cmp_link _ q19 _ _ q164 q42
     (Tropic.Step.prod_left q8 L q11 q17 rfl q173) :); have q180 := (Tropic.Mag.ofMul _ _ _ _ q177 _ _ q178 _ _ q179 (@Eq.refl (Obj.El (fixed ℝ)) q17) (Tropic.Step.cmp_link _ q19 _ _ q164 q42) :); have q181 := (Tropic.Mag.weak _ _ _ q19 _ _
     (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) _ _ q179 q164 q42 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q182 := (Tropic.Mag.ofUnit q8
     ({ base := 13, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q73) fun h => q9) (Tropic.fork q8 2 (fun h => s) fun h => q11)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q16) fun h => L) (Tropic.fork q8 6
     (fun h => q17) (Tropic.fork q8 7 (fun h => q72) fun h => q74))) }) (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 13 6)))) q180 :); have q185 := (fun (q167 : Tropic.Cmp q8 q19 q73 q9) => have q169 := (Tropic.Mag.weak _ _ _ _ _ _ q119 _ _ q76 q167 q111 (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q170 := (Tropic.Mag.forceMark _ _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q168 _ q169) (@Tropic.checked q8 _ _ 13 rfl rfl) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl)
     (Classical.byContradiction q22) q35 q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q76))) _ q171 :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 5 L 13 rfl rfl) _ _ q76 k q175 q170 :); have q183 := (Tropic.Mag.plus _ _ _ _ q176 _ (Tropic.Mag.plus _ _ _ _ q182 _ q181) :); have q184 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 _ 3 q11 13 rfl rfl) _ _ q76 q12 q166 _ (Tropic.Mag.plus _ _ _ _ q172 _ q183) (@Tropic.checked q8 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q184 :) :); have q186 := (Tropic.Mag.weak _ _ _ q19 _ _ q119 _ _ q120
     (Tropic.Step.cost_ub _ _ q185) q111 (Tropic.Mag.twoMark q8 (Scale.v G)) :); have q187 := (Tropic.Mag.plus _ _ _ _ q186 _ (@Tropic.Mag.weak q8 _ _ _ s _ q120 q9 _ q76 m (@Tropic.Step.cmp_link q8 q19 q73 s
     (Tropic.Step.cost_ub _ _ q185) q111) (@Tropic.Mag.rootMark q8 _)) :); have q188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q76))) _ q187 :);
     have q189 := (Tropic.Mag.forceMark _ _ _ _ _ q119 _ q188 (@Tropic.checked q8 _ _ 13 rfl rfl) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ q76 _ _ (@Tropic.spot_intro q8 _ 4 q16 13 rfl rfl) (Classical.byContradiction q22) q35 q189 :);
     have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.negUnit q8 _ _ (@Tropic.Mag.ofOne q8 _ _ q76))) _ q190 :); have q192 := (Tropic.Mag.plus _ _ _ _ q191 _ (@Tropic.Mag.plus q8 _ _ _
     (@Tropic.Mag.weak q8 _ _ s L _ q177 q9 _ q76 k q175 q189) _ (Tropic.Mag.plus _ _ _ _ q182 _ q181)) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ q178 _ _ q76 q12 q166 _ q192 q193 :); (Tropic.Mag.finish _ _ q194 :)
   exact Classical.byContradiction q195)

theorem reval_imp (hf : Legal f) (hg : Legal g)
    (hm : mass μ ≼ₐ[s] 1) (m : G.Mod s) (n : H.Mod s)
    (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ g i) (b : ∀ i, (g i).val ≼ₐ[s] 1)
    (h : ∀ i, (f i).val ≺ₐ[s] 1 → (g i).val ≺ₐ[s] 1)
    (tiny : (reval μ f).val ≺ₐ[s] 1) :
    (reval μ g).val ≺ₐ[s] 1 := by
  obtain ⟨x,u⟩ := hf.approxRes_on μ
  obtain ⟨y,v⟩ := hg.approxRes_on μ
  let a i := max (x i) 0
  have la : Legal a := by unfold a; exact fun I_1 => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Plot.app (legal_ieval_const x J) ‹Plot x_1›)) (legal_auto 0 J))
  have pos i : 0 ≤ a i := le_max_right ..
  have near i (hi : i ∈ supp μ) : a i =ₐ[G.v] (f i).val := by
    unfold a; (set_option backward.isDefEq.respectTransparency false in
               let qq2 := max (ieval x i) 0
               have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
               let qq5 := Tropic.Step.one qq4
               let qq6 := ieval x i - Scale.R.val (f i)
               have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v G) qq5 qq6) (@Iff.refl _) (u _ hi)
               let qq9 := Tropic.Op.sub qq4 qq2 (ieval x i)
               let qq10 := qq2 - Scale.R.val (f i)
               let qq11 := Tropic.Step.zero qq4
               let qq12 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) (Scale.R.val (f i))
               let qq13 : (Tropic.Basis qq4) := { base := 17, env := Tropic.fork qq4 4 (Tropic.fork qq4 1 (Tropic.fork qq4 0 (fun h => qq6) fun h => qq5) (Tropic.fork qq4 2 (fun h => qq10) (Tropic.fork qq4 3 (fun h => qq9) fun h =>
                                                    ieval x i))) (Tropic.fork qq4 6 (Tropic.fork qq4 5 (fun h => qq2) fun h => Tropic.Op.sub qq4 qq2 qq11) (Tropic.fork qq4 7 (fun h => qq11) (Tropic.fork qq4 8 (fun h => Scale.R.val (f i))
                 fun h => qq12))) }
               have qq14 := Tropic.spot_intro qq4 qq13 4 (ieval x i) 17 rfl rfl
               have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq13 3 qq9 17 rfl rfl) _ _ qq14 _ _ (Tropic.spot_intro qq4 qq13 5 qq2 17 rfl rfl) (Tropic.Op.subRow qq4 qq2 (ieval x i))
               have qq16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq4 qq13 6 _ 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq13 7 qq11 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq13 5 qq2 17 rfl rfl) (Tropic.Op.subRow qq4 qq2 qq11)
               have qq17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq15) _ qq16
               have qq18 := Tropic.spot_intro qq4 qq13 8 (Scale.R.val (f i)) 17 rfl rfl
               have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq13 9 qq12 17 rfl rfl) _ _ qq18 _ _ (Tropic.spot_intro qq4 qq13 7 qq11 17 rfl rfl) (Tropic.Op.subRow qq4 qq11 (Scale.R.val (f i)))
               have qq20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq4 qq13 _ (@Tropic.Lin.radd qq4 qq13 qq6 _ (@Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) _ _ (@Tropic.spot_intro qq4 qq13 8 _ 17 rfl rfl) _ _ qq14
                 (@Tropic.Op.subRow qq4 _ _))) _ qq19
               have qq21 := Tropic.Lin.ofZero _ _ true qq9 _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq20)
               let qq23 := Tropic.Step.two qq4
               have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) _ _ qq18 _ _ (Tropic.spot_intro qq4 qq13 5 qq2 17 rfl rfl) (Tropic.Op.subRow qq4 qq2 (Scale.R.val (f i)))
               have qq25 := Tropic.Lin.rzPlus _ _ _ qq24 _ (@Tropic.Lin.rzNeg qq4 qq13 _ (@Tropic.Lin.radd qq4 qq13 qq6 _ (@Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) _ _ qq18 _ _ qq14 (@Tropic.Op.subRow qq4 _ _)))
               have qq26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq15) _ qq25
               have qq46 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) qq11)
               have qq47 := Tropic.Lin.ofGood _ _ _ qq12 _ _ _ (Tropic.spot_intro qq4 qq13 7 qq11 17 rfl rfl) qq46
               have qq48 := @Iff.mp _ (Tropic.Good qq4 true false (Scale.R.val (f i))) (@RTrop.le G 0 (f i)) (p i)
               have qq49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) qq47 (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Lin.ofGood _ _ _ qq12 _ _ _ qq18 qq48)
               have qq50 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq13 _ qq12 _ (@Tropic.Lin.rzNeg qq4 qq13 _ qq19)) _ qq49
               have qq52 := fun (qq45 : ¬Tropic.Good qq4 true true qq12) => Tropic.Lin.finish qq4 qq13 true qq12 true (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.spot_intro qq4 qq13 9 qq12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 17 7))) (Tropic.Pack.spot (Nat.pow 17 8)))) qq50 0 (@Tropic.checked qq4 qq13 _ 17 rfl rfl) qq45
               have qq54 := fun (qq44 : Tropic.Promo qq4 true qq9 qq12) => Tropic.Step.promo_sign _ _ _ _ qq44 (Classical.byContradiction qq52)
               have qq55 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq13 9 qq12 17 rfl rfl) qq54
               have qq66 := Tropic.checked qq4 qq13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
               have qq68 := fun (qq1 : ¬AlmostEq (Scale.v G) qq2 (Scale.R.val (f i))) => have qq30 := (fun (qq29 : ¬Tropic.Cmp qq4 (Scale.v G) qq5 qq10) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq29) :); have qq31 := (Tropic.Step.cmp_link _ _ _ _
                 (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq33 := (fun (qq28 : Tropic.Cmp qq4 qq23 qq10 qq6) => have qq32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) _ _
                 (Tropic.spot_intro qq4 qq13 1 qq5 17 rfl rfl) qq7 (Tropic.Step.cmp_link _ _ _ _ qq28 qq31) _ (@Tropic.Mag.plus qq4 qq13 _ _ (@Tropic.Mag.weak qq4 qq13 _ _ qq5 _ (Tropic.spot_intro qq4 qq13 1 qq5 17 rfl rfl) qq10 _
                 (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq7) (@Tropic.Mag.rootMark qq4 _)) _ (@Tropic.Mag.weak qq4 qq13 _ qq23 qq10 _
                 (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) qq6 _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) qq28 qq31 (@Tropic.Mag.twoMark qq4 _))) (@Tropic.checked qq4 qq13 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ qq32 :) :);
                 have qq34 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) qq33 :); have qq38 := (fun (qq22 : ¬Tropic.Cmp qq4 qq23 qq10 qq9) =>
                 have qq27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq13 3 qq9 17 rfl rfl) qq22 :); have qq35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) qq27 (Tropic.Pack.spot
                 (Nat.pow 17 0)) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false qq10 _ qq26) _ qq35 :); (Tropic.Lin.finish qq4 qq13 false qq10 false (Tropic.Pack.spot (Nat.pow 17 2))
                 (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0)))) qq36 0 (@Tropic.checked qq4 qq13 _ 17 rfl rfl) qq31 :) :); have qq39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 :);
                 have qq40 := (Tropic.Step.of_zero _ (Tropic.Op.sub qq4 qq2 qq11) true (Tropic.Op.maxComp qq4 (ieval x i) qq11 qq39) :); have qq41 := (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ (@Tropic.spot_intro qq4 qq13 6 _ 17 rfl rfl) qq40 :);
                 have qq42 := (Tropic.Lin.plus _ _ _ _ _ qq21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) qq41 :); have qq60 := (fun (qq57 : Tropic.Good qq4 true true qq9) => have qq58 := (Tropic.Step.sign_zero _ qq9
                 (Tropic.Op.maxX qq4 (ieval x i) qq11) qq57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq31 qq58 :) :); have qq62 := (fun (qq8 : ¬Tropic.Promo qq4 false qq9 qq6) =>
                 have qq43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) qq8 :); have qq56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) qq43 (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 17 9))) qq55 :); (Tropic.Lin.finish qq4 qq13 true qq9 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro qq4 _ 3 qq9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 8)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))
                 (Tropic.Lin.plus _ _ _ _ _ qq42 _ qq56) 0 (@Tropic.checked qq4 qq13 _ 17 rfl rfl) qq60 :) :); have qq63 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq62) :); have qq64 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro qq4 qq13 1 qq5 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) (Classical.byContradiction qq30) (Tropic.Step.cmp_z _ _ _ _ qq7) (Tropic.Mag.rootMark qq4 (Scale.v G)) :);
                 have qq65 := (Tropic.Mag.plus _ _ _ _ qq64 _ (@Tropic.Mag.plus qq4 qq13 _ _ (@Tropic.Mag.weak qq4 qq13 _ qq23 qq10 _ (Tropic.spot_intro qq4 qq13 2 qq10 17 rfl rfl) qq9 _ (Tropic.spot_intro qq4 qq13 3 qq9 17 rfl rfl)
                 (Classical.byContradiction qq38) qq31 (@Tropic.Mag.twoMark qq4 _)) _ (@Tropic.Mag.weak qq4 qq13 _ qq23 qq9 _ (Tropic.spot_intro qq4 qq13 3 qq9 17 rfl rfl) qq6 _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) qq63 qq39
                 (@Tropic.Mag.twoMark qq4 _))) :); have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq13 0 qq6 17 rfl rfl) _ _ (Tropic.spot_intro qq4 qq13 1 qq5 17 rfl rfl) qq7
                 (Tropic.Step.cmp_link _ qq23 _ _ qq63 qq39) _ qq65 qq66 :); (Tropic.Mag.finish _ _ qq67 :)
               exact Classical.byContradiction qq68)
  have t : heval μ a ≺ₐ[s] 1 := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _
     let qq2 := heval μ a
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Tropic.Step.two qq5
     have qq7 := Tropic.Op.subRow qq5 qq2 (Scale.R.val (reval μ f))
     let qq8 := Tropic.Step.cost qq5 s
     let qq9 := Tropic.Step.one qq5
     have qq10 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 3 (qq2 - Scale.R.val (reval μ f)) 7 rfl rfl
     have qq11 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 5 (Scale.R.val (reval μ f)) 7 rfl rfl
     have qq12 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 4 qq2 7 rfl rfl
     have qq13 := Tropic.Lin.radd _ _ _ _ qq10 _ _ qq11 _ _ qq12 qq7
     have qq14 := Tropic.Lin.ofZero _ _ false qq2 _ (Tropic.Lin.rzNeg _ _ _ qq13)
     have qq18 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq9 (qq2 - Scale.R.val (reval μ f))) (@Iff.refl _) (@reval_approx_on _ _ _ qqi1 qqi2 _ _ la near)
     have qq28 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 1 qq9 7 rfl rfl
     have qq29 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ qq28)
     have qq33 := fun (qq31 : Tropic.Good qq5 false false qq8) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq31)
     have qq35 := Tropic.Mag.ofUnit qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) (Scale.v G) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) qq29
     have qq41 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 0 qq8 7 rfl rfl
     have qq42 := Tropic.spot_intro qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) 2 s 7 rfl rfl
     have qq48 := Tropic.checked qq5 ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4
       (fun h => qq2) fun h => Scale.R.val (reval μ f))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4)))))) 7 rfl rfl
     have qq50 := fun (qq1 : ¬Much s qq2 1) => have qq17 := (fun (qq16 : ¬Tropic.Cmp qq5 s qq9 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq16) :); have qq19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq17)
       (Tropic.Step.cmp_z _ _ _ _ qq18) :); have qq21 := (fun (qq15 : Tropic.Cmp qq5 qq6 qq2 (Scale.R.val (reval μ f))) => have qq20 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ (@Tropic.spot_intro qq5 _ 1 qq9 7 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) tiny) (Tropic.Step.cmp_link _ _ _ _ qq15 qq19) _ (@Tropic.Mag.plus qq5 _ s _ (@Tropic.Mag.weak qq5 _ s s qq9 _ (@Tropic.spot_intro qq5 _ 1 qq9 7 rfl rfl) qq2 _ qq12 (Classical.byContradiction qq17)
       (Tropic.Step.cmp_z _ _ _ _ qq18) (@Tropic.Mag.rootMark qq5 s)) _ (@Tropic.Mag.weak qq5 _ s qq6 qq2 _ qq12 _ _ qq11 qq15 qq19 (@Tropic.Mag.twoMark qq5 s))) (@Tropic.checked qq5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq20 :) :);
       have qq22 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq11 qq21 :); have qq26 := (fun (qq3 : ¬Tropic.Cmp qq5 qq6 qq2 (qq2 - Scale.R.val (reval μ f))) => have qq23 := (Tropic.Lin.ofSmall _ _ false _ false _ _ qq10 qq3 :);
       have qq24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 5)) qq22 (Tropic.Pack.spot (Nat.pow 7 3)) qq23 :); (Tropic.Lin.finish qq5
       ({ base := 7, env := Tropic.fork qq5 2 (Tropic.fork qq5 0 (fun h => qq8) (Tropic.fork qq5 1 (fun h => qq9) fun h => s)) (Tropic.fork qq5 3 (fun h => qq2 - Scale.R.val (reval μ f)) (Tropic.fork qq5 4 (fun h => qq2) fun h =>
       Scale.R.val (reval μ f))) }) false qq2 false (Tropic.Pack.spot (Nat.pow 7 4)) (@Tropic.spot_intro qq5 _ 4 qq2 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
       (Tropic.Pack.spot (Nat.pow 7 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ qq14 _ qq24) 0
       (@Tropic.checked qq5 _ _ 7 rfl rfl) qq19 :) :); have qq27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq26) qq19 :); have qq40 := (fun (qq30 : Tropic.Cmp qq5 qq6 qq8 qq9) => have qq34 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro qq5 _ 0 qq8 7 rfl rfl) _ _ qq28 qq30 qq33 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq36 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq8 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq34)
       (@Tropic.checked qq5 _ _ 7 rfl rfl) :); have qq37 := (Tropic.Mag.weak _ _ _ _ _ _ qq28 _ _ qq12 (Classical.byContradiction qq17) (Tropic.Step.cmp_z _ _ _ _ qq18) qq36 :); have qq38 := (Tropic.Mag.plus _ _ _ _ qq37 _
       (@Tropic.Mag.weak qq5 _ _ qq6 qq2 _ qq12 _ _ qq10 (Classical.byContradiction qq26) qq19 (Tropic.Mag.twoMark qq5 (Scale.v G))) :); have qq39 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ qq28 qq18 qq27 _ qq38
       (@Tropic.checked qq5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ qq39 :) :); have qq43 := (Tropic.Mag.weak _ _ _ qq6 _ _ qq41 _ _ qq42 (Tropic.Step.cost_ub _ _ qq40) qq33 (Tropic.Mag.twoMark qq5 (Scale.v G)) :);
       have qq44 := (Tropic.Mag.plus _ _ _ _ qq43 _ (@Tropic.Mag.weak qq5 _ _ _ s _ qq42 qq9 _ qq28 m (@Tropic.Step.cmp_link qq5 qq6 qq8 s (Tropic.Step.cost_ub _ _ qq40) qq33) (@Tropic.Mag.rootMark qq5 _)) :);
       have qq45 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq5 _ 0 qq8 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq35 _ qq44) (@Tropic.checked qq5 _ _ 7 rfl rfl) :); have qq46 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro qq5 _ 1 qq9 7 rfl rfl) _ _ qq12 (Classical.byContradiction qq17) (Tropic.Step.cmp_z _ _ _ _ qq18) qq45 :); have qq47 := (Tropic.Mag.plus _ _ _ _ qq46 _ (@Tropic.Mag.weak qq5 _ _ qq6 qq2 _ qq12 _ _ qq10
       (Classical.byContradiction qq26) qq19 (Tropic.Mag.twoMark qq5 (Scale.v G))) :); have qq49 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq10 _ _ qq28 qq18 qq27 _ qq47 qq48 :); (Tropic.Mag.finish _ _ qq49 :)
     exact Classical.byContradiction qq50)
  obtain ⟨ε,ep,et⟩ := G.exists_tiny
  let c := (hsqrt (ε + |heval μ a|))⁻¹
  have cp : 0 ≤ c ∧ 1 ≺ₐ[s] c ∧ c * heval μ a ≺ₐ[s] 1 := by
    unfold c; (set_option backward.isDefEq.respectTransparency false in
               let qq2 := heval μ a
               let qq3 := ε + |qq2|
               let qq4 := hsqrt qq3
               let qq5 := qq4⁻¹
               let qq6 := qq5 * qq2
               have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let qq9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq8 }
               let qq10 := Tropic.Step.two qq9
               let qq11 := qq4 ^ 2
               let qq12 := Tropic.Step.one qq9
               let qq13 := Tropic.Op.neg qq9 qq2
               let qq14 := Tropic.Step.zero qq9
               let qq15 := Tropic.Op.sub qq9 |qq2| qq13
               let qq16 := Tropic.Op.sub qq9 (max qq3 0) qq3
               let qq17 := Tropic.Step.cost qq9 s
               let qq18 := Tropic.Op.sub qq9 |qq2| qq2
               let qq19 := Tropic.Op.sub qq9 (max qq3 0) qq14
               let qq20 : (Tropic.Basis qq9) := { base := 39, env := Tropic.fork qq9 8 (Tropic.fork qq9 3 (Tropic.fork qq9 1 (Tropic.fork qq9 0 (fun h => qq2) fun h => qq12) (Tropic.fork qq9 2 (fun h => qq4) fun h => qq5))
                                                    (Tropic.fork qq9 5 (Tropic.fork qq9 4 (fun h => qq11) fun h => qq13) (Tropic.fork qq9 6 (fun h => qq14) (Tropic.fork qq9 7 (fun h => qq15) fun h => |qq2|)))) (Tropic.fork qq9 13
                 (Tropic.fork qq9 10 (Tropic.fork qq9 9 (fun h => ε) fun h => qq3) (Tropic.fork qq9 11 (fun h => qq16) (Tropic.fork qq9 12 (fun h => max qq3 0) fun h => Tropic.Op.sub qq9 qq11 (max qq3 0)))) (Tropic.fork qq9 15
                 (Tropic.fork qq9 14 (fun h => qq17) fun h => s) (Tropic.fork qq9 16 (fun h => qq18) (Tropic.fork qq9 17 (fun h => qq6) fun h => qq19)))) }
               have qq21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq20 5 qq13 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) (Tropic.Op.negRow qq9 qq2)
               have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 5 qq13 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) (Tropic.Op.subRow qq9 (|qq2|) qq13)
               have qq23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq21) _ qq22
               have qq24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) rfl
               have qq25 := Tropic.Lin.rzPlus _ _ _ qq24 _ (@Tropic.Lin.rzPlus qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq16 _ (@Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq3 _ (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq3)) _ (@Tropic.Lin.radd qq9 qq20 _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) qq11 _
                 (@Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (@Tropic.Op.subRow qq9 qq11 _)))
               have qq26 := Tropic.Lin.ofZero _ _ true qq11 _ (Tropic.Lin.rzPlus _ _ _ qq23 _ qq25)
               have qq27 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) qq14)
               have qq28 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) qq27
               have qq34 := fun (qq32 : Tropic.Good qq9 false false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq9 true true ε) (Tropic.Op.ltNot qq9 qq14 ε) ep (Tropic.Step.of_zero qq9 ε true qq32)
               have qq35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl)
               have qq36 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq35)
               have qq39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq18 _ (@Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq2))) _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq22)
               have qq40 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq16 _ (@Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq3 _ (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq3))) 2
               have qq41 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) qq11 _
                 (@Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (@Tropic.Op.subRow qq9 qq11 _))) 2
               have qq42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes qq9 qq20 _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq24) 2) _ (Tropic.Lin.rzPlus _ _ _ qq40 _ qq41)
               have qq43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq21 _ qq39) _ qq42
               have qq44 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) qq14)
               have qq45 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) qq44
               have qq50 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) (Tropic.Op.maxX qq9 qq2 qq13)
               have qq51 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) (Tropic.Op.maxY qq9 qq2 qq13)
               have qq52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 16)) qq50 (Tropic.Pack.spot (Nat.pow 39 7)) qq51
               have qq53 := Tropic.Lin.ofGood _ _ true ε false _ _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) (Tropic.Op.maxX qq9 qq3 qq14)
               have qq54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) qq53 2
               have qq55 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub qq9 qq11 _) (@And.right _ _ (@trop_hsqrt qq3)))
               have qq56 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) qq55
               have qq57 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 13)) qq56 2
               have qq58 := Tropic.Lin.plus _ _ _ _ _ qq52 _ (Tropic.Lin.plus _ _ _ _ _ qq54 _ qq57)
               have qq60 := fun (qq38 : ¬Tropic.Cmp qq9 qq10 ε qq11) => have qq46 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq38 :); have qq47 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 4))) qq46 2 :); have qq48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 6)) qq45 _ qq47 :); have qq49 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true ε _ qq43) _ qq48 :);
                 (Tropic.Lin.finish qq9 qq20 true ε true (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                    (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
                    (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11))
                    (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot
                    (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) 2)))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 11)) 2) (Tropic.Pack.times (Tropic.Pack.spot
                    (Nat.pow 39 13)) 2)))) (Tropic.Lin.plus _ _ _ _ _ qq49 _ qq58) 1 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq9 qq14 ε) ep) :)
               have qq62 := fun (qq37 : Tropic.Good qq9 false false qq4) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq60) qq34 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq9 qq4 qq11 1 rfl) qq37)
               have qq63 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) rfl qq62
               have qq64 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ qq63) 2
               have qq65 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq36 3) _ qq64
               have qq67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq16 _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq3 _ (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq3))) _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (@Tropic.Op.subRow qq9 qq11 _)))
               have qq68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq24) _ qq67
               have qq69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq9 qq20 _ qq21 _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq22)) _ qq68
               have qq70 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) qq44
               have qq73 := fun (qq71 : ¬Tropic.Good qq9 true false ε) => @Iff.mp (0 < ε) (¬Tropic.Good qq9 true true ε) (Tropic.Op.ltNot qq9 qq14 ε) ep (Tropic.Step.sign_cover _ _ qq71)
               have qq74 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) (Classical.byContradiction qq73)
               have qq75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 6)) qq70 (Tropic.Pack.spot (Nat.pow 39 9)) qq74
               have qq76 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq2 _ qq69) _ qq75
               have qq78 := @Iff.mp _ (¬Tropic.Cmp qq9 (Scale.v G) qq12 ε) (Iff.refl (¬Grow (Scale.v G) 1 ε)) et
               have qq79 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ s _ qq35) 2
               have qq81 := Iff.mpr (Tropic.Step.inv_good qq9 qq4 qq5 rfl true false) (@And.left _ _ (@trop_hsqrt qq3))
               have qq86 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ qq63)) 2
               have qq99 := Tropic.Lin.ofGood _ _ true qq2 false _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) (Tropic.Op.maxY qq9 qq2 qq13)
               have qq101 := Tropic.Lin.ofGood _ _ true qq2 false _ _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) (Tropic.Op.maxX qq9 qq3 qq14)
               have qq102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) qq101 (Tropic.Pack.spot (Nat.pow 39 13)) (@Tropic.Lin.ofGood qq9 qq20 _ qq2 _ _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) qq55)
               have qq107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq18 _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq2))) _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq24)
               have qq108 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzPlus _ _ _ qq107 _ qq67)
               have qq110 := Tropic.Lin.ofGood _ _ true qq2 false _ _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) (Tropic.Op.maxX qq9 qq2 qq13)
               have qq111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 16)) qq110 _ qq102
               have qq122 := fun (qq120 : Tropic.Good qq9 false false qq5) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq60) qq34 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link qq9 qq4 qq11 1 rfl) (@Iff.mp _ _
                 (@Tropic.Step.inv_good qq9 qq4 qq5 rfl _ _) qq120))
               have qq128 := fun (qq126 : Tropic.Good qq9 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq126)
               have qq132 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq60) qq34
               have qq140 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq18 _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq2)) _ qq24) _ (@Tropic.Lin.rzPlus qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq16 _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq3 _
                 (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq3)) _ (@Tropic.Lin.radd qq9 qq20 _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (@Tropic.Op.subRow qq9 qq11 _)))
               have qq173 := Tropic.spot_intro qq9 qq20 12 (max qq3 0) 39 rfl rfl
               have qq174 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq20 18 qq19 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) _ _ qq173 (Tropic.Op.subRow qq9 (max qq3 0) qq14)
               have qq175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq16 _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq3 _ (Tropic.spot_intro qq9 qq20 10 qq3 39 rfl rfl) _ _
                 (@Tropic.spot_intro qq9 qq20 12 _ 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq3))) _ qq174
               have qq176 := Tropic.Lin.ofZero _ _ true ε _ (Tropic.Lin.rzPlus _ _ _ qq107 _ qq175)
               have qq177 := Tropic.Lin.ofGood _ _ _ ε _ _ _ (Tropic.spot_intro qq9 qq20 6 qq14 39 rfl rfl) qq27
               have qq182 := Tropic.Mag.ofUnit _ _ s _ (Tropic.Mag.negUnit _ _ _ qq35)
               have qq196 := Tropic.Lin.rzPlus _ _ _ qq21 _ (@Tropic.Lin.rzPlus qq9 qq20 _ (@Tropic.Lin.radd qq9 qq20 qq18 _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 8 (|qq2|) 39 rfl rfl) (@Tropic.Op.subRow qq9 _ qq2)) _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq22))
               have qq197 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq2 _ qq196) (Tropic.Pack.spot (Nat.pow 39 6)) qq70
               have qq208 := Tropic.Lin.ofZero _ _ true qq2 _ (@Tropic.Lin.rzPlus qq9 qq20 _ (@Tropic.Lin.rzPlus qq9 qq20 _ qq21 _ (@Tropic.Lin.rzNeg qq9 qq20 _ qq22)) _ (@Tropic.Lin.rzPlus qq9 qq20 _
                 (@Tropic.Lin.rzNeg qq9 qq20 _ qq24) _ qq175))
               have qq209 := Tropic.Lin.plus _ _ _ _ _ qq208 (Tropic.Pack.spot (Nat.pow 39 9)) qq74
               have qq219 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub qq9 qq11 _) (@And.right _ _ (@trop_hsqrt qq3)))
               have qq220 := Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (@Tropic.spot_intro qq9 qq20 13 _ 39 rfl rfl) qq219
               have qq226 := fun (qq223 : Tropic.Good qq9 true true qq11) => have qq224 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even qq9 qq4 qq11 1 rfl) qq223 :);
                 (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq60) qq34 qq224 :)
               have qq301 := Tropic.checked qq9 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot
                 (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) 1))) 39 rfl rfl
               have qq316 := @Iff.mp _ (¬Tropic.Cmp qq9 s qq12 qq2) (Iff.refl (¬Grow s 1 qq2)) t
               have qq317 := Tropic.checked qq9 qq20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 2)) 2) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))) 39 rfl rfl
               have qq319 := fun (qq1 : ¬(0 ≤ qq5 ∧ Much s 1 qq5 ∧ Much s qq6 1)) => have qq119 := (fun (qq66 : ¬Tropic.Cmp qq9 s qq5 qq12) => have qq83 := (fun (qq80 : ¬Tropic.Cmp qq9 s qq12 qq6) => have qq82 := (@And.intro (Much s 1 qq5)
                 (Much s qq6 1) (@Iff.mpr _ _ (@Iff.refl _) qq66) (@Iff.mpr _ _ (@Iff.refl _) qq80) :); (qq1 (@And.intro (0 ≤ qq5) _ qq81 qq82) :) :); have qq84 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq83)
                 (Tropic.Step.cmp_z _ _ _ _ qq78) :); have qq85 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) rfl qq84 :); have qq87 := (Tropic.Mag.ofUnit _ _ s _ qq85 :); have qq88 := (Tropic.Mag.plus _ _ _ _ qq79 _ (Tropic.Mag.plus _ _ _ _ qq86 _ qq87) :);
                 have qq89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) (Classical.byContradiction qq83) (Tropic.Step.cmp_z _ _ _ _ qq78)
                 (Tropic.Mag.rootMark qq9 s) :); have qq92 := (fun (qq90 : Tropic.Good qq9 false false qq2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq83) (Tropic.Step.cmp_z _ _ _ _ qq78)
                 (Tropic.Step.prod_right qq9 qq5 qq2 qq6 rfl qq90) :); have qq97 := (fun (qq77 : Tropic.Cmp qq9 qq10 qq2 qq11) => have qq93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq77 qq92 (Tropic.Mag.twoMark qq9 s) :); have qq94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _
                 (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62)) _ qq93 :); have qq95 := (Tropic.Mag.plus _ _ _ _ qq88 _ (Tropic.Mag.plus _ _ _ _ qq89 _ qq94) :);
                 have qq96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq66 (Tropic.Step.cmp_z _ _ _ _ qq78) _ qq95
                 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq96 :) :); have qq98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq97 :);
                 have qq100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) qq98 (Tropic.Pack.spot (Nat.pow 39 7)) qq99 :); have qq103 := (Tropic.Lin.plus _ _ _ _ _ qq76 _
                 (Tropic.Lin.plus _ _ _ _ _ qq100 _ qq102) :); have qq109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 9)) qq74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) qq98 :);
                 have qq112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq108 _ qq109) _ qq111 :); have qq114 := (fun (qq106 : ¬Tropic.Good qq9 true true qq2) => Tropic.Lin.finish qq9 qq20 true qq2 true (Tropic.Pack.spot
                 (Nat.pow 39 0)) (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
                 (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11))
                 (Tropic.Pack.spot (Nat.pow 39 13))))) qq112 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq106 :); have qq115 := (Tropic.Step.prod_sign qq9 qq5 qq2 qq6 rfl false true qq81 (Classical.byContradiction qq114) :);
                 have qq117 := (fun (qq104 : Tropic.Good qq9 true false qq2) => have qq105 := (Tropic.Step.prod_sign qq9 qq5 qq2 qq6 rfl false false qq81 qq104 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq83)
                 (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Step.sign_zero _ _ qq105 qq115) :) :); (Tropic.Lin.finish qq9 qq20 true qq2 false (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 13))))) qq103 0
                 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq117 :) :); have qq165 := (fun (qq141 : Tropic.Promo qq9 true qq11 qq2) => have qq143 := (Tropic.Step.cmp_link _ qq10 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq141) qq132 :);
                 have qq144 := (Tropic.Mag.weak _ _ _ qq10 _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq141) qq132 (Tropic.Mag.twoMark qq9 s) :);
                 have qq145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq144 :); have qq149 := (fun (qq142 : Tropic.Cmp qq9 s qq5 qq12) => have qq146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq9 qq20 s _
                 (@Tropic.Mag.weak qq9 qq20 s s qq5 _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq12 _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq142 qq122 (Tropic.Mag.rootMark qq9 s)) 2) _ qq145 :);
                 have qq147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus qq9 qq20 s _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (Tropic.Mag.negUnit _ _ _ qq35)) 3) _ (@Tropic.Mag.times qq9 qq20 s _
                 (@Tropic.Mag.ofUnit qq9 qq20 s _ qq63) 2)) _ qq146 :); have qq148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (@Iff.mp _ _
                 (@Iff.refl _) t) qq143 _ qq147 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq148 :) :); have qq150 := (Tropic.Mag.plus _ _ _ _ qq86 _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.ofMul qq9 qq20 qq5 _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq6 _ (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) rfl (@Tropic.Step.prod_nz qq9 qq5 qq2 qq6 rfl qq122 qq143))) :);
                 have qq153 := (fun (qq151 : ¬Tropic.Cmp qq9 s qq12 qq6) => have qq152 := (@And.intro (Much s 1 qq5) (Much s qq6 1) (@Iff.mpr _ _ (@Iff.refl _) qq149) (@Iff.mpr _ _ (@Iff.refl _) qq151) :); (qq1 (@And.intro
                 (0 ≤ qq5) _ qq81 qq152) :) :); have qq154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) (Classical.byContradiction qq153)
                 (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Mag.rootMark qq9 s) :); have qq160 := (fun (qq155 : ¬Tropic.Cmp qq9 qq10 qq2 qq11) => have qq156 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq155 :); have qq157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 9)) qq74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) qq156 :);
                 have qq158 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq108 _ qq157) _ qq111 :); (Tropic.Lin.finish qq9 qq20 true qq2 true (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl)
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 13))))) qq158 0
                 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ qq141) :) :); have qq161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (Classical.byContradiction qq160) qq143 (Tropic.Mag.twoMark qq9 s) :); have qq162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _
                 (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62)) _ qq161 :); have qq163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq79 _ qq150) _
                 (Tropic.Mag.plus _ _ _ _ qq154 _ qq162) :); have qq164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq149
                 (Tropic.Step.cmp_z _ _ _ _ qq78) _ qq163 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq164 :) :); have qq166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq165 :); have qq247 := (fun (qq178 : Tropic.Promo qq9 false ε qq2) => have qq181 := (Tropic.Step.cmp_link _ qq10 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq178) qq34 :);
                 have qq201 := (fun (qq195 : ¬Tropic.Cmp qq9 qq10 qq2 qq18) => have qq198 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq195 :); have qq199 := (Tropic.Lin.plus _ _ _ _
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) qq198 (Tropic.Pack.spot (Nat.pow 39 7)) qq99 :); (Tropic.Lin.finish qq9 qq20 true qq2 false (Tropic.Pack.spot (Nat.pow 39 0))
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))) (Tropic.Pack.spot (Nat.pow 39 6)))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Lin.plus _ _ _ _ _ qq197 _ qq199) 1 (@Tropic.checked qq9 qq20 _ 39 rfl rfl)
                 (Tropic.Step.promo_sign _ _ _ _ qq178) :) :); have qq202 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq201) qq181 :); have qq203 := (Tropic.Step.of_zero _ qq15 true (Tropic.Op.maxComp qq9 qq2 qq13 qq202) :);
                 have qq204 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) qq203 :); have qq214 := (fun (qq207 : ¬Tropic.Cmp qq9 qq10 qq2 qq19) => have qq210 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                 (Tropic.spot_intro qq9 qq20 18 qq19 39 rfl rfl) qq207 :); have qq211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) qq101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) qq210 :);
                 have qq212 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) qq99 _ qq211 :); (Tropic.Lin.finish qq9 qq20 true qq2 false (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl)
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))))) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))))) (Tropic.Lin.plus _ _ _ _ _ qq209 _ qq212) 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ qq178) :) :);
                 have qq216 := (fun (qq206 : ¬Tropic.Good qq9 false false qq16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq214) qq181 (Tropic.Op.maxComp qq9 qq3 qq14 qq206) :); have qq217 := (Tropic.Step.of_zero _ _ true
                 (Classical.byContradiction qq216) :); have qq218 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq217 :); have qq221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 11))) qq218 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) qq220 :); have qq230 := (Tropic.Mag.weak _ _ _ qq10 _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ qq178) qq34 (Tropic.Mag.twoMark qq9 s) :); have qq233 := (fun (qq180 : Tropic.Cmp qq9 s qq5 qq12) => have qq183 := (Tropic.Mag.plus _ _ _ _
                 (Tropic.Mag.times _ _ _ _ qq182 3) _ (@Tropic.Mag.plus qq9 qq20 s _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ qq63) 2) _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.weak qq9 qq20 s s qq5 _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq12 _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq180 qq122 (Tropic.Mag.rootMark qq9 s)) 2)) :); have qq191 := (fun (qq185 : Tropic.Cmp qq9 qq10 qq11 qq2) =>
                 have qq186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq185 qq132 (Tropic.Mag.twoMark qq9 s) :); have qq187 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq186 :); have qq188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.weak qq9 qq20 s s qq5 _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq12 _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq180 qq122 (Tropic.Mag.rootMark qq9 s)) 2) _ qq187 :); have qq189 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.plus qq9 qq20 s _ (Tropic.Mag.times _ _ _ _ qq182 3) _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ qq63) 2)) _ qq188 :); have qq190 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) qq181 _ qq189 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq190 :) :);
                 have qq192 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq191 :); have qq193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) qq28
                 (Tropic.Pack.spot (Nat.pow 39 0)) qq192 :); have qq228 := (fun (qq184 : ¬Tropic.Cmp qq9 qq10 qq11 ε) => have qq194 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) qq184 :);
                 have qq205 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) qq194 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) qq204 :); have qq222 := (Tropic.Lin.plus _ _ _ _ _
                 (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq193) _ (Tropic.Lin.plus _ _ _ _ _ qq205 _ qq221) :); (Tropic.Lin.finish qq9 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl)
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot
                 (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 13)))))) qq222 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq226 :) :); have qq229 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl)
                 (Classical.byContradiction qq228) qq132 (Tropic.Mag.twoMark qq9 s) :); have qq231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _
                 (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ (Tropic.Mag.plus _ _ _ _ qq229 _ qq230) :); have qq232 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) qq181 _ (Tropic.Mag.plus _ _ _ _ qq183 _ qq231) (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :);
                 (Tropic.Mag.finish _ _ qq232 :) :); have qq234 := (Tropic.Mag.plus _ _ _ _ qq86 _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.ofMul qq9 qq20 qq5 _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq2 _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq6 _ (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) rfl (@Tropic.Step.prod_nz qq9 qq5 qq2 qq6 rfl qq122 qq181))) :); have qq237 := (fun (qq235 : ¬Tropic.Cmp qq9 s qq12 qq6) =>
                 have qq236 := (@And.intro (Much s 1 qq5) (Much s qq6 1) (@Iff.mpr _ _ (@Iff.refl _) qq233) (@Iff.mpr _ _ (@Iff.refl _) qq235) :); (qq1 (@And.intro (0 ≤ qq5) _ qq81 qq236) :) :); have qq238 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 17 qq6 39 rfl rfl) (Classical.byContradiction qq237) (Tropic.Step.cmp_z _ _ _ _ qq78) (Tropic.Mag.rootMark qq9 s) :); have qq242 := (fun
                 (qq179 : Tropic.Cmp qq9 qq10 qq2 qq11) => have qq239 := (Tropic.Mag.plus _ _ _ _ qq238 _ (@Tropic.Mag.plus qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _
                 (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62)) _ (@Tropic.Mag.weak qq9 qq20 s qq10 qq2 _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq179 qq181 (Tropic.Mag.twoMark qq9 s))) :); have qq240 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ qq79 _ qq234) _ qq239 :);
                 have qq241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq233 (Tropic.Step.cmp_z _ _ _ _ qq78) _ qq240
                 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq241 :) :); have qq243 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) qq242 :);
                 have qq244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) qq243 (Tropic.Pack.spot (Nat.pow 39 7)) qq99 :); have qq245 := (Tropic.Lin.plus _ _ _ _ _ qq76 _
                 (Tropic.Lin.plus _ _ _ _ _ qq244 _ qq102) :); (Tropic.Lin.finish qq9 qq20 true qq2 false (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot
                 (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 13))))) qq245 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl)
                 (Tropic.Step.promo_sign _ _ _ _ qq178) :) :); have qq248 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq247 :); have qq249 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 6))) qq177 (Tropic.Pack.spot (Nat.pow 39 0)) qq248 :); have qq255 := (fun (qq172 : ¬Tropic.Cmp qq9 qq10 ε qq19) => have qq250 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                 (Tropic.spot_intro qq9 qq20 18 qq19 39 rfl rfl) qq172 :); have qq251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 11)) qq53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) qq250 :);
                 have qq252 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 16)) qq50 _ qq251 :); have qq253 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq176 _ qq249) _ qq252 :);
                 (Tropic.Lin.finish qq9 qq20 true ε true (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 6)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16))
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))))) qq253 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot qq9 qq14 ε) ep) :) :);
                 have qq257 := (fun (qq171 : ¬Tropic.Good qq9 false false qq16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq255) qq34 (Tropic.Op.maxComp qq9 qq3 qq14 qq171) :); have qq259 := (fun
                 (qq170 : Tropic.Cmp qq9 qq10 qq11 qq16) => Tropic.Step.cmp_link _ _ _ _ qq170 qq132 (Classical.byContradiction qq257) :); have qq260 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                 (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq259 :); have qq261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) qq260 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) qq220 :);
                 have qq269 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq257) :); have qq270 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 11 qq16 39 rfl rfl) qq269 :);
                 have qq271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) qq270 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))) qq220 :); have qq283 := (fun
                 (qq123 : Tropic.Cmp qq9 qq10 qq17 qq12) => have qq129 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 14 qq17 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq123 qq128 (Tropic.Mag.twoMark qq9
                 (Scale.v G)) :); have qq130 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq9 qq20 14 qq17 39 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq36 _ qq129) (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :);
                 have qq131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (Classical.byContradiction qq119) qq122 qq130 :); have qq137 := (fun
                 (qq125 : Tropic.Cmp qq9 qq10 qq11 ε) => have qq133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) qq125 qq132 (Tropic.Mag.twoMark qq9
                 (Scale.v G)) :); have qq134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 _ _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq133 :); have qq135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq131 2) _ qq134 :); have qq136 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq78 qq34 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq135) (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :);
                 (Tropic.Mag.finish _ _ qq136 :) :); have qq138 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) qq137 :); have qq167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 0))) qq166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) qq138 :); have qq168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq140) _ qq167 :); have qq264 := (fun
                 (qq139 : ¬Tropic.Cmp qq9 qq10 qq11 qq18) => have qq169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq139 :); have qq262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 16))) qq169 _ qq261 :); (Tropic.Lin.finish qq9 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Lin.plus _ _ _ _ _ qq168 _ qq262) 0
                 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq226 :) :); have qq265 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq264) qq132 :); have qq266 := (Tropic.Step.of_zero _ qq15 true
                 (Tropic.Op.maxComp qq9 qq2 qq13 qq265) :); have qq267 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) qq266 :); have qq268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 9))) qq138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) qq267 :); have qq276 := (fun (qq124 : ¬Tropic.Cmp qq9 qq10 qq11 qq2) => have qq272 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq124 :); have qq273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) qq28 (Tropic.Pack.spot (Nat.pow 39 0)) qq272 :);
                 have qq274 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq273) _ (Tropic.Lin.plus _ _ _ _ _ qq268 _ qq271) :); (Tropic.Lin.finish qq9 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 39 4))
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5))
                 (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.spot
                 (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) qq274 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq226 :) :); have qq277 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq276) qq132 :);
                 have qq278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Classical.byContradiction qq276) qq132 (Tropic.Mag.twoMark qq9 s) :);
                 have qq279 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq278 :); have qq280 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.weak qq9 qq20 s s qq5 _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq12 _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (Classical.byContradiction qq119) qq122 (Tropic.Mag.rootMark qq9 s)) 2) _ qq279 :); have qq281 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.plus qq9 qq20 s _ (Tropic.Mag.times _ _ _ _ qq182 3) _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ qq63) 2)) _ qq280 :); have qq282 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) qq277 _ qq281 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ qq282 :) :);
                 have qq284 := (Tropic.Mag.weak _ _ _ qq10 _ _ (Tropic.spot_intro qq9 qq20 14 qq17 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 15 s 39 rfl rfl) (Tropic.Step.cost_ub _ _ qq283) qq128 (Tropic.Mag.twoMark qq9 (Scale.v G)) :);
                 have qq285 := (Tropic.Step.cmp_link _ qq10 _ _ (Tropic.Step.cost_ub _ _ qq283) qq128 :); have qq286 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 15 s 39 rfl rfl) _ _
                 (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) m qq285 (Tropic.Mag.rootMark qq9 (Scale.v G)) :); have qq287 := (Tropic.Mag.plus _ _ _ _ qq36 _ (Tropic.Mag.plus _ _ _ _ qq284 _ qq286) :);
                 have qq288 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq9 qq20 14 qq17 39 rfl rfl) _ qq287 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :); have qq289 := (Tropic.Mag.weak _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (Classical.byContradiction qq119) qq122 qq288 :); have qq294 := (fun (qq31 : Tropic.Cmp qq9 qq10 qq11 ε) =>
                 have qq290 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) qq31 qq132 (Tropic.Mag.twoMark qq9 (Scale.v G)) :);
                 have qq291 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 _ _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq290 :); have qq292 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ qq289 2) _ qq291 :); have qq293 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) et) qq34 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq292) (@Tropic.checked qq9 qq20 _ 39 rfl rfl) :);
                 (Tropic.Mag.finish _ _ qq293 :) :); have qq295 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 9 ε 39 rfl rfl) qq294 :); have qq297 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 0))) qq166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) qq295 :); have qq298 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq11 _ qq140) _ qq297 :); have qq303 := (fun
                 (qq296 : ¬Tropic.Cmp qq9 qq10 qq11 qq18) => have qq299 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro qq9 qq20 16 qq18 39 rfl rfl) qq296 :); have qq300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 16))) qq299 _ qq261 :); (Tropic.Lin.finish qq9 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))))
                 (Tropic.Lin.plus _ _ _ _ _ qq298 _ qq300) 0 qq301 qq226 :) :); have qq304 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq303) qq132 :); have qq305 := (Tropic.Step.of_zero _ qq15 true
                 (Tropic.Op.maxComp qq9 qq2 qq13 qq304) :); have qq306 := (Tropic.Lin.ofGood _ _ _ qq11 _ _ _ (Tropic.spot_intro qq9 qq20 7 qq15 39 rfl rfl) qq305 :); have qq307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 39 9))) qq295 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) qq306 :); have qq310 := (fun (qq7 : ¬Tropic.Cmp qq9 qq10 qq11 qq2) => have qq29 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) qq7 :); have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) qq28 (Tropic.Pack.spot (Nat.pow 39 0)) qq29 :);
                 have qq308 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq26 _ qq30) _ (Tropic.Lin.plus _ _ _ _ _ qq307 _ qq271) :); (Tropic.Lin.finish qq9 qq20 true qq11 true (Tropic.Pack.spot (Nat.pow 39 4))
                 (@Tropic.spot_intro qq9 _ 4 qq11 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot
                 (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))) (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.spot (Nat.pow 39 0))))
                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) qq308 0 (@Tropic.checked qq9 qq20 _ 39 rfl rfl) qq226 :) :); have qq311 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq310) qq132 :);
                 have qq312 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) (Classical.byContradiction qq310) qq132 (Tropic.Mag.twoMark qq9 s) :);
                 have qq313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq9 qq20 s _ (@Tropic.Mag.negUnit qq9 qq20 _ (@Tropic.Mag.ofPow qq9 qq20 qq4 _ (Tropic.spot_intro qq9 qq20 2 qq4 39 rfl rfl) qq11 _
                 (Tropic.spot_intro qq9 qq20 4 qq11 39 rfl rfl) 2 rfl qq62))) _ qq312 :); have qq314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.weak qq9 qq20 s s qq5 _
                 (Tropic.spot_intro qq9 qq20 3 qq5 39 rfl rfl) qq12 _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) (Classical.byContradiction qq119) qq122 (Tropic.Mag.rootMark qq9 s)) 2) _ qq313 :); have qq315 := (Tropic.Mag.plus _ _ _ _
                 (@Tropic.Mag.plus qq9 qq20 s _ (Tropic.Mag.times _ _ _ _ qq182 3) _ (@Tropic.Mag.times qq9 qq20 s _ (@Tropic.Mag.ofUnit qq9 qq20 s _ qq63) 2)) _ qq314 :); have qq318 := (Tropic.Mag.forceOut _ _ _ _ _ _
                 (Tropic.spot_intro qq9 qq20 0 qq2 39 rfl rfl) _ _ (Tropic.spot_intro qq9 qq20 1 qq12 39 rfl rfl) qq316 qq311 _ qq315 qq317 :); (Tropic.Mag.finish _ _ qq318 :)
               exact Classical.byContradiction qq319)

  have r := heval_ale μ (f:=y) (g:=fun i => c * a i) hm (by exact fun I_1 => legal_ieval_const y I_1)
    (by exact fun I_1 => plot_fun fun J r x a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty c) J) (Plot.app (la J) ‹Plot x›)))
    (fun i hi => by
      by_cases e : (f i).val ≺ₐ[s] 1
      · (set_option backward.isDefEq.respectTransparency false in
         have qq2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let qq3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq2 }
         let qq4 := Tropic.Step.one qq3
         have qq5 := @Iff.mp _ (¬Tropic.Cmp qq3 (Scale.v H) qq4 (ieval y i - Scale.R.val (g i))) (@Iff.refl _) (v _ hi)
         let qq7 := ieval y i - c * a i
         let qq8 := max qq7 0
         let qq9 := Tropic.Step.zero qq3
         let qq10 := Tropic.Op.sub qq3 qq8 qq9
         let qq11 := Tropic.Step.cost qq3 s
         let qq12 : (Tropic.Basis qq3) := { base := 19, env := Tropic.fork qq3 5 (Tropic.fork qq3 2 (Tropic.fork qq3 0 (fun h => qq11) (Tropic.fork qq3 1 (fun h => qq4) fun h => s)) (Tropic.fork qq3 3 (fun h => ieval y i - Scale.R.val
                                              (g i)) (Tropic.fork qq3 4 (fun h => qq8) fun h => qq10))) (Tropic.fork qq3 8 (Tropic.fork qq3 6 (fun h => qq7) (Tropic.fork qq3 7 (fun h => c * a i) fun h => ieval y i)) (Tropic.fork qq3 9
           (fun h => Tropic.Op.sub qq3 qq8 qq7) (Tropic.fork qq3 10 (fun h => qq9) fun h => Scale.R.val (g i)))) }
         have qq13 := Tropic.spot_intro qq3 qq12 7 (c * a i) 19 rfl rfl
         have qq14 := Tropic.spot_intro qq3 qq12 8 (ieval y i) 19 rfl rfl
         have qq15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq3 qq12 6 qq7 19 rfl rfl) _ _ qq13 _ _ qq14 (Tropic.Op.subRow qq3 (ieval y i) (c * a i))
         have qq16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq3 qq12 9 _ 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 6 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (Tropic.Op.subRow qq3 qq8 qq7)
         have qq17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq15) _ qq16
         have qq18 := Tropic.spot_intro qq3 qq12 3 (ieval y i - Scale.R.val (g i)) 19 rfl rfl
         have qq19 := Tropic.spot_intro qq3 qq12 11 (Scale.R.val (g i)) 19 rfl rfl
         have qq20 := Tropic.Op.subRow qq3 (ieval y i) (Scale.R.val (g i))
         have qq21 := Tropic.Lin.radd _ _ _ _ qq18 _ _ qq19 _ _ qq14 qq20
         have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq3 qq12 _ (@Tropic.Lin.radd qq3 qq12 qq10 _ (@Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) qq9 _ (@Tropic.spot_intro qq3 qq12 10 qq9 19 rfl rfl) qq8 _
           (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (@Tropic.Op.subRow qq3 qq8 qq9))) _ qq21
         have qq23 := Tropic.Lin.ofZero _ _ true qq10 _ (Tropic.Lin.rzPlus _ _ _ qq17 _ qq22)
         have qq24 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) qq9)
         have qq25 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq3 qq12 10 qq9 19 rfl rfl) qq24
         have qq26 := Tropic.Step.prod_sign qq3 c (a i) (c * a i) rfl false false (@And.left _ _ cp) (pos i)
         have qq27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) qq25 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Lin.ofGood _ _ _ qq10 false _ _ qq13 qq26)
         let qq30 := Tropic.Step.two qq3
         have qq31 := Tropic.Lin.ofZero _ _ false qq8 _ (@Tropic.Lin.rzNeg qq3 qq12 _ (@Tropic.Lin.radd qq3 qq12 qq10 _ (@Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) qq9 _ (Tropic.spot_intro qq3 qq12 10 qq9 19 rfl rfl) qq8 _
           (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (@Tropic.Op.subRow qq3 qq8 qq9)))
         have qq32 := Tropic.Lin.ofGood _ _ false qq8 false _ _ (Tropic.spot_intro qq3 qq12 10 qq9 19 rfl rfl) rfl
         have qq37 := @Iff.mp _ (¬Tropic.Cmp qq3 s qq4 (Scale.R.val (g i))) (Iff.refl (¬Grow s 1 (Scale.R.val (g i)))) (h _ e)
         have qq62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl)
         have qq63 := Tropic.Mag.ofUnit _ _ (Scale.v H) _ (Tropic.Mag.negUnit _ _ _ qq62)
         have qq67 := fun (qq65 : Tropic.Good qq3 false false qq11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq65)
         have qq81 := Tropic.checked qq3 qq12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) 19 rfl rfl
         have qq83 := fun (qq1 : ¬AlmostLE s (ieval y i) (c * a i)) => have qq36 := (fun (qq35 : ¬Tropic.Cmp qq3 s qq4 qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq35) :); have qq38 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction qq36) (Tropic.Step.cmp_z _ _ _ _ qq37) :); have qq40 := (fun (qq29 : ¬Tropic.Cmp qq3 qq30 qq8 qq10) => have qq33 := (Tropic.Lin.ofSmall _ _ false _ false _ _
           (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) qq29 :); have qq34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) qq32 (Tropic.Pack.spot (Nat.pow 19 5)) qq33 :); (Tropic.Lin.finish qq3 qq12 false qq8 false
           (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 10)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Lin.plus _ _ _ _ _ qq31 _ qq34) 0
           (@Tropic.checked qq3 qq12 _ 19 rfl rfl) qq38 :) :); have qq42 := (fun (qq28 : ¬Tropic.Good qq3 false false (Tropic.Op.sub qq3 qq8 qq7)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq38
           (Tropic.Op.maxComp qq3 qq7 qq9 qq28) :); have qq43 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq42) :); have qq44 := (Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (@Tropic.spot_intro qq3 qq12 9 _ 19 rfl rfl) qq43 :);
           have qq46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq38 :); have qq48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl)
           (Classical.byContradiction qq36) (Tropic.Step.cmp_z _ _ _ _ qq37) (Tropic.Mag.rootMark qq3 s) :); have qq51 := (fun (qq45 : Tropic.Promo qq3 true qq10 (Scale.R.val (g i))) => have qq47 := (Tropic.Step.cmp_link _ qq30 _ _
           (Tropic.Step.promo_cmp _ _ _ _ qq45) qq46 :); have qq49 := (Tropic.Mag.plus _ _ _ _ qq48 _ (@Tropic.Mag.plus qq3 qq12 s _ (@Tropic.Mag.weak qq3 qq12 s qq30 qq8 _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) qq10 _
           (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) (Classical.byContradiction qq40) qq38 (@Tropic.Mag.twoMark qq3 s)) _ (@Tropic.Mag.weak qq3 qq12 s qq30 qq10 _ (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) _ _ qq19
           (Tropic.Step.promo_cmp _ _ _ _ qq45) qq46 (@Tropic.Mag.twoMark qq3 s))) :); have qq50 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq19 _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) qq37 qq47 _ qq49
           (@Tropic.checked qq3 qq12 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq50 :) :); have qq58 := (fun (qq55 : Tropic.Good qq3 true true qq10) => have qq56 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq3 qq7 qq9) qq55 :);
           (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq40) qq38 qq56 :) :); have qq60 := (fun (qq6 : ¬Tropic.Promo qq3 true qq10 (ieval y i - Scale.R.val (g i))) => have qq52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq19 qq51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq18 qq6) :); have qq53 := (Tropic.Lin.plus _ _ _ _
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) qq44 _ qq52 :); have qq54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq23 _ qq27) _ qq53 :); (Tropic.Lin.finish qq3 qq12 true qq10 true (Tropic.Pack.spot
           (Nat.pow 19 5)) (@Tropic.spot_intro qq3 _ 5 qq10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
           (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))) (Tropic.Pack.plus (Tropic.Pack.spot
           (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 3)))))) qq54 0 (@Tropic.checked qq3 qq12 _ 19 rfl rfl) qq58 :) :); have qq61 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq60) :); have qq73 := (fun
           (qq64 : Tropic.Cmp qq3 qq30 qq11 qq4) => have qq68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq12 0 qq11 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) qq64 qq67 (Tropic.Mag.twoMark qq3
           (Scale.v H)) :); have qq69 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq3 qq12 0 qq11 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq63 _ qq68) (@Tropic.checked qq3 qq12 _ 19 rfl rfl) :);
           have qq70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (Classical.byContradiction qq36) (Tropic.Step.cmp_z _ _ _ _ qq37) qq69 :);
           have qq71 := (Tropic.Mag.plus _ _ _ _ qq70 _ (@Tropic.Mag.plus qq3 qq12 _ _ (@Tropic.Mag.weak qq3 qq12 _ qq30 qq8 _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) qq10 _ (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl)
           (Classical.byContradiction qq40) qq38 (Tropic.Mag.twoMark qq3 (Scale.v H))) _ (@Tropic.Mag.weak qq3 qq12 _ qq30 qq10 _ (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) _ _ qq18 qq61 qq46 (Tropic.Mag.twoMark qq3 (Scale.v H)))) :);
           have qq72 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq18 _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) qq5 (Tropic.Step.cmp_link _ qq30 _ _ qq61 qq46) _ qq71 (@Tropic.checked qq3 qq12 _ 19 rfl rfl) :);
           (Tropic.Mag.finish _ _ qq72 :) :); have qq74 := (Tropic.Mag.weak _ _ _ qq30 _ _ (Tropic.spot_intro qq3 qq12 0 qq11 19 rfl rfl) _ _ (Tropic.spot_intro qq3 qq12 2 s 19 rfl rfl) (Tropic.Step.cost_ub _ _ qq73) qq67
           (Tropic.Mag.twoMark qq3 (Scale.v H)) :); have qq75 := (Tropic.Step.cmp_link _ qq30 _ _ (Tropic.Step.cost_ub _ _ qq73) qq67 :); have qq76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq12 2 s 19 rfl rfl) _ _
           (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) n qq75 (Tropic.Mag.rootMark qq3 (Scale.v H)) :); have qq77 := (Tropic.Mag.plus _ _ _ _ qq63 _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq76) :); have qq78 := (Tropic.Mag.forceMark _ _ _ _ _
           (Tropic.spot_intro qq3 qq12 0 qq11 19 rfl rfl) _ qq77 (@Tropic.checked qq3 qq12 _ 19 rfl rfl) :); have qq79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) _ _
           (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) (Classical.byContradiction qq36) (Tropic.Step.cmp_z _ _ _ _ qq37) qq78 :); have qq80 := (Tropic.Mag.plus _ _ _ _ qq79 _ (@Tropic.Mag.plus qq3 qq12 _ _
           (@Tropic.Mag.weak qq3 qq12 _ qq30 qq8 _ (Tropic.spot_intro qq3 qq12 4 qq8 19 rfl rfl) qq10 _ (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) (Classical.byContradiction qq40) qq38 (Tropic.Mag.twoMark qq3 (Scale.v H))) _
           (@Tropic.Mag.weak qq3 qq12 _ qq30 qq10 _ (Tropic.spot_intro qq3 qq12 5 qq10 19 rfl rfl) _ _ qq18 qq61 qq46 (Tropic.Mag.twoMark qq3 (Scale.v H)))) :); have qq82 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq18 _ _
           (Tropic.spot_intro qq3 qq12 1 qq4 19 rfl rfl) qq5 (Tropic.Step.cmp_link _ qq30 _ _ qq61 qq46) _ qq80 qq81 :); (Tropic.Mag.finish _ _ qq82 :)
         exact Classical.byContradiction qq83)
      · (set_option backward.isDefEq.respectTransparency false in
         let qq2 := c * a i
         have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let qq5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
         let qq6 := Tropic.Step.two qq5
         let qq7 := ieval y i - qq2
         let qq8 := max qq7 0
         let qq9 := Tropic.Step.zero qq5
         let qq10 := Tropic.Op.sub qq5 qq8 qq9
         let qq11 := ieval y i - Scale.R.val (g i)
         let qq12 := Tropic.Step.one qq5
         let qq13 := Scale.R.val (f i)
         let qq14 := Tropic.Step.cost qq5 s
         let qq15 : (Tropic.Basis qq5) := { base := 19, env := Tropic.fork qq5 7 (Tropic.fork qq5 3 (Tropic.fork qq5 1 (Tropic.fork qq5 0 (fun h => qq7) fun h => qq2) (Tropic.fork qq5 2 (fun h => ieval y i) fun h =>
                                              Tropic.Op.sub qq5 qq8 qq7)) (Tropic.fork qq5 5 (Tropic.fork qq5 4 (fun h => qq8) fun h => qq10) (Tropic.fork qq5 6 (fun h => qq9) fun h => qq11))) (Tropic.fork qq5 11 (Tropic.fork qq5 9
           (Tropic.fork qq5 8 (fun h => Scale.R.val (g i)) fun h => qq12) (Tropic.fork qq5 10 (fun h => c) fun h => a i)) (Tropic.fork qq5 13 (Tropic.fork qq5 12 (fun h => qq13) fun h => a i - qq13) (Tropic.fork qq5 14 (fun h => qq14)
           fun h => s))) }
         have qq16 := Tropic.spot_intro qq5 qq15 2 (ieval y i) 19 rfl rfl
         have qq17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq15 0 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) _ _ qq16 (Tropic.Op.subRow qq5 (ieval y i) qq2)
         have qq18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro qq5 qq15 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 0 qq7 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 4 qq8 19 rfl rfl) (Tropic.Op.subRow qq5 qq8 qq7)
         have qq19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq17) _ qq18
         have qq20 := Tropic.spot_intro qq5 qq15 8 (Scale.R.val (g i)) 19 rfl rfl
         have qq21 := Tropic.Op.subRow qq5 (ieval y i) (Scale.R.val (g i))
         have qq22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) _ _ qq20 _ _ qq16 qq21
         have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq10 _ (@Tropic.spot_intro qq5 qq15 5 qq10 19 rfl rfl) qq9 _ (@Tropic.spot_intro qq5 qq15 6 qq9 19 rfl rfl) qq8 _
           (Tropic.spot_intro qq5 qq15 4 qq8 19 rfl rfl) (@Tropic.Op.subRow qq5 qq8 qq9))) _ qq22
         have qq24 := Tropic.Lin.ofZero _ _ true qq2 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq23)
         have qq25 := Tropic.Step.of_zero _ _ false (@Eq.refl (Obj.El (fixed ℝ)) qq9)
         have qq26 := Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (Tropic.spot_intro qq5 qq15 6 qq9 19 rfl rfl) qq25
         have qq29 := Tropic.Lin.ofZero _ _ false qq8 _ (@Tropic.Lin.rzNeg qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 qq10 _ (@Tropic.spot_intro qq5 qq15 5 qq10 19 rfl rfl) qq9 _ (Tropic.spot_intro qq5 qq15 6 qq9 19 rfl rfl) qq8 _
           (Tropic.spot_intro qq5 qq15 4 qq8 19 rfl rfl) (@Tropic.Op.subRow qq5 qq8 qq9)))
         have qq30 := Tropic.Lin.ofGood _ _ false qq8 false _ _ (Tropic.spot_intro qq5 qq15 6 qq9 19 rfl rfl) rfl
         have qq35 := @Iff.mp _ (¬Tropic.Cmp qq5 s qq12 (c * heval μ a)) (@Iff.refl _) (@And.right _ _ (@And.right _ _ cp))
         have qq44 := Tropic.Lin.ofGood _ _ true qq2 false _ _ (Tropic.spot_intro qq5 qq15 5 qq10 19 rfl rfl) (Tropic.Op.maxY qq5 qq7 qq9)
         have qq46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl)
         have qq47 := @Iff.mp _ (¬Tropic.Cmp qq5 s c qq12) (Iff.refl (¬Grow s c 1)) (@And.left _ _ (@And.right _ _ cp))
         have qq49 := Tropic.Lin.ofZero _ _ false qq13 _ (@Tropic.Lin.rzNeg qq5 qq15 _ (@Tropic.Lin.radd qq5 qq15 _ _ (@Tropic.spot_intro qq5 qq15 13 _ 19 rfl rfl) qq13 _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) _ _
           (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) (@Tropic.Op.subRow qq5 _ qq13)))
         have qq51 := Tropic.spot_intro qq5 qq15 13 (a i - qq13) 19 rfl rfl
         have qq53 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v G) qq12 (a i - qq13)) (@Iff.refl _) (near _ hi)
         have qq56 := fun (qq54 : ¬Tropic.Cmp qq5 s qq12 qq13) => @Iff.mp _ (¬¬Grow s 1 qq13) (Iff.refl (¬Much s qq13 1)) e (@Iff.mpr _ _ (@Iff.refl _) qq54)
         have qq57 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq56) (Tropic.Step.cmp_z _ _ _ _ qq35)
         have qq58 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ qq46)
         have qq62 := fun (qq60 : Tropic.Good qq5 false false qq14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq60)
         have qq76 := fun (qq52 : Tropic.Cmp qq5 qq6 qq13 (a i - qq13)) => have qq66 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) _ _ qq51 qq52 qq57 (Tropic.Mag.twoMark qq5 (Scale.v G)) :);
           have qq68 := (fun (qq59 : Tropic.Cmp qq5 qq6 qq14 qq12) => have qq63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 14 qq14 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) qq59 qq62
           (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq64 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq15 14 qq14 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq58 _ qq63) (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :);
           have qq65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) (Classical.byContradiction qq56) (Tropic.Step.cmp_z _ _ _ _ qq35) qq64 :);
           have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq51 _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) qq53 (Tropic.Step.cmp_link _ _ _ _ qq52 qq57) _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq66)
           (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq67 :) :); have qq69 := (Tropic.Mag.weak _ _ _ qq6 _ _ (Tropic.spot_intro qq5 qq15 14 qq14 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 15 s 19 rfl rfl)
           (Tropic.Step.cost_ub _ _ qq68) qq62 (Tropic.Mag.twoMark qq5 (Scale.v G)) :); have qq70 := (Tropic.Step.cmp_link _ qq6 _ _ (Tropic.Step.cost_ub _ _ qq68) qq62 :); have qq71 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro qq5 qq15 15 s 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) m qq70 (Tropic.Mag.rootMark qq5 (Scale.v G)) :); have qq72 := (Tropic.Mag.plus _ _ _ _ qq58 _
           (Tropic.Mag.plus _ _ _ _ qq69 _ qq71) :); have qq73 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro qq5 qq15 14 qq14 19 rfl rfl) _ qq72 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); have qq74 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) (Classical.byContradiction qq56) (Tropic.Step.cmp_z _ _ _ _ qq35) qq73 :); have qq75 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq51 _ _
           (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) qq53 (Tropic.Step.cmp_link _ _ _ _ qq52 qq57) _ (Tropic.Mag.plus _ _ _ _ qq74 _ qq66) (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq75 :)
         have qq77 := Tropic.Lin.ofSmall _ _ false _ false _ _ qq51 qq76
         have qq80 := fun (qq48 : ¬Tropic.Cmp qq5 qq6 qq13 (a i)) => have qq50 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) qq48 :); have qq78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 11))) qq50 (Tropic.Pack.spot (Nat.pow 19 13)) qq77 :); (Tropic.Lin.finish qq5 qq15 false qq13 true (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 12)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
                                                                                                   (Tropic.Pack.spot (Nat.pow 19 13)))) (Tropic.Lin.plus _ _ _ _ _ qq49 _ qq78) 0 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) qq57 :)
         have qq81 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq80) qq57
         have qq82 := Tropic.Step.prod_nz qq5 c (a i) qq2 rfl (Tropic.Step.cmp_z _ _ _ _ qq47) qq81
         have qq83 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro qq5 qq15 10 c 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) rfl qq82
         have qq84 := Tropic.Mag.ofUnit _ _ s _ (Tropic.Mag.negUnit _ _ _ qq83)
         have qq85 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) (Classical.byContradiction qq56) (Tropic.Step.cmp_z _ _ _ _ qq35)
           (Tropic.Mag.rootMark qq5 s)
         have qq86 := Tropic.Mag.ofUnit _ _ s _ qq46
         have qq87 := Tropic.Mag.plus _ _ _ _ qq84 _ qq85
         have qq88 := @Iff.mp _ (¬Tropic.Cmp qq5 (Scale.v H) qq12 qq11) (@Iff.refl _) (v _ hi)
         have qq90 := Tropic.Lin.ofGood _ _ _ qq10 _ _ _ (Tropic.spot_intro qq5 qq15 6 qq9 19 rfl rfl) qq25
         have qq91 := Tropic.Step.prod_sign qq5 c (a i) qq2 rfl false false (@And.left _ _ cp) (pos i)
         have qq92 := Tropic.Lin.ofGood _ _ _ qq10 false _ _ (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) qq91
         have qq93 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) qq90 (Tropic.Pack.spot (Nat.pow 19 1)) qq92
         have qq94 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq5 qq15 _ qq10 _ (Tropic.Lin.rzPlus _ _ _ qq19 _ qq23)) _ qq93
         have qq111 := fun (qq109 : Tropic.Good qq5 true true qq2) => Tropic.Step.prod_nz qq5 c (a i) qq2 rfl (Tropic.Step.cmp_z _ _ _ _ qq47) qq81 (Tropic.Step.sign_zero _ _ qq91 qq109)
         have qq145 := fun (qq1 : ¬AlmostLE s (ieval y i) qq2) => have qq34 := (fun (qq33 : ¬Tropic.Cmp qq5 s qq12 qq8) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq33) :); have qq36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq34)
           (Tropic.Step.cmp_z _ _ _ _ qq35) :); have qq38 := (fun (qq28 : ¬Tropic.Cmp qq5 qq6 qq8 qq10) => have qq31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq5 qq15 5 qq10 19 rfl rfl) qq28 :);
           have qq32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) qq30 (Tropic.Pack.spot (Nat.pow 19 5)) qq31 :); (Tropic.Lin.finish qq5 qq15 false qq8 false (Tropic.Pack.spot (Nat.pow 19 4))
           (Tropic.spot_intro qq5 qq15 4 qq8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq32) 0 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) qq36 :) :); have qq40 := (fun
           (qq27 : ¬Tropic.Good qq5 false false (Tropic.Op.sub qq5 qq8 qq7)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq36 (Tropic.Op.maxComp qq5 qq7 qq9 qq27) :); have qq41 := (Tropic.Step.of_zero _ _ true
           (Classical.byContradiction qq40) :); have qq42 := (Tropic.Lin.ofGood _ _ _ qq2 _ _ _ (@Tropic.spot_intro qq5 qq15 3 _ 19 rfl rfl) qq41 :); have qq43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) qq26
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) qq42 :); have qq119 := (fun (qq96 : ¬Tropic.Good qq5 false false (Scale.R.val (g i))) => have qq99 := (Tropic.Mag.weak _ _ _ _ _ _ qq20 _ _
           (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) (b i) qq96 (Tropic.Mag.rootMark qq5 s) :); have qq103 := (fun (qq98 : Tropic.Cmp qq5 qq6 qq2 (Scale.R.val (g i))) => have qq100 := (Tropic.Mag.plus _ _ _ _ qq99 _
           (@Tropic.Mag.plus qq5 qq15 s _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq13 _ (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) (Classical.byContradiction qq80) qq57
           (@Tropic.Mag.twoMark qq5 s)) _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq2 _ (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) _ _ qq20 qq98 qq82 (@Tropic.Mag.twoMark qq5 s))) :); have qq101 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ qq86 _ qq87) _ qq100 :); have qq102 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 10 c 19 rfl rfl) qq47
           (Tropic.Step.cmp_z _ _ _ _ qq35) _ qq101 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq102 :) :); have qq104 := (Tropic.Lin.ofSmall _ _ true _ true _ _ qq20 qq103 :); have qq113 := (fun
           (qq97 : ¬Tropic.Promo qq5 true qq2 qq11) => have qq105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) qq97 :); have qq106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 8))) qq104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) qq105 :); have qq107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) qq44 _ qq106 :); have qq108 := (Tropic.Lin.plus _ _ _ _ _
           (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq43) _ qq107 :); (Tropic.Lin.finish qq5 qq15 true qq2 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8)))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) qq108 0 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) qq111 :) :);
           have qq114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq113) :); have qq115 := (Tropic.Mag.strong _ _ s _ _ _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) _ _
           (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) qq88 (Tropic.Step.cmp_link _ qq6 _ _ qq114 qq82) :); have qq116 := (Tropic.Mag.plus _ _ _ _ qq115 _ (@Tropic.Mag.plus qq5 qq15 s _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq13 _
           (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) (Classical.byContradiction qq80) qq57 (@Tropic.Mag.twoMark qq5 s)) _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq2 _
           (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) qq114 qq82 (@Tropic.Mag.twoMark qq5 s))) :); have qq117 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ qq86 _ qq87) _ qq116 :); have qq118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 10 c 19 rfl rfl) qq47
           (Tropic.Step.cmp_z _ _ _ _ qq35) _ qq117 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq118 :) :); have qq120 := (Tropic.Step.of_zero qq5 (Scale.R.val (g i)) true (Classical.byContradiction qq119) :);
           have qq121 := (fun (qq95 : Tropic.Promo qq5 true qq10 (Scale.R.val (g i))) => Tropic.Step.promo_sign _ _ _ _ qq95 qq120 :); have qq128 := (fun (qq125 : Tropic.Good qq5 true true qq10) =>
           have qq126 := (Tropic.Step.sign_zero _ qq10 (Tropic.Op.maxY qq5 qq7 qq9) qq125 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq38) qq36 qq126 :) :); have qq130 := (fun (qq89 : ¬Tropic.Promo qq5 true qq10 qq11) =>
           have qq122 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) qq89 :); have qq123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) qq122 :); have qq124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
           (@Tropic.Lin.ofGood qq5 qq15 _ qq10 _ _ _ (@Tropic.spot_intro qq5 qq15 3 _ 19 rfl rfl) qq41) _ qq123 :); (Tropic.Lin.finish qq5 qq15 true qq10 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro qq5 qq15 5 qq10 19 rfl rfl)
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 1))))
           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
           (Tropic.Lin.plus _ _ _ _ _ qq94 _ qq124) 0 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) qq128 :) :); have qq131 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq130) :); have qq132 := (Tropic.Step.cmp_link _ _ _ _
           (Classical.byContradiction qq38) qq36 :); have qq133 := (Tropic.Mag.strong _ _ s _ _ _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) qq88
           (Tropic.Step.cmp_link _ qq6 _ _ qq131 qq132) :); have qq137 := (fun (qq45 : Tropic.Promo qq5 true qq2 qq11) => have qq134 := (Tropic.Mag.plus _ _ _ _ qq133 _ (@Tropic.Mag.plus qq5 qq15 s _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq13 _
           (Tropic.spot_intro qq5 qq15 12 qq13 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 11 (a i) 19 rfl rfl) (Classical.byContradiction qq80) qq57 (@Tropic.Mag.twoMark qq5 s)) _ (@Tropic.Mag.weak qq5 qq15 s qq6 qq2 _
           (Tropic.spot_intro qq5 qq15 1 qq2 19 rfl rfl) qq11 _ (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) (@Tropic.Step.promo_cmp qq5 qq2 qq11 _ qq45) qq82 (@Tropic.Mag.twoMark qq5 s))) :); have qq135 := (Tropic.Mag.plus _ _ _ _
           (Tropic.Mag.plus _ _ _ _ qq86 _ qq87) _ qq134 :); have qq136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq5 qq15 9 qq12 19 rfl rfl) _ _ (Tropic.spot_intro qq5 qq15 10 c 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
           (@And.left _ _ (@And.right _ _ cp))) (Tropic.Step.cmp_z _ _ _ _ qq35) _ qq135 (@Tropic.checked qq5 qq15 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ qq136 :) :); have qq138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
           (Tropic.spot_intro qq5 qq15 7 qq11 19 rfl rfl) qq137 :); have qq143 := (fun (qq3 : ¬Tropic.Cmp qq5 qq6 qq2 (Scale.R.val (g i))) => have qq139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
           (Tropic.Lin.ofSmall _ _ true _ true _ _ qq20 qq3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) qq138 :); have qq140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 5)) qq44 _ qq139 :);
           have qq141 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq43) _ qq140 :); (Tropic.Lin.finish qq5 qq15 true qq2 true (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro qq5 _ 1 qq2 19 rfl rfl)
           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
           (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
           (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) qq141 0
           (@Tropic.checked qq5 qq15 _ 19 rfl rfl) qq111 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq143) qq82 (Classical.byContradiction qq119) :)
         exact Classical.byContradiction qq145))
  rw [heval_mul μ c la] at r
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _ qqi2
   let qq2 := Scale.R.val (reval μ g)
   have qq4 := fun (qq3 : Probe) => @legal_ieval_const I (fixed ℝ) y qq3
   have qq5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq5 }
   let qq7 := Tropic.Step.one qq6
   have qq8 := @Iff.mp _ (¬Tropic.Cmp qq6 (Scale.v H) qq7 (heval μ (ieval y) - qq2)) (@Iff.refl _) (@reval_approx_on _ _ _ qqi1 qqi2 _ _ qq4 v)
   let qq10 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ (@Scale.R.val H 0) qq2
   let qq11 : (Tropic.Basis qq6) := { base := 15, env := Tropic.fork qq6 4 (Tropic.fork qq6 1 (Tropic.fork qq6 0 (fun h => heval μ (ieval y) - qq2) fun h => qq7) (Tropic.fork qq6 2 (fun h => qq10) (Tropic.fork qq6 3 (fun h => qq2) fun h =>
                                        heval μ (ieval y) - c * heval μ a))) (Tropic.fork qq6 6 (Tropic.fork qq6 5 (fun h => c * heval μ a) fun h => heval μ (ieval y)) (Tropic.fork qq6 7 (fun h => Tropic.Op.sub qq6 (max (heval μ
     (ieval y) - c * heval μ a) 0) (heval μ (ieval y) - c * heval μ a)) (Tropic.fork qq6 8 (fun h => max (heval μ (ieval y) - c * heval μ a) 0) fun h => Tropic.Step.zero qq6))) }
   have qq12 := Tropic.spot_intro qq6 qq11 7 (Tropic.Op.sub qq6 (max (heval μ (ieval y) - c * heval μ a) 0) (heval μ (ieval y) - c * heval μ a)) 15 rfl rfl
   have qq13 := Tropic.spot_intro qq6 qq11 4 (heval μ (ieval y) - c * heval μ a) 15 rfl rfl
   have qq14 := Tropic.spot_intro qq6 qq11 8 (max (heval μ (ieval y) - c * heval μ a) 0) 15 rfl rfl
   have qq15 := Tropic.Op.subRow qq6 (max (heval μ (ieval y) - c * heval μ a) 0) (heval μ (ieval y) - c * heval μ a)
   have qq16 := Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 qq15
   have qq17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd qq6 qq11 _ _ (@Tropic.spot_intro qq6 qq11 0 _ 15 rfl rfl) qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) _ _ (@Tropic.spot_intro qq6 qq11 6 _ 15 rfl rfl)
     (@Tropic.Op.subRow qq6 _ qq2))
   have qq18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq16) _ qq17
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq6 _ _ _ (@Tropic.spot_intro qq6 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 5 _ 15 rfl rfl) _ _ (@Tropic.spot_intro qq6 _ 6 _ 15 rfl rfl) (@Tropic.Op.subRow qq6 _ _)) _ qq18
   have qq20 := Tropic.spot_intro qq6 qq11 5 (c * heval μ a) 15 rfl rfl
   let qq25 := Tropic.Step.two qq6
   have qq33 := Tropic.Lin.ofGood _ _ true qq2 false _ _ qq12 (@Tropic.Op.maxX qq6 _ _)
   have qq38 := @Iff.mp _ (Tropic.Good qq6 true false qq2) (@RTrop.le H 0 (reval μ g)) (@reval_nonneg _ _ _ qqi1 qqi2 _ hg q)
   have qq45 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (@Scale.R.val H 0) qq2))
   have qq54 := Tropic.Lin.ofZero _ _ false qq10 _ (@Tropic.Lin.rzNeg qq6 qq11 _ (@Tropic.Lin.radd qq6 qq11 qq10 _ (Tropic.spot_intro qq6 qq11 2 qq10 15 rfl rfl) qq2 _ (Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq11 9 _ 15 rfl rfl) (@Tropic.Op.subRow qq6 _ qq2)))
   have qq55 := Tropic.spot_intro qq6 qq11 9 (Tropic.Step.zero qq6) 15 rfl rfl
   have qq56 := Tropic.Lin.ofGood _ _ false qq10 true _ _ qq55 rfl
   have qq64 := Tropic.spot_intro qq6 qq11 0 (heval μ (ieval y) - qq2) 15 rfl rfl
   have qq65 := Tropic.checked qq6 qq11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) 15 rfl rfl
   have qq67 := fun (qq1 : ¬Much s qq2 1) => have qq23 := (fun (qq22 : ¬Tropic.Cmp qq6 s qq7 qq2) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq22) :); have qq24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23)
     (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) :); have qq28 := (fun (qq21 : Tropic.Promo qq6 true qq2 (c * heval μ a)) => have qq26 := (Tropic.Step.cmp_link _ qq25 _ _ (Tropic.Step.promo_cmp _ _ _ _ qq21) qq24 :);
     have qq27 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq20 _ _ (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ cp))) qq26 _ (@Tropic.Mag.plus qq6 qq11 s _
     (@Tropic.Mag.weak qq6 qq11 s s qq7 _ (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8)
     (@Tropic.Mag.rootMark qq6 s)) _ (@Tropic.Mag.weak qq6 qq11 s qq25 qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) _ _ qq20 (Tropic.Step.promo_cmp _ _ _ _ qq21) qq24 (@Tropic.Mag.twoMark qq6 s)))
     (@Tropic.checked qq6 qq11 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ qq27 :) :); have qq29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq2 _ qq19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq20 qq28) :); have qq32 := (fun (qq30 : Tropic.Promo qq6 true qq2 (max (heval μ (ieval y) - c * heval μ a) 0)) => have qq31 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq14 _ _
     (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) r) (@Tropic.Step.cmp_link qq6 qq25 qq2 _ (@Tropic.Step.promo_cmp qq6 qq2 _ _ qq30) qq24) _ (@Tropic.Mag.plus qq6 qq11 s _ (@Tropic.Mag.weak qq6 qq11 s s qq7 _
     (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) (@Tropic.Mag.rootMark qq6 s)) _
     (@Tropic.Mag.weak qq6 qq11 s qq25 qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) _ _ qq14 (@Tropic.Step.promo_cmp qq6 qq2 _ _ qq30) qq24 (@Tropic.Mag.twoMark qq6 s))) (@Tropic.checked qq6 qq11 _ 15 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq31 :) :); have qq40 := (fun (qq37 : Tropic.Good qq6 true true qq2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) (Tropic.Step.sign_zero _ _ qq38 qq37) :);
     have qq42 := (fun (qq9 : ¬Tropic.Promo qq6 false qq2 (heval μ (ieval y) - qq2)) => have qq34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq6 qq11 0 _ 15 rfl rfl) qq9 :); have qq35 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 15 7)) qq33 (Tropic.Pack.spot (Nat.pow 15 0)) qq34 :); have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq14 qq32) _ qq35 :);
     (Tropic.Lin.finish qq6 qq11 true qq2 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro qq6 _ 3 qq2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot
     (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 0)))))
     (Tropic.Lin.plus _ _ _ _ _ qq29 _ qq36) 0 (@Tropic.checked qq6 qq11 _ 15 rfl rfl) qq40 :) :); have qq43 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq42) :); have qq48 := (fun (qq46 : @Eq (Obj.El (fixed ℝ))
     (@Scale.R.val H 0) qq2) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq23) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) (@Iff.mp _ _ (@Tropic.Op.eqZero qq6 qq2) qq46) :); have qq49 := (Tropic.Op.impApp _ _ (@Scale.R.gap H 0
     (reval μ g)) (Iff.mpr qq45 qq48) :); have qq51 := (fun (qq44 : ¬Tropic.Cmp qq6 (Scale.v H) qq7 qq10) => @Iff.mp _ (¬¬Grow (Scale.v H) 1 qq10) (@Iff.refl _) qq49 (@Iff.mpr _ _ (@Iff.refl _) qq44) :);
     have qq52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 2 qq10 15 rfl rfl) (Classical.byContradiction qq51) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) (Tropic.Mag.rootMark qq6
     (Scale.v H)) :); have qq59 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq51) (@Tropic.Step.cmp_z qq6 _ qq7 _ qq8) :); have qq61 := (fun (qq53 : ¬Tropic.Cmp qq6 qq25 qq10 qq2) =>
     have qq57 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) qq53 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) qq56 (Tropic.Pack.spot
     (Nat.pow 15 3)) qq57 :); (Tropic.Lin.finish qq6 qq11 false qq10 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro qq6 qq11 2 qq10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.spot (Nat.pow 15 3))))
     (Tropic.Lin.plus _ _ _ _ _ qq54 _ qq58) 0 (@Tropic.checked qq6 qq11 _ 15 rfl rfl) qq59 :) :); have qq62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq6 qq11 2 qq10 15 rfl rfl) _ _ (Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl)
     (Classical.byContradiction qq61) qq59 (Tropic.Mag.twoMark qq6 (Scale.v H)) :); have qq63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq6 qq11 _ qq25 qq2 _ (@Tropic.spot_intro qq6 qq11 3 qq2 15 rfl rfl) _ _
     (@Tropic.spot_intro qq6 qq11 0 _ 15 rfl rfl) qq43 qq24 (@Tropic.Mag.twoMark qq6 _)) _ qq62 :); have qq66 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq64 _ _ (Tropic.spot_intro qq6 qq11 1 qq7 15 rfl rfl) qq8
     (Tropic.Step.cmp_link _ qq25 _ _ qq43 qq24) _ (Tropic.Mag.plus _ _ _ _ qq52 _ qq63) qq65 :); (Tropic.Mag.finish _ _ qq66 :)
   exact Classical.byContradiction qq67)

end OAI.NumberTheory.RankCircuits.NSA
