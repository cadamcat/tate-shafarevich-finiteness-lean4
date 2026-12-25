-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Geom
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Draw
public import OAI.NumberTheory.EllipticRank.Apex.Register

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Finset

variable {σ I : Type} [Fintype I]

namespace Parts

theorem add_count {d k : ℕ} (i : I) (h : k ≤ d) :
    Fintype.card (Parts I (d-k)) ≤ #{p : Parts I d | k ≤ p i} := by
  let f (p : Parts I (d-k)) : Parts I d :=
    ⟨fun j => p j + if i=j then k else 0, by simp [sum_add_distrib,p.total,h]⟩
  have hi : Function.Injective f := by
    intro p q e
    ext j
    exact add_right_cancel (congrArg (fun a : Parts I d => a j) e)
  rw [←card_univ, ← card_image_of_injective _ hi]
  apply card_le_card
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  simp [f]

variable [Nonempty I]

theorem ratio_le {a : ℝ} {d : ℕ} (ha : 0 ≤ a) (hd : Fintype.card I * a ≤ d+1) :
    Burke.ratio a * Fintype.card (Parts I (d+1)) ≤ (Fintype.card (Parts I d) : ℝ) := by
  let N := Fintype.card I
  have hn : 0 < N := Fintype.card_pos
  have e : (d+1)*Fintype.card (Parts I (d+1)) = (N+d)*Fintype.card (Parts I d) := by
    rw [card,card]
    change (d+1)*(N+(d+1)-1).choose _ = _
    have h := Nat.add_one_mul_choose_eq (N+d-1) d
    rw [show N+d-1+1 = N+d by omega] at h
    simpa [←add_assoc,mul_comm,N] using h.symm
  have r : ratio a ≤ (d+1)/(N+d:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _
                                          let q2 : ℝ := Nat.cast N + Nat.cast d
                                          let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          let q5 := q2⁻¹
                                          have q7 := fun (q3 : 0 < q5) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q5)
                                            (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q3
                                          let q9 : ℝ := Nat.cast (Fintype.card I)
                                          have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast d)
                                          let q11 := RankCircuits.Cash.Proof.pre q9 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          let q12 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11
                                          let q13 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          let q14 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
                                          have q15 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q9) q10 (@RankCircuits.Cash.Proof.aj ℝ q4 q12 q14)
                                          have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q18 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                          have q19 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q16 q17 q18
                                          have q20 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q15 q19
                                          let q21 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q11)
                                            (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q13)
                                          have q22 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q20 (@RankCircuits.Cash.Proof.azl ℝ q4 q21)
                                          have q24 := fun (q8 : q2 ≤ OfNat.ofNat (nat_lit 0)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q22 q8
                                          have q25 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q2)
                                          have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                          have q28 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q29 := @RankCircuits.Cash.Proof.normAdd _ q4 _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q4) (@RankCircuits.Cash.Proof.normOne ℝ q4) q28
                                          have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q31 := @RankCircuits.Cash.Proof.normNeg _ q4 (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ q29 q30
                                          have q32 := @RankCircuits.Cash.Proof.ajs ℝ q4 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q33 := @RankCircuits.Cash.Proof.normSub ℝ q4 q9 (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) q12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q12) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q9) q31 q32
                                          have q34 := @RankCircuits.Cash.Proof.sendGap ℝ q4 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 N rfl hn
                                          have q35 := @RankCircuits.Cash.Proof.certify _ q4 _ _ _ _ q33 q34
                                          have q36 := @RankCircuits.Cash.Proof.right0 ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q12 (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q12 q30 (@RankCircuits.Cash.Proof.azl ℝ q4 q12)
                                          have q37 := @RankCircuits.Cash.Proof.hadd ℝ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                            (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q12) q12 q27 q35 q36
                                          have q38 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18
                                          have q39 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q10 q38 (@RankCircuits.Cash.Proof.azr ℝ q4 q14)
                                          have q40 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 (@RankCircuits.Cash.Rules.natNonneg ℝ q4 d)
                                          have q41 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q37 q40 (@RankCircuits.Cash.Proof.aj ℝ q4 q12 q14)
                                          have q43 := fun (q26 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q21) => have q42 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q26 q41
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ q12 q14 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) q18) :);
                                            (RankCircuits.Cash.Proof.hfalse q42 :)
                                          have q44 := Or.resolve_right (Or.imp q7 q24 (And.left (And.right q25))) q43
                                          have q45 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q18
                                          let q46 := RankCircuits.Cash.Proof.pre a (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          let q47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q46
                                          have q48 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 a) q45 (@RankCircuits.Cash.Proof.azr ℝ q4 q47)
                                          have q49 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 ha
                                          have q50 := @RankCircuits.Cash.Proof.preL _ q4 q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q46)
                                          have q51 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 rfl
                                          have q52 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q44 q49 q51
                                          let q53 := max a 0
                                          let q54 := q53 + 1
                                          let q55 := q54⁻¹
                                          let q56 := RankCircuits.Cash.Proof.pre q55 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have q57 := @RankCircuits.Cash.Proof.preL _ q4 q53 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q56)
                                          have q58 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
                                          have q59 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q53) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q55) q58
                                          have q60 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q4 q53 q54) q59
                                          have q61 := @RankCircuits.Cash.Rules.div_rule ℝ q4 (Nat.cast d + 1) q2
                                          let q62 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          have q63 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q62) (@Eq.refl Bool true)
                                          have q64 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast d) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q62)
                                          have q65 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 (@Eq.refl Bool true)
                                          let q66 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q62
                                          let q67 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q62
                                          let q68 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q67
                                          have q69 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q63 q65 (@RankCircuits.Cash.Proof.aj ℝ q4 q66 q68)
                                          have q70 := @RankCircuits.Cash.Proof.ajs ℝ q4 q14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q71 := @RankCircuits.Cash.Proof.normAdd _ q4 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normOne ℝ q4) q70
                                          have q72 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ q71 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q69
                                          have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q75 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q62
                                          let q76 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q67
                                          have q77 := @RankCircuits.Cash.Proof.both ℝ q4 q66 q68 q75 q76 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q73 q74 q18
                                          have q78 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (Eq.trans q61 q72) q77
                                          let q79 := RankCircuits.Cash.Proof.pre q53 (nat_lit 1) q56
                                          let q80 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q79
                                          have q81 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q75 q80) q76
                                          have q82 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q80 q75) q81
                                          have q83 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q60 q78 q82
                                          have q85 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                          have q86 := @RankCircuits.Cash.Proof.preB _ q4 q5 _ _ _ 1 1 q85
                                          have q87 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                          have q88 := @RankCircuits.Cash.Proof.preL ℝ q4 q5 RankCircuits.Cash.Proof.eps q79 q79 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q79)
                                          have q89 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q88 (@Eq.refl Bool true)
                                          let q90 := RankCircuits.Cash.Proof.pre q5 (nat_lit 2) RankCircuits.Cash.Proof.eps
                                          let q91 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q90
                                          let q92 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) q79
                                          let q93 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q92
                                          have q94 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q87 q89 (@RankCircuits.Cash.Proof.aj ℝ q4 q91 q93)
                                          have q95 := @RankCircuits.Cash.Proof.preR ℝ q4 q5 q79 RankCircuits.Cash.Proof.eps q79 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q79)
                                          have q96 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q95 (@Eq.refl Bool true)
                                          have q97 := @RankCircuits.Cash.Proof.preB _ q4 q55 _ _ _ 1 1 q85
                                          have q98 := @RankCircuits.Cash.Proof.preB _ q4 q53 _ _ _ 1 1 q97
                                          have q99 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q98 (@Eq.refl Bool true)
                                          let q100 := RankCircuits.Cash.Proof.pre q55 2 RankCircuits.Cash.Proof.eps
                                          let q101 := RankCircuits.Cash.Proof.pre q53 (nat_lit 2) q100
                                          let q102 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q101
                                          have q103 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q96 q99 (@RankCircuits.Cash.Proof.ajs ℝ q4 q93 q102)
                                          have q104 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                          let q105 := RankCircuits.Cash.Proof.node q91 q102
                                          let q106 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q92
                                          have q107 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q91 q102) q104 (@RankCircuits.Cash.Proof.aj ℝ q4 q105 q106)
                                          have q108 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q94 q103 q107
                                          have q109 := @RankCircuits.Cash.Proof.preR _ q4 (Nat.cast d) _ _ _ 1 q86
                                          have q110 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q109 (@Eq.refl Bool true)
                                          have q111 := @RankCircuits.Cash.Proof.preR _ q4 (Nat.cast d) _ _ _ 1 q95
                                          have q112 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q111 (@Eq.refl Bool true)
                                          let q113 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q90
                                          let q114 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q113
                                          let q115 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q92
                                          let q116 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q115
                                          have q117 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q110 q112 (@RankCircuits.Cash.Proof.ajs ℝ q4 q114 q116)
                                          let q118 := RankCircuits.Cash.Proof.node q116 q114
                                          have q119 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q105 q106) q118
                                          have q120 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q108 q117 q119
                                          have q121 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast d) _ _ _ 1 q86
                                          have q122 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q121 (@Eq.refl Bool true)
                                          have q123 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast d) _ _ _ 1 q88
                                          have q124 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q123 (@Eq.refl Bool true)
                                          have q125 := @RankCircuits.Cash.Proof.mulR ℝ q4 q75 q80 q76 q114 q116 q118 q122 q124 (@RankCircuits.Cash.Proof.ajs ℝ q4 q114 q116)
                                          have q126 := @RankCircuits.Cash.Proof.preB _ q4 (Nat.cast d) _ _ _ 1 1 q86
                                          have q127 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q126 (@Eq.refl Bool true)
                                          let q128 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 2) q90
                                          let q129 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q128
                                          have q130 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q125 q127 (@RankCircuits.Cash.Proof.ajs ℝ q4 q118 q129)
                                          let q131 := RankCircuits.Cash.Proof.node q106 q129
                                          have q132 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q106 q129) (@RankCircuits.Cash.Proof.aj ℝ q4 q105 q131)
                                          have q133 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q115 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q134 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q113 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q135 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q115
                                          let q136 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q113
                                          have q137 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q133 q134 (@RankCircuits.Cash.Proof.aj ℝ q4 q135 q136)
                                          have q138 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q105 q131) (RankCircuits.Cash.Proof.node q135 q136)
                                          have q139 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q132 q137 q138
                                          have q140 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q120 q130 q139
                                          have q142 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ q4 a 0)
                                          have q143 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q144 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 a) q143
                                          let q145 := RankCircuits.Cash.Proof.pre q53 (nat_lit 1) RankCircuits.Cash.Proof.eps
                                          let q146 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q145
                                          let q147 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q46
                                          have q148 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q53) q144 (@RankCircuits.Cash.Proof.ajs ℝ q4 q146 q147)
                                          have q149 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q148 q142
                                          have q150 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q50 rfl
                                          have q151 := @RankCircuits.Cash.Proof.preL _ q4 q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q145)
                                          have q152 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 rfl
                                          let q153 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) q46
                                          let q154 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q153
                                          let q155 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) q145
                                          let q156 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q155
                                          have q157 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q150 q152 (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q156)
                                          have q158 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast d) _ _ _ 1 q50
                                          have q159 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q158 (@Eq.refl Bool true)
                                          have q160 := @RankCircuits.Cash.Proof.preL _ q4 (Nat.cast d) _ _ _ 1 q151
                                          have q161 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 (@Eq.refl Bool true)
                                          let q162 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q153
                                          let q163 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q162
                                          let q164 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q155
                                          let q165 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q164
                                          have q166 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q159 q161 (@RankCircuits.Cash.Proof.aj ℝ q4 q163 q165)
                                          have q167 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q154 q156) (RankCircuits.Cash.Proof.node q163 q165)
                                          have q168 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q157 q166 q167
                                          have q169 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q14
                                          have q170 := @RankCircuits.Cash.Proof.hadd _ q4 _ _ _ _ _ q27 q40 q169
                                          have q171 := @RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q170 q44 q69
                                          have q172 := @RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q171 q149 q168
                                          have q173 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 rfl
                                          have q174 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q86 rfl
                                          have q175 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 rfl
                                          let q176 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q90
                                          let q177 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q92
                                          have q178 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q174 q175 (@RankCircuits.Cash.Proof.aj ℝ q4 q176 q177)
                                          let q179 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q113
                                          have q180 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q176 q177) q179
                                          have q181 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q178 q173 q180
                                          have q182 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 rfl
                                          have q183 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q121 rfl
                                          have q184 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
                                          let q185 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q115
                                          have q186 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q183 q184 (@RankCircuits.Cash.Proof.ajs ℝ q4 q179 q185)
                                          let q187 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q128
                                          have q188 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q185 q179) q187
                                          have q189 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q186 q182 q188
                                          let q190 := RankCircuits.Cash.Proof.node q177 q187
                                          have q191 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q177 q187) (@RankCircuits.Cash.Proof.aj ℝ q4 q176 q190)
                                          have q192 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q113 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                          let q193 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q113
                                          have q194 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q192 (@RankCircuits.Cash.Proof.aj ℝ q4 q185 q193)
                                          have q195 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q176 q190) (RankCircuits.Cash.Proof.node q185 q193)
                                          have q196 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q191 q194 q195
                                          have q197 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q181 q189 q196
                                          let q199 := RankCircuits.Cash.Proof.node q165 q177
                                          have q200 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q165 q177) (@RankCircuits.Cash.Proof.aj ℝ q4 q199 q187)
                                          let q201 := RankCircuits.Cash.Proof.node q163 q176
                                          let q202 := RankCircuits.Cash.Proof.node q199 q187
                                          have q203 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q163 q176) q200 (@RankCircuits.Cash.Proof.aj ℝ q4 q201 q202)
                                          let q204 := RankCircuits.Cash.Proof.node q154 q185
                                          let q205 := RankCircuits.Cash.Proof.node q156 q193
                                          have q206 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q185) (@RankCircuits.Cash.Proof.aj ℝ q4 q156 q193) (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q205)
                                          have q207 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q201 q202) (RankCircuits.Cash.Proof.node q204 q205)
                                          have q208 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q203 q206 q207
                                          have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q211 := @RankCircuits.Cash.Proof.right1 ℝ q4 q163 q176 q91 RankCircuits.Cash.Proof.z q163 q210 (@RankCircuits.Cash.Proof.azr ℝ q4 q163)
                                          let q212 := RankCircuits.Cash.Proof.node q163 q102
                                          have q213 := @RankCircuits.Cash.Proof.left0 ℝ q4 q91 q102 q201 q163 q212 q211 (@RankCircuits.Cash.Proof.aj ℝ q4 q163 q102)
                                          have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q215 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q92 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q216 := RankCircuits.Cash.Proof.node q165 q93
                                          have q217 := @RankCircuits.Cash.Proof.right1 ℝ q4 q165 q177 q106 q93 q216 q215 (@RankCircuits.Cash.Proof.aj ℝ q4 q165 q93)
                                          have q218 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q217 q214 (@RankCircuits.Cash.Proof.azr ℝ q4 q216)
                                          have q219 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q213 q218 (@RankCircuits.Cash.Proof.aj ℝ q4 q212 q216)
                                          have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q113 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q221 := @RankCircuits.Cash.Proof.right1 ℝ q4 q156 q193 q136 RankCircuits.Cash.Proof.z q156 q220 (@RankCircuits.Cash.Proof.azr ℝ q4 q156)
                                          have q222 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q115 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q223 := RankCircuits.Cash.Proof.node q154 q116
                                          have q224 := @RankCircuits.Cash.Proof.right1 ℝ q4 q154 q185 q135 q116 q223 q222 (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q116)
                                          have q225 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q224 q221 (@RankCircuits.Cash.Proof.aj ℝ q4 q223 q156)
                                          have q226 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q212 q216) (RankCircuits.Cash.Proof.node q223 q156)
                                          have q227 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q219 q225 q226
                                          have q230 := @RankCircuits.Cash.Proof.ajs ℝ q4 q146 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q231 := @RankCircuits.Cash.Proof.normAdd ℝ q4 q53 1 q146 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146) (@RankCircuits.Cash.Proof.normAtom ℝ q4 q53) (@RankCircuits.Cash.Proof.normOne ℝ q4) q230
                                          have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q233 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q30 q232 q18
                                          have q234 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q231 q233
                                          let q235 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q145
                                          let q236 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q235
                                          have q237 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q234 (@RankCircuits.Cash.Proof.azl ℝ q4 q236)
                                          have q239 := fun (q229 : q54 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q237 q229
                                          have q241 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q56) rfl
                                          let q242 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q56
                                          have q243 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q241 q58 (@RankCircuits.Cash.Proof.ajs ℝ q4 q242 q80)
                                          have q244 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ q231 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q55) q243
                                          have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q247 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q79
                                          let q248 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q56
                                          have q249 := @RankCircuits.Cash.Proof.both ℝ q4 q80 q242 q247 q248 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q245 q246 q18
                                          have q250 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q244 q249
                                          have q251 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247
                                          let q252 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q247
                                          have q253 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q251 (@RankCircuits.Cash.Proof.aj ℝ q4 q252 q248)
                                          have q254 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q250 q253
                                          have q256 := fun (q240 : q54 * q55 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q254 q240
                                          have q257 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q4 q54)
                                          have q258 := Or.imp q239 q256 (And.right (And.right (And.right q257)))
                                          have q260 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146
                                          have q261 := @RankCircuits.Cash.Proof.right0 ℝ q4 q147 q146 q47 RankCircuits.Cash.Proof.z q146 q143 (@RankCircuits.Cash.Proof.azl ℝ q4 q146)
                                          have q262 := @RankCircuits.Cash.Proof.hadd ℝ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge q47 (RankCircuits.Cash.Proof.node q147 q146) q146 q49 q149 q261
                                          have q263 := @RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q27 q262 q260
                                          have q264 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q266 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q264 q265 q18
                                          have q268 := fun (q259 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q236) => have q267 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q259 q263 q266 :);
                                            (RankCircuits.Cash.Proof.hfalse q267 :)
                                          have q269 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) (@Eq.refl Bool true)
                                          have q270 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q85 rfl
                                          have q271 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q79) rfl
                                          have q272 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q80
                                          have q273 := @RankCircuits.Cash.Proof.mulL ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                            (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q80 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q80) q270 q271 q272
                                          have q274 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q80) q242
                                          have q275 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q273 q269 q274
                                          have q276 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ (Or.resolve_left q258 q268) q275
                                          have q277 := @RankCircuits.Cash.Proof.preR _ q4 q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q46)
                                          have q278 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q277 rfl
                                          have q279 := @RankCircuits.Cash.Proof.preR _ q4 q55 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q46)
                                          have q280 := @RankCircuits.Cash.Proof.preR _ q4 q53 _ _ _ 1 q279
                                          have q281 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q280 (@Eq.refl Bool true)
                                          let q282 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q153
                                          let q283 := RankCircuits.Cash.Proof.pre q53 (nat_lit 1) (RankCircuits.Cash.Proof.pre q55 (nat_lit 1) q46)
                                          let q284 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q283
                                          have q285 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q278 q281 (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q284)
                                          have q286 := @RankCircuits.Cash.Proof.preR _ q4 q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q145)
                                          have q287 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q286 rfl
                                          have q288 := @RankCircuits.Cash.Proof.preB _ q4 q53 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q56)
                                          have q289 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q288 (@Eq.refl Bool true)
                                          let q290 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q155
                                          let q291 := RankCircuits.Cash.Proof.pre q53 (nat_lit 2) q56
                                          let q292 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q291
                                          have q293 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q287 q289 (@RankCircuits.Cash.Proof.ajs ℝ q4 q290 q292)
                                          let q294 := RankCircuits.Cash.Proof.node q282 q292
                                          let q295 := RankCircuits.Cash.Proof.node q284 q290
                                          have q296 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q292) (@RankCircuits.Cash.Proof.aj ℝ q4 q284 q290) (@RankCircuits.Cash.Proof.aj ℝ q4 q294 q295)
                                          have q297 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q285 q293 q296
                                          have q298 := @RankCircuits.Cash.Proof.preR _ q4 (Nat.cast d) _ _ _ 1 q277
                                          have q299 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q298 (@Eq.refl Bool true)
                                          have q300 := @RankCircuits.Cash.Proof.preR _ q4 (Nat.cast d) _ _ _ 1 q286
                                          have q301 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q300 (@Eq.refl Bool true)
                                          let q302 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q162
                                          let q303 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q164
                                          have q304 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q299 q301 (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q303)
                                          have q305 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q294 q295) (RankCircuits.Cash.Proof.node q302 q303)
                                          have q306 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q297 q304 q305
                                          have q308 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q302
                                          let q309 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q302
                                          let q310 := RankCircuits.Cash.Proof.node q303 q80
                                          have q311 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q308 (@RankCircuits.Cash.Proof.ajs ℝ q4 q80 q303) (@RankCircuits.Cash.Proof.aj ℝ q4 q309 q310)
                                          let q312 := RankCircuits.Cash.Proof.node q295 q242
                                          have q313 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q242 q295) (@RankCircuits.Cash.Proof.aj ℝ q4 q294 q312)
                                          have q314 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q309 q310) (RankCircuits.Cash.Proof.node q294 q312)
                                          have q315 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q311 q313 q314
                                          have q317 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q79) rfl
                                          have q318 := @RankCircuits.Cash.Proof.mulR ℝ q4 q66 q247 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66 q247 (RankCircuits.Cash.Proof.node q66 q247) q63 q317
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q66 q247)
                                          have q319 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q95 rfl
                                          have q320 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q98 rfl
                                          have q321 := @RankCircuits.Cash.Proof.mulR ℝ q4 q66 q247 q247 q93 q102 (RankCircuits.Cash.Proof.node q102 q93) q319 q320 (@RankCircuits.Cash.Proof.ajs ℝ q4 q93 q102)
                                          let q322 := RankCircuits.Cash.Proof.node q102 q66
                                          let q323 := RankCircuits.Cash.Proof.node q93 q247
                                          have q324 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q66 q102) (@RankCircuits.Cash.Proof.ajs ℝ q4 q247 q93) (@RankCircuits.Cash.Proof.aj ℝ q4 q322 q323)
                                          have q325 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q318 q321 q324
                                          have q326 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q67) (@Eq.refl Bool true)
                                          have q327 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q111 rfl
                                          have q328 := @RankCircuits.Cash.Proof.mulL ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247 q68 q68 q116 (RankCircuits.Cash.Proof.node q116 q68) q326 q327
                                            (@RankCircuits.Cash.Proof.ajs ℝ q4 q68 q116)
                                          have q329 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q322 q323) (RankCircuits.Cash.Proof.node q116 q68)
                                          have q330 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q325 q328 q329
                                          have q331 := @RankCircuits.Cash.Proof.preR _ q4 q5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q56)
                                          have q332 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q331 (@Eq.refl Bool true)
                                          have q333 := @RankCircuits.Cash.Proof.preR _ q4 q53 _ _ _ 1 q97
                                          have q334 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q333 (@Eq.refl Bool true)
                                          let q335 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) q56
                                          let q336 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q335
                                          let q337 := RankCircuits.Cash.Proof.pre q53 (nat_lit 1) q100
                                          let q338 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q337
                                          have q339 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q332 q334 (@RankCircuits.Cash.Proof.ajs ℝ q4 q336 q338)
                                          have q340 := @RankCircuits.Cash.Proof.preR _ q4 (Nat.cast d) _ _ _ 1 q331
                                          have q341 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q340 (@Eq.refl Bool true)
                                          let q342 := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) q335
                                          let q343 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q342
                                          have q344 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q338 q336) q343
                                          have q345 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q339 q341 q344
                                          let q346 := RankCircuits.Cash.Proof.node q343 q93
                                          have q347 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q93 q343) (@RankCircuits.Cash.Proof.aj ℝ q4 q346 q247)
                                          let q348 := RankCircuits.Cash.Proof.node q346 q247
                                          have q349 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q347 (@RankCircuits.Cash.Proof.aj ℝ q4 q322 q348)
                                          let q350 := RankCircuits.Cash.Proof.node q116 q338
                                          let q351 := RankCircuits.Cash.Proof.node q336 q68
                                          have q352 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q116 q338) (@RankCircuits.Cash.Proof.ajs ℝ q4 q68 q336) (@RankCircuits.Cash.Proof.aj ℝ q4 q350 q351)
                                          have q353 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q322 q348) (RankCircuits.Cash.Proof.node q350 q351)
                                          have q354 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q349 q352 q353
                                          have q355 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q330 q345 q354
                                          have q356 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ (Or.resolve_left q258 q268) q355
                                          have q357 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q342) (@Eq.refl Bool true)
                                          have q358 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q92) (@Eq.refl Bool true)
                                          let q359 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q342
                                          have q360 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q357 q358 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q177)
                                          let q361 := RankCircuits.Cash.Proof.node q359 q177
                                          have q362 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q360 q271 (@RankCircuits.Cash.Proof.aj ℝ q4 q361 q80)
                                          have q363 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q101) (@Eq.refl Bool true)
                                          have q364 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q62) (@Eq.refl Bool true)
                                          let q365 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q101
                                          have q366 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q363 q364 (@RankCircuits.Cash.Proof.aj ℝ q4 q365 q75)
                                          let q367 := RankCircuits.Cash.Proof.node q365 q75
                                          let q368 := RankCircuits.Cash.Proof.node q361 q80
                                          have q369 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q366 q362 (@RankCircuits.Cash.Proof.aj ℝ q4 q367 q368)
                                          have q370 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q115) (@Eq.refl Bool true)
                                          have q371 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q337) (@Eq.refl Bool true)
                                          let q372 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q337
                                          have q373 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q370 q371 (@RankCircuits.Cash.Proof.aj ℝ q4 q185 q372)
                                          have q374 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q335) (@Eq.refl Bool true)
                                          have q375 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q67) (@Eq.refl Bool true)
                                          let q376 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q335
                                          have q377 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q374 q375 (@RankCircuits.Cash.Proof.aj ℝ q4 q376 q76)
                                          let q378 := RankCircuits.Cash.Proof.node q185 q372
                                          let q379 := RankCircuits.Cash.Proof.node q376 q76
                                          have q380 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q373 q377 (@RankCircuits.Cash.Proof.aj ℝ q4 q378 q379)
                                          let q381 := RankCircuits.Cash.Proof.node q367 q368
                                          have q382 := @RankCircuits.Cash.Proof.aj ℝ q4 q381 (RankCircuits.Cash.Proof.node q378 q379)
                                          have q383 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q369 q380 q382
                                          have q384 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ q356 q383
                                          have q385 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q79 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                          let q386 := RankCircuits.Cash.Proof.node q303 q359
                                          have q387 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q303 q359) (@RankCircuits.Cash.Proof.aj ℝ q4 q386 q177)
                                          let q388 := RankCircuits.Cash.Proof.node q386 q177
                                          let q389 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } q79
                                          have q390 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q387 q385 (@RankCircuits.Cash.Proof.aj ℝ q4 q388 q389)
                                          let q391 := RankCircuits.Cash.Proof.node q309 q367
                                          let q392 := RankCircuits.Cash.Proof.node q388 q389
                                          have q393 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q309 q367) q390 (@RankCircuits.Cash.Proof.aj ℝ q4 q391 q392)
                                          let q394 := RankCircuits.Cash.Proof.node q290 q376
                                          have q395 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q290 q376) (@RankCircuits.Cash.Proof.aj ℝ q4 q284 q394)
                                          let q396 := RankCircuits.Cash.Proof.node q284 q394
                                          have q397 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q395 (@RankCircuits.Cash.Proof.aj ℝ q4 q396 q76)
                                          let q398 := RankCircuits.Cash.Proof.node q396 q76
                                          have q399 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q397 (@RankCircuits.Cash.Proof.aj ℝ q4 q398 q242)
                                          let q400 := RankCircuits.Cash.Proof.node q282 q185
                                          let q401 := RankCircuits.Cash.Proof.node q372 q292
                                          have q402 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q185) (@RankCircuits.Cash.Proof.ajs ℝ q4 q292 q372) (@RankCircuits.Cash.Proof.aj ℝ q4 q400 q401)
                                          let q403 := RankCircuits.Cash.Proof.node q400 q401
                                          let q404 := RankCircuits.Cash.Proof.node q398 q242
                                          have q405 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q402 q399 (@RankCircuits.Cash.Proof.aj ℝ q4 q403 q404)
                                          have q406 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q391 q392) (RankCircuits.Cash.Proof.node q403 q404)
                                          have q407 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q393 q405 q406
                                          have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q410 := @RankCircuits.Cash.Proof.right0 ℝ q4 q303 q359 q165 RankCircuits.Cash.Proof.z q359 q409 (@RankCircuits.Cash.Proof.azl ℝ q4 q359)
                                          have q411 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q412 := @RankCircuits.Cash.Proof.both ℝ q4 q165 q93 q386 q177 q359 RankCircuits.Cash.Proof.z q359 q410 q411 (@RankCircuits.Cash.Proof.azr ℝ q4 q359)
                                          let q413 := RankCircuits.Cash.Proof.node q359 q389
                                          have q414 := @RankCircuits.Cash.Proof.right0 ℝ q4 q388 q389 q216 q359 q413 q412 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q389)
                                          have q415 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q416 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q417 := @RankCircuits.Cash.Proof.right1 ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q302 q163 RankCircuits.Cash.Proof.z (RankCircuits.Cash.Proof.leaf
                                            ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q415 q416
                                          have q418 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q419 := @RankCircuits.Cash.Proof.right0 ℝ q4 q365 q75 q102 RankCircuits.Cash.Proof.z q75 q418 (@RankCircuits.Cash.Proof.azl ℝ q4 q75)
                                          have q420 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75
                                          let q421 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q75
                                          have q422 := @RankCircuits.Cash.Proof.both ℝ q4 q163 q102 q309 q367 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75 q421 q417 q419 q420
                                          have q423 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q422 q414 (@RankCircuits.Cash.Proof.aj ℝ q4 q421 q413)
                                          have q424 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q425 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q426 := @RankCircuits.Cash.Proof.both ℝ q4 q154 q116 q282 q185 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q424 q425 q18
                                          have q427 := @RankCircuits.Cash.Proof.right0 ℝ q4 q400 q401 q223 RankCircuits.Cash.Proof.z q401 q426 (@RankCircuits.Cash.Proof.azl ℝ q4 q401)
                                          have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q429 := @RankCircuits.Cash.Proof.right0 ℝ q4 q290 q376 q156 RankCircuits.Cash.Proof.z q376 q428 (@RankCircuits.Cash.Proof.azl ℝ q4 q376)
                                          let q430 := RankCircuits.Cash.Proof.node q284 q376
                                          have q431 := @RankCircuits.Cash.Proof.right1 ℝ q4 q284 q394 q156 q376 q430 q429 (@RankCircuits.Cash.Proof.aj ℝ q4 q284 q376)
                                          have q432 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q431 (@RankCircuits.Cash.Proof.aj ℝ q4 q430 q76)
                                          let q433 := RankCircuits.Cash.Proof.node q430 q76
                                          have q434 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.aj ℝ q4 q433 q242)
                                          let q435 := RankCircuits.Cash.Proof.node q433 q242
                                          have q436 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q427 q434 (@RankCircuits.Cash.Proof.aj ℝ q4 q401 q435)
                                          have q437 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q421 q413) (RankCircuits.Cash.Proof.node q401 q435)
                                          have q438 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q423 q436 q437
                                          have q440 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q298 rfl
                                          have q441 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q277 rfl
                                          have q442 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
                                          let q443 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q283
                                          have q444 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q441 q442 (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q443)
                                          have q445 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q154 q443) q163
                                          have q446 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q444 q440 q445
                                          have q448 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
                                          have q449 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q79) rfl
                                          have q450 := @RankCircuits.Cash.Proof.mulL ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                            (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247 q252 q448 q449 q251
                                          have q451 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q145) rfl
                                          have q452 := @RankCircuits.Cash.Proof.preB _ q4 q53 _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q56)
                                          have q453 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q452 (@Eq.refl Bool true)
                                          let q454 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q291
                                          have q455 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q451 q453 (@RankCircuits.Cash.Proof.ajs ℝ q4 q146 q454)
                                          have q456 := @RankCircuits.Cash.Proof.aj ℝ q4 q252 (RankCircuits.Cash.Proof.node q454 q146)
                                          have q457 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q450 q455 q456
                                          have q458 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q56) rfl
                                          have q459 := @RankCircuits.Cash.Proof.preR _ q4 q53 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q56)
                                          have q460 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q459 (@Eq.refl Bool true)
                                          have q461 := @RankCircuits.Cash.Proof.mulR ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q146 q248 q248 q247 (RankCircuits.Cash.Proof.node q247 q248) q458 q460
                                            (@RankCircuits.Cash.Proof.ajs ℝ q4 q248 q247)
                                          have q462 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q79 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
                                          let q463 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } q79
                                          have q464 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q463
                                          have q465 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q462 q464
                                          let q466 := RankCircuits.Cash.Proof.node q146 q248
                                          have q467 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q146 q248) (@RankCircuits.Cash.Proof.aj ℝ q4 q454 q466)
                                          let q468 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q463
                                          have q469 := @RankCircuits.Cash.Proof.aj ℝ q4 q468 (RankCircuits.Cash.Proof.node q454 q466)
                                          have q470 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q465 q467 q469
                                          have q471 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q457 q461 q470
                                          have q472 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ (Or.resolve_left q258 q268) q471
                                          have q473 := @RankCircuits.Cash.Proof.preL _ q4 q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q46)
                                          have q474 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q473 rfl
                                          have q475 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q9) (@RankCircuits.Cash.Proof.normAtom ℝ q4 a) q474
                                          have q476 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre q9 1 q46) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q477 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q475 q476
                                          let q478 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre q9 (nat_lit 1) q46)
                                          have q479 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q478 q14)
                                          have q480 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q14 q478) q479
                                          have q481 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ q71 q477 q480
                                          have q482 := @RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ q481 hd
                                          have q483 := @RankCircuits.Cash.Proof.preL _ q4 q9 _ _ _ 1 q277
                                          have q484 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q483 (@Eq.refl Bool true)
                                          let q485 := RankCircuits.Cash.Proof.pre q9 (nat_lit 1) q153
                                          let q486 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q485
                                          have q487 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q484 q65 (@RankCircuits.Cash.Proof.ajs ℝ q4 q486 q68)
                                          have q488 := @RankCircuits.Cash.Proof.aj ℝ q4 q66 (RankCircuits.Cash.Proof.node q68 q486)
                                          have q489 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q63 q487 q488
                                          have q490 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q482 q44 q489
                                          have q491 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66
                                          let q492 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q66
                                          have q493 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ q491 (@RankCircuits.Cash.Proof.aj ℝ q4 q492 q463)
                                          let q494 := RankCircuits.Cash.Proof.node q486 q466
                                          have q495 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q466 q486) (@RankCircuits.Cash.Proof.aj ℝ q4 q68 q494)
                                          let q496 := RankCircuits.Cash.Proof.node q68 q494
                                          have q497 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q495 (@RankCircuits.Cash.Proof.aj ℝ q4 q454 q496)
                                          have q498 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q492 q463) (RankCircuits.Cash.Proof.node q454 q496)
                                          have q499 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q493 q497 q498
                                          have q500 := @RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q472 q490 q499
                                          have q501 := @RankCircuits.Cash.Proof.ajs ℝ q4 q163 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          let q502 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q163
                                          have q503 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q501 (@RankCircuits.Cash.Proof.aj ℝ q4 q502 q66)
                                          let q504 := RankCircuits.Cash.Proof.node q502 q66
                                          have q505 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q503 (@RankCircuits.Cash.Proof.aj ℝ q4 q504 q463)
                                          let q506 := RankCircuits.Cash.Proof.node q443 q68
                                          have q507 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q68) (@RankCircuits.Cash.Proof.aj ℝ q4 q506 q494)
                                          let q508 := RankCircuits.Cash.Proof.node q154 q454
                                          let q509 := RankCircuits.Cash.Proof.node q506 q494
                                          have q510 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q454) q507 (@RankCircuits.Cash.Proof.aj ℝ q4 q508 q509)
                                          have q511 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q504 q463) (RankCircuits.Cash.Proof.node q508 q509)
                                          have q512 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q505 q510 q511
                                          have q515 := @RankCircuits.Cash.Proof.normSub ℝ q4 q55 0 q242 RankCircuits.Cash.Proof.z q242 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q55) q38 (@RankCircuits.Cash.Proof.azr ℝ q4 q242)
                                          have q517 := fun (q514 : 0 < q55) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q515 q514
                                          have q520 := fun (q518 : q54 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q237 q518
                                          have q523 := fun (q521 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q236) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q236 _ _ q521 q263 q266)
                                          have q524 := Or.resolve_right (Or.imp q517 q520 (And.left (And.right q257))) q523
                                          have q525 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q340 rfl
                                          have q526 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q331 rfl
                                          have q527 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 rfl
                                          have q528 := @RankCircuits.Cash.Proof.mulR ℝ q4 q75 q80 q242 q336 q338 (RankCircuits.Cash.Proof.node q338 q336) q526 q527 (@RankCircuits.Cash.Proof.ajs ℝ q4 q336 q338)
                                          have q529 := @RankCircuits.Cash.Proof.mulR _ q4 _ _ _ _ _ _ q528 q525 q344
                                          have q533 := fun (q531 : max a 0 = a) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ a q53 q47 q235 _
                                            (@RankCircuits.Cash.Proof.normAtom ℝ q4 a) (@RankCircuits.Cash.Proof.normNeg ℝ _ q53 q146 q235 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q53) q232) (@RankCircuits.Cash.Proof.aj ℝ _ q47 q235)) q531
                                          have q535 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 q53) q232
                                          have q536 := @RankCircuits.Cash.Proof.normSub ℝ q4 0 q53 RankCircuits.Cash.Proof.z q235 q235 (@RankCircuits.Cash.Proof.normZero ℝ q4) q535 (@RankCircuits.Cash.Proof.azl ℝ q4 q235)
                                          have q538 := fun (q534 : max a 0 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q536 q534
                                          have q539 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ q4 a 0)
                                          let q541 := RankCircuits.Cash.Proof.node q302 q91
                                          have q542 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q91) (@RankCircuits.Cash.Proof.aj ℝ q4 q541 q102)
                                          let q543 := RankCircuits.Cash.Proof.node q541 q102
                                          have q544 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.aj ℝ q4 q543 q131)
                                          let q545 := RankCircuits.Cash.Proof.node q282 q135
                                          have q546 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q135) (@RankCircuits.Cash.Proof.aj ℝ q4 q545 q136)
                                          have q547 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q543 q131) (RankCircuits.Cash.Proof.node q545 q136)
                                          have q548 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q544 q546 q547
                                          have q549 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
                                          have q550 := @RankCircuits.Cash.Proof.mulL ℝ q4 q66 q68 q47 q282 q302 (RankCircuits.Cash.Proof.node q302 q282) q51 q549 (@RankCircuits.Cash.Proof.ajs ℝ q4 q282 q302)
                                          have q551 := @RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q171 q49 q550
                                          have q553 := @RankCircuits.Cash.Proof.mulL ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q247 q66 q66 q93 (RankCircuits.Cash.Proof.node q66 q93) q63 q319
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q66 q93)
                                          have q554 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q66 q93) q336
                                          have q555 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q553 q332 q554
                                          have q556 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ (Or.resolve_left q258 q268) q555
                                          have q557 := @RankCircuits.Cash.Proof.right1 ℝ q4 q165 q177 q93 RankCircuits.Cash.Proof.z q165 q411 (@RankCircuits.Cash.Proof.azr ℝ q4 q165)
                                          let q558 := RankCircuits.Cash.Proof.node q165 q187
                                          have q559 := @RankCircuits.Cash.Proof.right0 ℝ q4 q199 q187 q93 q165 q558 q557 (@RankCircuits.Cash.Proof.aj ℝ q4 q165 q187)
                                          let q560 := RankCircuits.Cash.Proof.node q201 q66
                                          have q561 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q66 q201) q559 (@RankCircuits.Cash.Proof.aj ℝ q4 q560 q558)
                                          let q562 := RankCircuits.Cash.Proof.node q156 q336
                                          have q563 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q336 q156) (@RankCircuits.Cash.Proof.aj ℝ q4 q562 q193)
                                          let q564 := RankCircuits.Cash.Proof.node q562 q193
                                          have q565 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q563 (@RankCircuits.Cash.Proof.aj ℝ q4 q204 q564)
                                          have q566 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q560 q558) (RankCircuits.Cash.Proof.node q204 q564)
                                          have q567 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q561 q565 q566
                                          have q569 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q570 := @RankCircuits.Cash.Proof.both ℝ q4 q302 q91 q163 q176 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q569 q210 q18
                                          have q571 := @RankCircuits.Cash.Proof.both ℝ q4 q541 q102 q201 q66 RankCircuits.Cash.Proof.z q322 q322 q570 (@RankCircuits.Cash.Proof.aj ℝ q4 q102 q66) (@RankCircuits.Cash.Proof.azl ℝ q4 q322)
                                          let q572 := RankCircuits.Cash.Proof.node q165 q106
                                          have q573 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q106 q165) q214 (@RankCircuits.Cash.Proof.azr ℝ q4 q572)
                                          have q574 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q571 q573 (@RankCircuits.Cash.Proof.aj ℝ q4 q322 q572)
                                          have q575 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q153 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q576 := @RankCircuits.Cash.Proof.both ℝ q4 q282 q135 q154 q185 RankCircuits.Cash.Proof.z q116 q116 q575 q222 (@RankCircuits.Cash.Proof.azl ℝ q4 q116)
                                          have q577 := @RankCircuits.Cash.Proof.right1 ℝ q4 q562 q193 q136 RankCircuits.Cash.Proof.z q562 q220 (@RankCircuits.Cash.Proof.azr ℝ q4 q562)
                                          have q578 := @RankCircuits.Cash.Proof.both ℝ q4 q545 q136 q204 q564 q116 q562 (RankCircuits.Cash.Proof.node q116 q562) q576 q577 (@RankCircuits.Cash.Proof.aj ℝ q4 q116 q562)
                                          have q579 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q322 q572) (RankCircuits.Cash.Proof.node q116 q562)
                                          have q580 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q574 q578 q579
                                          have q582 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                                          have q583 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 rfl
                                          have q584 := @RankCircuits.Cash.Proof.mulL ℝ q4 q66 q68 q66 q91 q114 (RankCircuits.Cash.Proof.node q91 q114) q582 q583 (@RankCircuits.Cash.Proof.aj ℝ q4 q91 q114)
                                          have q585 := @RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q171 q44 q584
                                          have q586 := @RankCircuits.Cash.Proof.left0 ℝ q4 q302 q303 q91 q541 (RankCircuits.Cash.Proof.node q541 q303) (@RankCircuits.Cash.Proof.aj ℝ q4 q302 q91) (@RankCircuits.Cash.Proof.aj ℝ q4 q541 q303)
                                          let q587 := RankCircuits.Cash.Proof.node q295 q114
                                          have q588 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q295 q114) (@RankCircuits.Cash.Proof.aj ℝ q4 q294 q587)
                                          have q589 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q541 q303) (RankCircuits.Cash.Proof.node q294 q587)
                                          have q590 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q586 q588 q589
                                          have q592 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q541
                                          let q593 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q541
                                          have q594 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q592 (@RankCircuits.Cash.Proof.ajs ℝ q4 q80 q303) (@RankCircuits.Cash.Proof.aj ℝ q4 q593 q310)
                                          let q595 := RankCircuits.Cash.Proof.node q242 q114
                                          have q596 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q242 q114) (@RankCircuits.Cash.Proof.aj ℝ q4 q295 q595)
                                          let q597 := RankCircuits.Cash.Proof.node q295 q595
                                          have q598 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q596 (@RankCircuits.Cash.Proof.aj ℝ q4 q294 q597)
                                          have q599 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q593 q310) (RankCircuits.Cash.Proof.node q294 q597)
                                          have q600 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q594 q598 q599
                                          have q602 := @RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q40 q44 q65
                                          have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q604 := @RankCircuits.Cash.Proof.left1 ℝ q4 q376 q76 q68 RankCircuits.Cash.Proof.z q376 q603 (@RankCircuits.Cash.Proof.azr ℝ q4 q376)
                                          have q605 := @RankCircuits.Cash.Proof.left1 ℝ q4 q378 q379 q68 q376 (RankCircuits.Cash.Proof.node q378 q376) q604 (@RankCircuits.Cash.Proof.aj ℝ q4 q378 q376)
                                          have q606 := @RankCircuits.Cash.Proof.aj ℝ q4 q381 (RankCircuits.Cash.Proof.node q378 q376)
                                          have q607 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q605 q606
                                          have q608 := @RankCircuits.Cash.Proof.hadd ℝ q4 RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node q381 (RankCircuits.Cash.Proof.node q378 q379)) q68
                                            (RankCircuits.Cash.Proof.node q381 (RankCircuits.Cash.Proof.node q378 q376)) q384 q602 q607
                                          let q609 := RankCircuits.Cash.Proof.node q593 q367
                                          have q610 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q593 q367) q390 (@RankCircuits.Cash.Proof.aj ℝ q4 q609 q392)
                                          let q611 := RankCircuits.Cash.Proof.node q396 q595
                                          have q612 := @RankCircuits.Cash.Proof.left0 ℝ q4 q295 q595 q376 q396 q611 q395 (@RankCircuits.Cash.Proof.aj ℝ q4 q396 q595)
                                          have q613 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q402 q612 (@RankCircuits.Cash.Proof.aj ℝ q4 q403 q611)
                                          have q614 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q609 q392) (RankCircuits.Cash.Proof.node q403 q611)
                                          have q615 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q610 q613 q614
                                          have q617 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q418 q73 q18
                                          have q618 := @RankCircuits.Cash.Proof.right1 ℝ q4 q593 q367 q322 RankCircuits.Cash.Proof.z q593 q617 (@RankCircuits.Cash.Proof.azr ℝ q4 q593)
                                          let q619 := RankCircuits.Cash.Proof.node q359 q93
                                          have q620 := @RankCircuits.Cash.Proof.both ℝ q4 q165 q106 q386 q177 q359 q93 q619 q410 q215 (@RankCircuits.Cash.Proof.aj ℝ q4 q359 q93)
                                          have q621 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q620 (@RankCircuits.Cash.Proof.aj ℝ q4 q619 q389)
                                          let q622 := RankCircuits.Cash.Proof.node q619 q389
                                          have q623 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q618 q621 (@RankCircuits.Cash.Proof.aj ℝ q4 q593 q622)
                                          have q624 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q335 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q625 := @RankCircuits.Cash.Proof.both ℝ q4 q156 q336 q290 q376 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q428 q624 q18
                                          have q626 := @RankCircuits.Cash.Proof.right1 ℝ q4 q284 q394 q562 RankCircuits.Cash.Proof.z q284 q625 (@RankCircuits.Cash.Proof.azr ℝ q4 q284)
                                          let q627 := RankCircuits.Cash.Proof.node q284 q595
                                          have q628 := @RankCircuits.Cash.Proof.right0 ℝ q4 q396 q595 q562 q284 q627 q626 (@RankCircuits.Cash.Proof.aj ℝ q4 q284 q595)
                                          have q629 := @RankCircuits.Cash.Proof.right1 ℝ q4 q282 q185 q116 RankCircuits.Cash.Proof.z q282 q425 (@RankCircuits.Cash.Proof.azr ℝ q4 q282)
                                          let q630 := RankCircuits.Cash.Proof.node q282 q401
                                          have q631 := @RankCircuits.Cash.Proof.right0 ℝ q4 q400 q401 q116 q282 q630 q629 (@RankCircuits.Cash.Proof.aj ℝ q4 q282 q401)
                                          have q632 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q631 q628 (@RankCircuits.Cash.Proof.aj ℝ q4 q630 q627)
                                          have q633 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q593 q622) (RankCircuits.Cash.Proof.node q630 q627)
                                          have q634 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q623 q632 q633
                                          have q637 := @RankCircuits.Cash.Proof.right0 ℝ q4 q176 q177 q163 q201 (RankCircuits.Cash.Proof.node q201 q177) (@RankCircuits.Cash.Proof.aj ℝ q4 q163 q176)
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q201 q177)
                                          let q638 := RankCircuits.Cash.Proof.node q443 q179
                                          have q639 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q179) (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q638)
                                          have q640 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q201 q177) (RankCircuits.Cash.Proof.node q154 q638)
                                          have q641 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q637 q639 q640
                                          have q643 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
                                          have q644 := @RankCircuits.Cash.Proof.hmul ℝ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt q242 q66 q376 q524 q44 q643
                                          let q645 := RankCircuits.Cash.Proof.node q376 q466
                                          have q646 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q376 q466) (@RankCircuits.Cash.Proof.aj ℝ q4 q454 q645)
                                          have q647 := @RankCircuits.Cash.Proof.aj ℝ q4 q468 (RankCircuits.Cash.Proof.node q454 q645)
                                          have q648 := @RankCircuits.Cash.Proof.right1 _ q4 _ _ _ _ _ q646 q647
                                          have q649 := @RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q644 q472 q648
                                          have q650 := @RankCircuits.Cash.Proof.ajs ℝ q4 q201 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          let q651 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q201
                                          let q652 := RankCircuits.Cash.Proof.node q177 q463
                                          have q653 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q650 (@RankCircuits.Cash.Proof.aj ℝ q4 q177 q463) (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q652)
                                          let q654 := RankCircuits.Cash.Proof.node q443 q376
                                          let q655 := RankCircuits.Cash.Proof.node q466 q179
                                          have q656 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q376) (@RankCircuits.Cash.Proof.ajs ℝ q4 q179 q466) (@RankCircuits.Cash.Proof.aj ℝ q4 q654 q655)
                                          let q657 := RankCircuits.Cash.Proof.node q654 q655
                                          have q658 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q454) q656 (@RankCircuits.Cash.Proof.aj ℝ q4 q508 q657)
                                          have q659 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q651 q652) (RankCircuits.Cash.Proof.node q508 q657)
                                          have q660 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q653 q658 q659
                                          let q662 := RankCircuits.Cash.Proof.node q338 q454
                                          have q663 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q454 q338) (@RankCircuits.Cash.Proof.aj ℝ q4 q154 q662)
                                          have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q335 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q665 := @RankCircuits.Cash.Proof.left1 ℝ q4 q443 q376 q336 RankCircuits.Cash.Proof.z q443 q664 (@RankCircuits.Cash.Proof.azr ℝ q4 q443)
                                          let q666 := RankCircuits.Cash.Proof.node q443 q655
                                          have q667 := @RankCircuits.Cash.Proof.left0 ℝ q4 q654 q655 q336 q443 q666 q665 (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q655)
                                          let q668 := RankCircuits.Cash.Proof.node q154 q662
                                          have q669 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q663 q667 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q666)
                                          let q670 := RankCircuits.Cash.Proof.node q343 q177
                                          have q671 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q177 q343) (@RankCircuits.Cash.Proof.aj ℝ q4 q670 q463)
                                          let q672 := RankCircuits.Cash.Proof.node q670 q463
                                          have q673 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q671 (@RankCircuits.Cash.Proof.aj ℝ q4 q651 q672)
                                          have q674 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q651 q672) (RankCircuits.Cash.Proof.node q668 q666)
                                          have q675 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q673 q669 q674
                                          have q677 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q264 q570 q18
                                          have q678 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q342 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q679 := @RankCircuits.Cash.Proof.both ℝ q4 q359 q93 q343 q177 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q678 q411 q18
                                          have q680 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q79 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q681 := @RankCircuits.Cash.Proof.both ℝ q4 q619 q389 q670 q463 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q679 q680 q18
                                          have q682 := @RankCircuits.Cash.Proof.both ℝ q4 q593 q622 q651 q672 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q677 q681 q18
                                          have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q337 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q684 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q291 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q685 := @RankCircuits.Cash.Proof.both ℝ q4 q372 q292 q338 q454 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q683 q684 q18
                                          have q686 := @RankCircuits.Cash.Proof.both ℝ q4 q282 q401 q154 q662 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q575 q685 q18
                                          have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q283 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q688 := @RankCircuits.Cash.Proof.right1 ℝ q4 q146 q248 q242 RankCircuits.Cash.Proof.z q146 q246 (@RankCircuits.Cash.Proof.azr ℝ q4 q146)
                                          have q689 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q690 := @RankCircuits.Cash.Proof.both ℝ q4 q242 q114 q466 q179 q146 RankCircuits.Cash.Proof.z q146 q688 q689 (@RankCircuits.Cash.Proof.azr ℝ q4 q146)
                                          have q691 := @RankCircuits.Cash.Proof.both ℝ q4 q284 q595 q443 q655 RankCircuits.Cash.Proof.z q146 q146 q687 q690 (@RankCircuits.Cash.Proof.azl ℝ q4 q146)
                                          have q692 := @RankCircuits.Cash.Proof.both ℝ q4 q630 q627 q668 q666 RankCircuits.Cash.Proof.z q146 q146 q686 q691 (@RankCircuits.Cash.Proof.azl ℝ q4 q146)
                                          have q693 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q682 q692 (@RankCircuits.Cash.Proof.azl ℝ q4 q146)
                                          let q698 := RankCircuits.Cash.Proof.node q338 q47
                                          let q699 := RankCircuits.Cash.Proof.node q336 q235
                                          have q700 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q338 q47) (@RankCircuits.Cash.Proof.aj ℝ q4 q336 q235) (@RankCircuits.Cash.Proof.aj ℝ q4 q698 q699)
                                          have q701 := @RankCircuits.Cash.Proof.aj ℝ q4 q343 (RankCircuits.Cash.Proof.node q698 q699)
                                          have q702 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q700 q701
                                          have q706 := fun (q704 : q2 = OfNat.ofNat (nat_lit 0)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q22 q704
                                          have q708 := @RankCircuits.Cash.Proof.preL _ q4 q9 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q4 q62)
                                          have q709 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q708 (@Eq.refl Bool true)
                                          let q710 := RankCircuits.Cash.Proof.pre q9 (nat_lit 1) q62
                                          have q711 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q710) q68
                                          have q712 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q709 q65 q711
                                          have q713 := @RankCircuits.Cash.Proof.normMul _ q4 _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q4 q5) q712
                                          have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q710 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q715 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q710
                                          have q716 := @RankCircuits.Cash.Proof.both ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q710) q68 q715 q76 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q714 q74 q18
                                          have q717 := @RankCircuits.Cash.Proof.normNeg _ q4 _ _ _ q713 q716
                                          have q718 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q715
                                          have q719 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q715) q76
                                          have q720 := @RankCircuits.Cash.Proof.right0 _ q4 _ _ _ _ _ q718 q719
                                          have q721 := @RankCircuits.Cash.Proof.normSub _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q717 q720
                                          have q723 := fun (q707 : q2 * q5 = OfNat.ofNat (nat_lit 1)) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q721 q707
                                          have q724 := Or.imp q706 q723 (And.right (And.right (And.right q25)))
                                          have q727 := fun (q725 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q21) => RankCircuits.Cash.Proof.hfalse (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ q21 _ _ q725 q41
                                            (@RankCircuits.Cash.Proof.both ℝ _ _ _ q12 q14 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) q18))
                                          have q728 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q158 rfl
                                          have q729 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q4 q46) rfl
                                          have q730 := @RankCircuits.Cash.Proof.preL _ q4 q9 _ _ _ 1 q50
                                          have q731 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q730 (@Eq.refl Bool true)
                                          have q732 := @RankCircuits.Cash.Proof.mulL ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q715 q47 q47 q486 (RankCircuits.Cash.Proof.node q47 q486) q729 q731
                                            (@RankCircuits.Cash.Proof.aj ℝ q4 q47 q486)
                                          have q733 := @RankCircuits.Cash.Proof.ajs ℝ q4 (RankCircuits.Cash.Proof.node q47 q486) q163
                                          have q734 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q732 q728 q733
                                          have q735 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ (Or.resolve_left q724 q727) q734
                                          have q736 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q162) (@Eq.refl Bool true)
                                          have q737 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q46) rfl
                                          have q738 := @RankCircuits.Cash.Proof.mLeaf _ q4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q485) (@Eq.refl Bool true)
                                          let q739 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q485
                                          have q740 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q737 q738 (@RankCircuits.Cash.Proof.aj ℝ q4 q147 q739)
                                          have q741 := @RankCircuits.Cash.Proof.aj ℝ q4 q302 (RankCircuits.Cash.Proof.node q147 q739)
                                          have q742 := @RankCircuits.Cash.Proof.mulL _ q4 _ _ _ _ _ _ q736 q740 q741
                                          have q743 := @RankCircuits.Cash.Proof.heqMul _ q4 _ _ _ q735 q742
                                          have q744 := @RankCircuits.Cash.Proof.left1 ℝ q4 q338 q47 q147 RankCircuits.Cash.Proof.z q338 q143 (@RankCircuits.Cash.Proof.azr ℝ q4 q338)
                                          let q745 := RankCircuits.Cash.Proof.node q739 q235
                                          have q746 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q235 q739) (@RankCircuits.Cash.Proof.aj ℝ q4 q336 q745)
                                          let q747 := RankCircuits.Cash.Proof.node q336 q745
                                          have q748 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q744 q746 (@RankCircuits.Cash.Proof.aj ℝ q4 q338 q747)
                                          have q749 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q302 q343) (RankCircuits.Cash.Proof.node q338 q747)
                                          have q750 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q4 q343 q302) q748 q749
                                          have q752 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                          have q753 := @RankCircuits.Cash.Proof.left1 _ q4 _ _ _ _ _ q415 q752
                                          have q754 := @RankCircuits.Cash.Proof.left0 ℝ q4 q502 q66 q302 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q492 q753 q491
                                          let q755 := RankCircuits.Cash.Proof.node q343 q463
                                          have q756 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.ajs ℝ q4 q463 q343) (@RankCircuits.Cash.Proof.aj ℝ q4 q492 q755)
                                          have q757 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q485 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q758 := @RankCircuits.Cash.Proof.left0 ℝ q4 q146 q248 q235 RankCircuits.Cash.Proof.z q248 q232 (@RankCircuits.Cash.Proof.azl ℝ q4 q248)
                                          have q759 := @RankCircuits.Cash.Proof.both ℝ q4 q486 q466 q739 q235 RankCircuits.Cash.Proof.z q248 q248 q757 q758 (@RankCircuits.Cash.Proof.azl ℝ q4 q248)
                                          let q760 := RankCircuits.Cash.Proof.node q443 q336
                                          have q761 := @RankCircuits.Cash.Proof.left0 _ q4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q4 q443 q336) (@RankCircuits.Cash.Proof.aj ℝ q4 q760 q68)
                                          let q762 := RankCircuits.Cash.Proof.node q760 q68
                                          have q763 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q761 q759 (@RankCircuits.Cash.Proof.aj ℝ q4 q762 q248)
                                          let q764 := RankCircuits.Cash.Proof.node q762 q248
                                          have q765 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q663 q763 (@RankCircuits.Cash.Proof.aj ℝ q4 q668 q764)
                                          have q766 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q492 q755) (RankCircuits.Cash.Proof.node q668 q764)
                                          have q767 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q756 q765 q766
                                          have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q770 := @RankCircuits.Cash.Proof.both ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q75 (RankCircuits.Cash.Proof.leaf
                                            ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q66 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q264 q769 q18
                                          have q771 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q678 q680 q18
                                          have q772 := @RankCircuits.Cash.Proof.both ℝ q4 q421 q413 q492 q755 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q770 q771 q18
                                          have q773 := @RankCircuits.Cash.Proof.right1 ℝ q4 q154 q662 q401 RankCircuits.Cash.Proof.z q154 q685 (@RankCircuits.Cash.Proof.azr ℝ q4 q154)
                                          have q774 := @RankCircuits.Cash.Proof.both _ q4 _ _ _ _ _ _ _ q687 q664 q18
                                          have q775 := @RankCircuits.Cash.Proof.both ℝ q4 q430 q76 q760 q68 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q774 q603 q18
                                          have q776 := @RankCircuits.Cash.Proof.both ℝ q4 q433 q242 q762 q248 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q775 q246 q18
                                          have q777 := @RankCircuits.Cash.Proof.both ℝ q4 q401 q435 q668 q764 q154 RankCircuits.Cash.Proof.z q154 q773 q776 (@RankCircuits.Cash.Proof.azr ℝ q4 q154)
                                          have q778 := @RankCircuits.Cash.Proof.both ℝ q4 (RankCircuits.Cash.Proof.node q421 q413) (RankCircuits.Cash.Proof.node q401 q435) (RankCircuits.Cash.Proof.node q492 q755)
                                            (RankCircuits.Cash.Proof.node q668 q764) RankCircuits.Cash.Proof.z q154 q154 q772 q777 (@RankCircuits.Cash.Proof.azl ℝ q4 q154)
                                          have q781 := fun (q1 : ¬ratio a ≤ (Nat.cast d + 1) / q2) => have q84 := (@RankCircuits.Cash.Proof.certify _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ q83
                                            (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q141 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q84 q84 q140 :);
                                            have q198 := (@RankCircuits.Cash.Proof.hmul _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q171 q84 q197 :);
                                            have q209 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q172 q198 q208 :);
                                            have q228 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q141 q209 q227 :);
                                            have q307 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q149 q84 q306 :); have q316 := (@RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q276 q307 q315 :);
                                            have q408 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q316 q384 q407 :);
                                            have q439 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q228 q408 q438 :);
                                            have q447 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q49 q84 q446 :);
                                            have q513 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q447 q500 q512 :);
                                            have q530 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q524 q84 q529 :);
                                            have q552 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q551 q141 q548 :);
                                            have q568 := (@RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q556 q209 q567 :);
                                            have q581 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q552 q568 q580 :);
                                            have q591 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q307 q585 q590 :);
                                            have q601 := (@RankCircuits.Cash.Proof.hadd _ q4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q276 q591 q600 :);
                                            have q616 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q601 q608 q615 :);
                                            have q635 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q581 q616 q634 :);
                                            have q636 := (@RankCircuits.Cash.Proof.hmul _ q4 _ _ _ _ _ q44 q84 q181 :);
                                            have q642 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q447 q636 q641 :);
                                            have q661 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q642 q649 q660 :);
                                            have q676 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q661 q530 q675 :);
                                            have q694 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q635 q676 q693 :); have q696 := (fun
                                            (q540 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q235) => have q695 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q540 q694 q265 :);
                                            (RankCircuits.Cash.Proof.hfalse q695 :) :); have q697 := (Or.resolve_right (Or.imp q533 q538 (And.right q539)) q696 :);
                                            have q703 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q530 q697 q702 :);
                                            have q751 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q703 q743 q750 :);
                                            have q768 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q513 q751 q767 :);
                                            have q779 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q439 q768 q778 :);
                                            have q780 := (@RankCircuits.Cash.Proof.hadd _ q4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q52 q779 q575 :); (@RankCircuits.Cash.Proof.hfalse _ q4 q780 :)
                                          exact Classical.byContradiction q781)
  refine (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact_mod_cast e.le

theorem pow_card {a : ℝ} (ha : 0 ≤ a) (k : ℕ) {d : ℕ}
    (hd : Fintype.card I * a + k ≤ d) :
    ratio a ^ k * Fintype.card (Parts I d) ≤ (Fintype.card (Parts I (d-k)) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lt : k < d := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _
                           let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast k)
                           have q5 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast d)
                           let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q8 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q5 q7
                           let q9 : ℝ := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast k) (nat_lit 1) RankCircuits.Cash.Proof.eps)
                           have q10 := @RankCircuits.Cash.Proof.aj ℝ q2 q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                           have q11 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q4 q8 q10
                           have q13 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                           have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Fintype.card I))
                           have q15 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                           have q16 := @RankCircuits.Cash.Proof.preL _ q2 (Nat.cast (Fintype.card I)) _ _ _ 1 q15
                           have q17 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                           have q18 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q14 (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q17
                           have q19 := @RankCircuits.Cash.Proof.ajs ℝ q2 q9 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q20 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normNat ℝ q2 1) q19
                           have q21 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q2 k 1) q20
                           let q22 := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card I)) (nat_lit 1) (RankCircuits.Cash.Proof.pre a (nat_lit 1) RankCircuits.Cash.Proof.eps)
                           have q23 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q9)
                           have q24 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q18 q21 q23
                           have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q27 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                           have q28 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q25 q26 q27
                           have q29 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q30 : ℝ := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast k) (nat_lit 1) RankCircuits.Cash.Proof.eps)
                           let q31 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q30
                           let q32 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q22
                           have q33 := @RankCircuits.Cash.Proof.both ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q9) (RankCircuits.Cash.Proof.leaf
                             ⟨1, 0, 0⟩ q22) q31 q32 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q28 q29 q27
                           have q34 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q24 q33
                           let q35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6
                           have q36 := @RankCircuits.Cash.Proof.aj ℝ q2 q31 (RankCircuits.Cash.Proof.node q32 q35)
                           have q37 := @RankCircuits.Cash.Proof.right1 _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q35 q32) q36
                           have q38 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q5 q34 q37
                           have q39 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q38 hd
                           have q40 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Fintype.card I)
                           have q41 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q27
                           have q42 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card I)) 1 RankCircuits.Cash.Proof.eps))
                           have q43 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q14 q41 q42
                           have q44 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 q40
                           have q45 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q27
                           have q46 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps))
                           have q47 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q45 q46
                           have q48 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q47 ha
                           have q49 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q44 q48 q17
                           have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q51 := @RankCircuits.Cash.Proof.left0 ℝ q2 q32 q35 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) RankCircuits.Cash.Proof.z q35 q50 (@RankCircuits.Cash.Proof.azl ℝ q2 q35)
                           have q52 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q51 (@RankCircuits.Cash.Proof.aj ℝ q2 q31 q35)
                           have q53 := @RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q39 q49 q52
                           have q54 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.azl ℝ q2 q30)
                           have q55 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q54 (@RankCircuits.Cash.Proof.aj ℝ q2 q30 q35)
                           have q56 := @RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q13 q53 q55
                           have q57 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q58 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q26 q57 q27
                           have q60 := fun (q1 : ¬k < d) => have q3 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge d k (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                             have q12 := (@RankCircuits.Cash.Proof.certify _ q2 _ _ _ _ q11 q3 :); have q59 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q12 q56 q58 :);
                             (@RankCircuits.Cash.Proof.hfalse _ q2 q59 :)
                           exact Classical.byContradiction q60)
    rw [pow_succ',mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ih (by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 _
                                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                               have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast d)
                                               have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Fintype.card I))
                                               have q5 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                                               have q6 := @RankCircuits.Cash.Proof.preL _ q2 (Nat.cast (Fintype.card I)) _ _ _ 1 q5
                                               have q7 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
                                               have q8 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q7
                                               have q9 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast k)
                                               let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                               let q11 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
                                               have q12 := @RankCircuits.Cash.Proof.ajs ℝ q2 q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                               have q13 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q9 (@RankCircuits.Cash.Proof.normNat ℝ q2 1) q12
                                               have q14 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q2 k 1) q13
                                               let q15 := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card I)) (nat_lit 1) (RankCircuits.Cash.Proof.pre a (nat_lit 1) RankCircuits.Cash.Proof.eps)
                                               let q16 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q15
                                               have q17 := @RankCircuits.Cash.Proof.ajs ℝ q2 q16 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                               let q18 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) q16
                                               have q19 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q17 (@RankCircuits.Cash.Proof.aj ℝ q2 q18 q11)
                                               have q20 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q8 q14 q19
                                               have q21 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q22 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                               have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q25 := @RankCircuits.Cash.Proof.both ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q23 q24 q22
                                               have q26 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q25 q21 q22
                                               have q27 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q20 q26
                                               let q28 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                               have q29 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                               have q30 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15))
                                                 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q28) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10))
                                               have q31 := @RankCircuits.Cash.Proof.right1 _ q2 _ _ _ _ _ q29 q30
                                               have q32 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q3 q27 q31
                                               have q33 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q32 hd
                                               have q34 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                               have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q36 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q3 q35
                                               have q37 := @RankCircuits.Cash.Proof.normAdd ℝ q2 (Nat.cast (Fintype.card I) * a) (Nat.cast k) q16 q11 (RankCircuits.Cash.Proof.node q16 q11) q8 q9 (@RankCircuits.Cash.Proof.aj ℝ q2 q16 q11)
                                               have q38 := @RankCircuits.Cash.Proof.ajs ℝ q2 q11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q28)
                                               let q39 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q28) q11
                                               have q40 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.aj ℝ q2 q16 q39)
                                               have q41 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q37 q36 q40
                                               have q43 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16
                                               have q44 := @RankCircuits.Cash.Proof.right0 ℝ q2 q16 q39 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q18 (RankCircuits.Cash.Proof.node q18 q39) q43
                                                 (@RankCircuits.Cash.Proof.aj ℝ q2 q18 q39)
                                               have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q47 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q35 q46 q22
                                               have q48 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q50 := @RankCircuits.Cash.Proof.both ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (RankCircuits.Cash.Proof.leaf
                                                 ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q16 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q48 q49 q22
                                               have q51 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q50 q47 q22
                                               have q53 := fun (q1 : ¬Nat.cast (Fintype.card I) * a + Nat.cast k ≤ Nat.cast d) => have q42 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q41
                                                 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q45 := (@RankCircuits.Cash.Proof.hadd _ q2 _ _ _ _ _ q34 q42 q44 :);
                                                 have q52 := (@RankCircuits.Cash.Proof.hadd _ q2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q33 q45 q51 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q52 :)
                                               exact Classical.byContradiction q53))) (ratio_nonneg a)).trans ?_
    rw [show d-k = d-(k+1)+1 by omega]
    exact ratio_le ha (by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 _
                           let q2 := k + 1
                           let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast d)
                           have q5 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have q7 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q8 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                           have q9 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q5 q7 q8
                           have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast k)
                           let q11 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q6
                           have q12 := @RankCircuits.Cash.Proof.ajs ℝ q3 q11 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q13 := @RankCircuits.Cash.Proof.normAdd _ q3 _ _ _ _ _ q10 (@RankCircuits.Cash.Proof.normNat ℝ q3 1) q12
                           have q14 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q3 k 1) q13
                           have q15 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q14 q9
                           let q16 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have q17 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                           let q18 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q6) (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q16)
                           have q19 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q18
                           have q20 := @RankCircuits.Cash.Proof.right1 _ q3 _ _ _ _ _ q17 q19
                           have q21 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ q4 q15 q20
                           have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q24 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q25 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q23 q24 q8
                           have q26 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q22 q25 q8
                           have q27 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q21 q26
                           let q28 : ℝ := max (Nat.cast d - Nat.cast q2) 0
                           let q29 := RankCircuits.Cash.Proof.pre q28 (nat_lit 1) RankCircuits.Cash.Proof.eps
                           let q30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q29
                           let q31 := RankCircuits.Cash.Proof.node q11 (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q16)
                           have q32 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q30 q31)
                           have q33 := @RankCircuits.Cash.Proof.right1 _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q30 q31) q32
                           have q34 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q28) q27 q33
                           have q35 := @RankCircuits.Cash.Rules.max_rule ℝ q3 (Nat.cast d - Nat.cast q2) 0
                           have q36 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q34 (And.left q35)
                           have q37 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                           have q38 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Fintype.card I))
                           have q39 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                           have q40 := @RankCircuits.Cash.Proof.preL _ q3 (Nat.cast (Fintype.card I)) _ _ _ 1 q39
                           have q41 := @RankCircuits.Cash.Proof.mLeaf _ q3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                           have q42 := @RankCircuits.Cash.Proof.normMul _ q3 _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q3 a) q41
                           have q43 := Eq.trans (@RankCircuits.Cash.Rules.castNatSub ℝ q3 d q2) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q28)
                           have q44 := @RankCircuits.Cash.Proof.ajs ℝ q3 q30 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q45 := @RankCircuits.Cash.Proof.normAdd ℝ q3 (Nat.cast (d - q2)) 1 q30 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                             ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q30) q43 (@RankCircuits.Cash.Proof.normOne ℝ q3) q44
                           have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q29
                           have q48 := @RankCircuits.Cash.Proof.both ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q30 (RankCircuits.Cash.Proof.leaf
                             ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q47 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q5 q46 q8
                           have q49 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q45 q48
                           let q50 := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card I)) (nat_lit 1) (RankCircuits.Cash.Proof.pre a (nat_lit 1) RankCircuits.Cash.Proof.eps)
                           let q51 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q50
                           have q52 := @RankCircuits.Cash.Proof.ajs ℝ q3 q51 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q53 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51) q47
                           have q54 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q52 q53
                           have q55 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ q42 q49 q54
                           have q57 := @RankCircuits.Cash.Proof.right0 ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51 (RankCircuits.Cash.Proof.leaf
                             ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q51 q5 (@RankCircuits.Cash.Proof.azl ℝ q3 q51)
                           have q58 := @RankCircuits.Cash.Proof.right0 ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q51) q47 (RankCircuits.Cash.Proof.leaf
                             ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q51 (RankCircuits.Cash.Proof.node q51 q47) q57 (@RankCircuits.Cash.Proof.aj ℝ q3 q51 q47)
                           have q60 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q3 k 1) q13
                           have q61 := @RankCircuits.Cash.Proof.ajs ℝ q3 q51 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q62 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q51) q11
                           have q63 := @RankCircuits.Cash.Proof.right0 _ q3 _ _ _ _ _ q61 q62
                           have q64 := @RankCircuits.Cash.Proof.normAdd _ q3 _ _ _ _ _ q42 q60 q63
                           have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q66 := @RankCircuits.Cash.Proof.both ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q51 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                             (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q5 q65 q8
                           have q67 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q66 q7 q8
                           have q68 := @RankCircuits.Cash.Proof.normNeg _ q3 _ _ _ q64 q67
                           have q69 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50)) q18
                           have q70 := @RankCircuits.Cash.Proof.right1 _ q3 _ _ _ _ _ q17 q69
                           have q71 := @RankCircuits.Cash.Proof.normSub _ q3 _ _ _ _ _ q4 q68 q70
                           have q72 := @RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.ge _ _ _ q71 hd
                           have q73 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q74 := @RankCircuits.Cash.Proof.right1 _ q3 _ _ _ _ _ q65 q73
                           have q75 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q47 q18)
                           have q76 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q74 (@RankCircuits.Cash.Proof.aj ℝ q3 q47 q18) q75
                           have q78 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q79 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q7 q78 q8
                           have q80 := @RankCircuits.Cash.Proof.both _ q3 _ _ _ _ _ _ _ q46 q79 q8
                           have q81 := @RankCircuits.Cash.Proof.both ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q30 q31) (RankCircuits.Cash.Proof.leaf
                             ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q47 q18) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q5 q80 q8
                           have q83 := fun (q1 : ¬Nat.cast (Fintype.card I) * a ≤ Nat.cast (d - q2) + 1) => have q56 := (@RankCircuits.Cash.Proof.certify _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ q55
                             (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q59 := (@RankCircuits.Cash.Proof.hadd _ q3 _ _ _ _ _ q37 q56 q58 :);
                             have q77 := (@RankCircuits.Cash.Proof.hadd _ q3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q59 q72 q76 :); have q82 := (@RankCircuits.Cash.Proof.hadd _ q3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q36 q77 q81 :);
                             (@RankCircuits.Cash.Proof.hfalse _ q3 q82 :)
                           exact Classical.byContradiction q83))

/-- Weak composition coordinate covers geometric upper tail (finite subsum)
if total exceeds length times mean by at least the cutoff. -/
theorem geom_le (i : I) {a : ℝ} {k d : ℕ} (s : Finset ℕ) (ha : 0 ≤ a)
    (hd : Fintype.card I * a + k ≤ d) :
    (∑ n ∈ s with k ≤ n, (geom a).w n) ≤
      ∑ p : Parts I d with k ≤ p i, (Fintype.card (Parts I d) : ℝ)⁻¹ := by
  have h : (∑ n ∈ s with k ≤ n, (geom a).w n) ≤ ratio a ^ k := by
    simpa [sum_filter] using sum_le_hasSum s
      (fun n _ => mul_nonneg ((geom a).nn n)
        (by split <;> norm_num : 0 ≤ if k ≤ n then (1:ℝ) else 0))
      (geom_tail a k)
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  apply h.trans
  rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (pow_card ha k hd).trans (Nat.cast_le.mpr (add_count i (by (set_option backward.isDefEq.respectTransparency false in
                                                                    rename_i qi1 _
                                                                    let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                    have q3 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Fintype.card I)
                                                                    have q4 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Fintype.card I))
                                                                    have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                    have q6 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5
                                                                    have q7 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast
                                                                      (Fintype.card I)) 1 RankCircuits.Cash.Proof.eps))
                                                                    have q8 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q4 q6 q7
                                                                    have q9 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q8 q3
                                                                    have q10 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5
                                                                    have q11 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps))
                                                                    have q12 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q10 q11
                                                                    have q13 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q12 ha
                                                                    have q14 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre a 1 RankCircuits.Cash.Proof.eps)
                                                                    have q15 := @RankCircuits.Cash.Proof.preL _ q2 (Nat.cast (Fintype.card I)) _ _ _ 1 q14
                                                                    have q16 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                                                                    have q17 := @RankCircuits.Cash.Proof.hmul _ q2 _ _ _ _ _ q9 q13 q16
                                                                    have q18 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                    have q19 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast k)
                                                                    have q20 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    let q21 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast d) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                                    have q22 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q23 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q20 q22 q5
                                                                    have q24 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast d)
                                                                    let q25 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q21
                                                                    have q26 := @RankCircuits.Cash.Proof.ajs ℝ q2 q25 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q27 := @RankCircuits.Cash.Proof.normAdd _ q2 _ RankCircuits.Cash.Proof.eps _ _ _ q24 (@RankCircuits.Cash.Proof.normOne ℝ q2) q26
                                                                    have q28 := @RankCircuits.Cash.Proof.normNeg _ q2 (RankCircuits.Cash.Proof.node (Nat.cast d) RankCircuits.Cash.Proof.eps) _ _ q27 q23
                                                                    let q29 : ℝ := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast k)
                                                                      (nat_lit 1) RankCircuits.Cash.Proof.eps)
                                                                    have q30 := @RankCircuits.Cash.Proof.ajs ℝ q2 q29 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                    have q31 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q29)
                                                                      (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                                                    have q32 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q30 q31
                                                                    have q33 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q19 q28 q32
                                                                    have q36 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q20 (@RankCircuits.Cash.Proof.azl ℝ q2 q29)
                                                                    have q37 := @RankCircuits.Cash.Proof.aj ℝ q2 q29 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
                                                                    have q38 := @RankCircuits.Cash.Proof.right0 _ q2 _ _ _ _ _ q36 q37
                                                                    have q40 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q4 (@RankCircuits.Cash.Proof.normAtom ℝ q2 a) q16
                                                                    let q41 := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card I)) (nat_lit 1) (RankCircuits.Cash.Proof.pre a (nat_lit 1) RankCircuits.Cash.Proof.eps)
                                                                    have q42 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41) q29
                                                                    have q43 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q40 q19 q42
                                                                    have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                    let q46 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q41
                                                                    have q47 := @RankCircuits.Cash.Proof.both ℝ q2 q29 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q41) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                      (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) q46 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q44 q45 q5
                                                                    have q48 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q43 q47
                                                                    have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast k) 1 RankCircuits.Cash.Proof.eps))
                                                                      (RankCircuits.Cash.Proof.node q46 q25)
                                                                    have q50 := @RankCircuits.Cash.Proof.right1 _ q2 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q2 q25 q46) q49
                                                                    have q51 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q24 q48 q50
                                                                    have q52 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 hd
                                                                    have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                    have q54 := @RankCircuits.Cash.Proof.right1 ℝ q2 q46 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21) RankCircuits.Cash.Proof.z q46 q53
                                                                      (@RankCircuits.Cash.Proof.azr ℝ q2 q46)
                                                                    have q55 := @RankCircuits.Cash.Proof.both ℝ q2 q29 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q21) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                      (Nat.cast k) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q46 q25) RankCircuits.Cash.Proof.z q46 q46 q44 q54 (@RankCircuits.Cash.Proof.azl ℝ q2 q46)
                                                                    have q58 := fun (q1 : ¬k ≤ d) => have q34 := (@RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) d k rfl
                                                                      (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q35 := (@RankCircuits.Cash.Proof.certify _ q2 _ _ _ _ q33 q34 :);
                                                                      have q39 := (@RankCircuits.Cash.Proof.hadd _ q2 _ _ _ _ _ q18 q35 q38 :);
                                                                      have q56 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q39 q52 q55 :);
                                                                      have q57 := (@RankCircuits.Cash.Proof.hadd _ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q17 q56 q45 :);
                                                                      (@RankCircuits.Cash.Proof.hfalse _ q2 q57 :)
                                                                    exact Classical.byContradiction q58))))

end Parts

variable [Fintype σ]

open Filter
open scoped Topology

/-- Uniform-register average covers given strict lower bound on
geometric expectation, once all
register totals exceed the requested means times length by enough. -/
theorem survey {A : σ → ℝ} (nn : ∀ s, 0 ≤ A s) (f : (σ → ℕ) → ℝ)
    (mono : Monotone f) (fn : ∀ z, 0 ≤ f z)
    {a b : ℝ} (h : (iid A).Mean f a) (lt : b < a) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : σ → ℕ),
      (∀ s, Fintype.card J * A s + N ≤ D s) →
      b ≤ (∑ m : Reg J D, f (m.copy i)) / Fintype.card (Reg J D) := by
  have hh : Tendsto (fun t : Finset _ => ∑ z ∈ t, (iid A).w z * f z)
      atTop (𝓝 a) := h
  obtain ⟨t, ht⟩ := (hh.eventually (eventually_gt_nhds lt)).exists
  let N := t.sup fun z => univ.sup z
  refine ⟨N, fun J _ i D hd => ?_⟩
  have : Nonempty J := ⟨i⟩
  have hdraw := Draw.dominate
    (Y := fun s => Parts J (D s))
    (fun _ p => p i) (fun s => (geom (A s)).w) (fun s => (geom (A s)).nn)
    (fun s _ => (Fintype.card (Parts J (D s)):ℝ)⁻¹) (fun _ _ => by positivity)
    f mono fn (fun _ => range (N+1))
    (fun s k hk => Parts.geom_le i _ (nn s) <| by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                   have q3 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (sup t fun z => sup univ z))
                                                   let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (sup t fun (z : σ → ℕ) => sup univ z)) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                   let q5 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q4
                                                   have q6 := @RankCircuits.Cash.Proof.ajs ℝ q2 q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q7 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q3 (@RankCircuits.Cash.Proof.normNat ℝ q2 1) q6
                                                   have q8 := Eq.trans (@RankCircuits.Cash.Rules.castNatAdd ℝ q2 N 1) q7
                                                   have q9 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q10 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                   have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q12 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                   have q13 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q9 q11 q12
                                                   have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast k)
                                                   let q15 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q10
                                                   have q16 := @RankCircuits.Cash.Proof.ajs ℝ q2 q15 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                   have q17 := @RankCircuits.Cash.Proof.normAdd _ q2 _ RankCircuits.Cash.Proof.eps _ _ _ q14 (@RankCircuits.Cash.Proof.normOne ℝ q2) q16
                                                   have q18 := @RankCircuits.Cash.Proof.normNeg _ q2 (RankCircuits.Cash.Proof.node (Nat.cast k) RankCircuits.Cash.Proof.eps) _ _ q17 q13
                                                   have q19 := @RankCircuits.Cash.Proof.ajs ℝ q2 q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                                                   have q20 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q5)
                                                   have q21 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q9 q19 q20
                                                   have q22 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q8 q18 q21
                                                   have q23 := @RankCircuits.Cash.Proof.sendGap ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) k (N + 1) rfl (Iff.mp (@mem_range (N + 1) k) hk)
                                                   have q24 := @RankCircuits.Cash.Proof.certify _ q2 _ _ _ _ q22 q23
                                                   have q25 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Fintype.card J))
                                                   have q26 := @RankCircuits.Cash.Proof.epsL ℝ q2 (RankCircuits.Cash.Proof.pre (A s) 1 RankCircuits.Cash.Proof.eps)
                                                   have q27 := @RankCircuits.Cash.Proof.preL _ q2 (Nat.cast (Fintype.card J)) _ _ _ 1 q26
                                                   have q28 := @RankCircuits.Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
                                                   have q29 := @RankCircuits.Cash.Proof.normMul _ q2 _ _ _ _ _ q25 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (A s)) q28
                                                   let q30 := RankCircuits.Cash.Proof.pre (Nat.cast (Fintype.card J)) (nat_lit 1) (RankCircuits.Cash.Proof.pre (A s) (nat_lit 1) RankCircuits.Cash.Proof.eps)
                                                   let q31 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q30
                                                   have q32 := @RankCircuits.Cash.Proof.normAdd _ q2 _ _ _ _ _ q29 q14 (@RankCircuits.Cash.Proof.aj ℝ q2 q31 q15)
                                                   have q33 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (D s))
                                                   let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (D s)) (nat_lit 1) RankCircuits.Cash.Proof.eps
                                                   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q36 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q33 q35
                                                   have q37 := @RankCircuits.Cash.Proof.ajs ℝ q2 q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34)
                                                   have q38 := @RankCircuits.Cash.Proof.aj ℝ q2 q31 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34) q15)
                                                   have q39 := @RankCircuits.Cash.Proof.left1 _ q2 _ _ _ _ _ q37 q38
                                                   have q40 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q32 q36 q39
                                                   have q42 := @RankCircuits.Cash.Proof.normAdd ℝ q2 (Nat.cast (Fintype.card J) * A s) (Nat.cast (sup t fun z => sup univ z)) q31 q5 (RankCircuits.Cash.Proof.node q31 q5) q29 q3
                                                     (@RankCircuits.Cash.Proof.aj ℝ q2 q31 q5)
                                                   have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q45 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q4
                                                   have q46 := @RankCircuits.Cash.Proof.both ℝ q2 q31 q5 (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q30) q45 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q43 q44 q12
                                                   have q47 := @RankCircuits.Cash.Proof.normNeg _ q2 _ _ _ q42 q46
                                                   have q48 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q45
                                                   have q49 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q45)
                                                   have q50 := @RankCircuits.Cash.Proof.right1 _ q2 _ _ _ _ _ q48 q49
                                                   have q51 := @RankCircuits.Cash.Proof.normSub _ q2 _ _ _ _ _ q33 q47 q50
                                                   have q52 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q51 (hd s)
                                                   have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q54 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node q15 q45)
                                                   have q55 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.aj ℝ q2 q15 q45) q54
                                                   have q56 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q43 q55 q54
                                                   have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q59 := @RankCircuits.Cash.Proof.both _ q2 _ _ _ _ _ _ _ q58 q44 q12
                                                   have q61 := fun (q1 : ¬Nat.cast (Fintype.card J) * A s + Nat.cast k ≤ Nat.cast (D s)) => have q41 := (@RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.gt _ _ _ q40
                                                     (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q57 := (@RankCircuits.Cash.Proof.hadd _ q2 _ _ _ _ _ q41 q52 q56 :);
                                                     have q60 := (@RankCircuits.Cash.Proof.hadd ℝ q2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                     ⟨0, 1, 0⟩ q10) q5) (RankCircuits.Cash.Proof.node q15 q45) RankCircuits.Cash.Proof.z q24 q57 q59 :); (@RankCircuits.Cash.Proof.hfalse _ q2 q60 :)
                                                   exact Classical.byContradiction q61))
    (t := t) (fun z hz s => mem_range.mpr <| Nat.lt_succ_of_le <|
      (le_sup (f := z) (mem_univ s)).trans (le_sup (f := fun z => univ.sup z) hz))
  refine (ht.le.trans hdraw).trans ?_
  rw [←mul_sum,div_eq_inv_mul]
  simp [Reg,Fintype.card_pi]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.Apex
