-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Raw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

namespace Plan
variable (p : Plan K)

/-- Single sensor fee estimate in working units. -/
theorem sensor_fee (i) :
    p.h * ((p.band i).feeG (p.w i) + 100 / (p.band i).a * (wt K * p.error i)) ≤
    p.refCost i + p.price i * p.limit i + (100 * p.C) * (p.u * p.error i) := by
  rw [mul_add, Band.feeG_eq _ K, mul_add]
  apply add_le_add
  · apply add_le_add (le_refl _)
    rw [show wt K * (p.band i).mu = (p.band i).mu / dimℚ K by unfold wt; ring,
      ←mul_assoc, p.price_eq, mul_assoc]
    change p.price i * (p.u * p.ideal i) ≤ _
    rw [limit,shelf]
    gcongr
    · exact (p.price_bound i).1.le
    · exact p.u_pos.le
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       have q5 := fun (q1 : ¬ideal p i ≤ ideal p i + 4 * error p i) => have q2 : (0 : ℝ) ≤ (error p i) := ((And.left (@error_bound _ _ qi2 p i)) :); have q3 : ((ideal p i + 4 * error p i) : ℝ) < (ideal p i) := ((not_le.mp q1) :);
         (lt_irrefl _ (by linear_combination q2 + (1 / 4) * q3 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q5)
  · unfold h u wt
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := p.t.a
     let q3 : ℝ := Nat.cast p.t.L
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let q5 := (p.band i).a
     have q6 := @NumberField.to_charZero _ _ qi2
     let q7 : ℝ := Nat.cast (finrank ℚ K)
     let q8 := q7⁻¹
     let q9 := error p i
     let q10 := q7 * q3
     let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q12 := Cash.Proof.pre (log p.C) 1 Cash.Proof.eps
     have q13 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log p.C)) q13
     let q15 := Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℝ q11 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log p.C⁻¹)) q16
     let q18 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
     let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q15
     have q20 := Cash.Proof.normSub _ _ _ _ _ q14 q17 (@Cash.Proof.ajs ℝ q11 q18 q19)
     have q21 := @Cash.Proof.certify _ q11 Cash.Proof.Kind.eq _ _ _ q20 (And.right (And.right (Cash.L.Rules.inv p.C)))
     have q22 := @Cash.Proof.cLeaf ℝ q11 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q11 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q26 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q24 (Cash.L.packD _ _ q21))
     let q27 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
     have q28 := @Cash.Proof.cLeaf ℝ q11 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q7)) q28
     let q30 := Cash.Proof.pre (log q8) 1 Cash.Proof.eps
     have q31 := @Cash.Proof.cLeaf ℝ q11 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q8)) q31
     let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
     let q34 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
     have q35 := Cash.Proof.normSub _ _ _ _ _ q29 q32 (@Cash.Proof.ajs ℝ q11 q33 q34)
     have q36 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 (And.right (And.right (Cash.L.Rules.inv q7)))
     have q37 := @Cash.Proof.cLeaf ℝ q11 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := @Cash.Proof.cLeaf ℝ q11 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q41 := @Cash.Proof.both ℝ _ q34 q33 q39 q40 Cash.Proof.z Cash.Proof.z Cash.Proof.z q37 q38 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q42 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q39 q40) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q41 (Cash.L.packD _ _ q36))
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q30) rfl
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q27) (@Eq.refl Bool true)
     have q45 := @Cash.Proof.mulL ℝ _ q39 q40 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q34 q33 (Cash.Proof.node q34 q33) q43 q44 (@Cash.Proof.aj ℝ q11 q34 q33)
     let q46 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
     have q47 := @Cash.Proof.cLeaf ℝ q11 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q5)) q47
     let q49 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
     have q50 := @Cash.Proof.cLeaf ℝ q11 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q5⁻¹)) q50
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     have q54 := Cash.Proof.normSub _ _ _ _ _ q48 q51 (@Cash.Proof.aj ℝ q11 q52 q53)
     have q55 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q54 (And.right (And.right (Cash.L.Rules.inv q5)))
     have q56 := @Cash.Proof.cLeaf ℝ q11 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q11 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q60 := @Cash.Proof.both ℝ _ q52 q53 q58 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q61 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q58 q59) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q60 (Cash.L.packD _ _ q55))
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q46) (@Eq.refl Bool true)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q49) rfl
     have q64 := @Cash.Proof.mulL ℝ _ q58 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q52 q53 (Cash.Proof.node q52 q53) q62 q63 (@Cash.Proof.aj ℝ q11 q52 q53)
     have q65 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q42 q45) (Cash.Proof.heqMul _ _ _ q61 q64) (@Cash.Proof.both ℝ _ q34 q33 q52 q53 _ _ _ (@Cash.Proof.aj ℝ _ q34 q52) (@Cash.Proof.aj ℝ _ q33 q53) (@Cash.Proof.aj ℝ _ _ _))
     let q67 := q10⁻¹
     let q68 := Cash.Proof.pre q9 1 Cash.Proof.eps
     let q69 := Cash.Proof.pre q67 1 q68
     let q70 := Cash.Proof.pre p.C 1 q69
     let q71 := Cash.Proof.leaf ⟨100, 0, 0⟩ q70
     let q72 := Cash.Proof.pre (Cash.L.Lg q71) 1 Cash.Proof.eps
     let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
     let q74 := q3⁻¹
     let q75 := q5⁻¹
     let q76 := Cash.Proof.pre q8 1 Cash.Proof.eps
     let q77 := Cash.Proof.pre q75 1 q76
     let q78 := Cash.Proof.pre q9 1 (Cash.Proof.pre q2 1 (Cash.Proof.pre q74 1 q77))
     let q79 := Cash.Proof.leaf ⟨100, 0, 0⟩ q78
     let q80 := Cash.Proof.pre (Cash.L.Lg q79) 1 Cash.Proof.eps
     let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q80
     let q82 := Cash.Proof.node q73 q81
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q70) rfl
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
     have q86 := Cash.Proof.preL p.C _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q69)
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
     let q89 := Cash.Proof.pre p.C 1 Cash.Proof.eps
     let q90 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
     have q91 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q92 := Cash.Proof.left0 _ _ _ _ _ q91 (@Cash.Proof.azl ℝ q11 q90)
     have q93 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 0⟩) rfl)
     have q94 := @Cash.Proof.cLeaf ℝ q11 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q95 := @Cash.Proof.cLeaf ℝ q11 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q97 := @Cash.Proof.cLeaf ℝ q11 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q98 := Cash.Proof.both _ _ _ _ _ _ _ q91 q97 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q99 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q90 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q94) (@Cash.Proof.ajs ℝ _ q90 _)) (@abs _ _ qi2 p)
     have q100 := Cash.L.negD _ _ 6 q96 (Cash.L.negD _ _ 5 q98 (Cash.L.packD _ _ q99))
     have q102 := fun (q88 : Cash.L.D q90 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q90 _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q11 (log p.C))) (@Cash.L.linkOne ℝ q11 Cash.L.Rules.realLaw) q92
       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q88 q93 q100 (@Cash.L.topD ℝ _ _) rfl
     let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
     let q106 := Cash.Proof.pre q67 1 Cash.Proof.eps
     let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
     have q108 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q10))
     have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q67) q110 (@Cash.Proof.azr ℝ q11 q107)
     let q116 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q117 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q116)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q117 rfl
     have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ q11 q3) q118
     let q120 := Cash.Proof.pre q7 1 q116
     have q121 := @Cash.Proof.cLeaf ℝ q11 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (Cash.Proof.normNeg _ _ _ q119 q121) (@Cash.Proof.azl ℝ _ _)
     let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     let q127 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q128 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q94) (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
     have q129 := @Cash.Proof.cLeaf ℝ q11 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q130 := Cash.Proof.both _ _ _ _ _ _ _ q91 q129 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q131 := @Cash.Proof.cLeaf ℝ q11 q127 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q132 := Cash.Proof.both _ _ _ _ _ _ _ q94 q131 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q133 := Cash.L.negD _ _ 6 q132 (Cash.L.negD _ _ 5 q130 (Cash.L.packD _ _ q128))
     have q135 := fun (q126 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q7 _ q40 (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ q11 (log q7)))
       (@Cash.L.linkOne ℝ q11 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q91 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q11 q40) _ 1 5 _ q126 q93 q133 (@Cash.L.topD ℝ q11 q40) rfl
     have q137 := And.left (And.right (@Cash.Rules.inv_rule ℝ q11 q3))
     let q139 := Cash.Proof.pre q74 1 Cash.Proof.eps
     have q140 := @Cash.Proof.cLeaf ℝ q11 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q141 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q74) q140
     have q142 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q139)
     have q143 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) q141 q142
     have q146 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
     let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q139)
     have q149 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 q139 q77 _ 1 (@Cash.Proof.preL ℝ _ q74 _ q77 q77 1 (@Cash.Proof.epsL ℝ _ q77)))
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 rfl
     let q152 := Cash.Proof.pre q9 1 q77
     let q153 := Cash.Proof.leaf ⟨1, 0, 0⟩ q152
     have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q9 _ q76 q77 1 (@Cash.Proof.preL ℝ _ q75 _ q76 q76 1 (@Cash.Proof.epsL ℝ _ q76))) rfl
     let q156 := Cash.Proof.pre q75 1 Cash.Proof.eps
     have q157 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q5))
     let q163 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q164 := @Cash.Proof.cLeaf ℝ q11 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q165 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) q164
     have q166 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q163)
     have q167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) q165 q166
     have q169 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (Band.pos (p.band i))
     have q171 := fun (q162 : q5 ≤ 0) => have q168 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 q162 :); have q170 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q168) (Cash.L.negD _ _ 1 q164 (Cash.L.packD _ _ q169)) :);
       (Cash.L.botD _ q170 :)
     have q172 := fun (q155 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) 6) => have q161 := (fun (q158 : 0 < q75) => have q159 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q75 _ _ _ _
       (@Cash.Proof.normAtom ℝ _ q75) q110 (@Cash.Proof.azr ℝ _ _)) q158 :); have q160 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q159) q155 :); (Cash.L.botD _ q160 :) :); (Or.elim (And.left q157) q161 q171 :)
     let q174 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 q76)
     let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
     have q178 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ q176 (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ _ q8)) q110 (@Cash.Proof.azr ℝ q11 q176)
     have q184 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q7) q110 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q11 (finrank ℚ K))
     have q186 := fun (q182 : q7 < 0) => have q183 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.normNeg ℝ _ q7 _ _ (@Cash.Proof.normAtom ℝ q11 q7) q129)
       (@Cash.Proof.azl ℝ _ _)) q182 :); have q185 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q183) (Cash.L.negD _ _ 5 q129 (Cash.L.packD _ _ q184)) :); (Cash.L.botD _ q185 :)
     have q188 := fun (q175 : Cash.L.D q176 2) => have q181 := (fun (q177 : 0 ≤ q7⁻¹) => have q179 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q178 q177 :); have q180 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q179) q175 :);
       (Cash.L.botD _ q180 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q11 q7)) q181 q186 :)
     have q189 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (@error_bound _ _ qi2 p i))
     have q190 := Cash.Proof.preR q9 _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q76)
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
     have q193 := fun (q173 : Cash.L.D q174 2) => Cash.L.Product.conflict _ _ _ q191 _ 5 _ (Cash.L.refute _ _ q188) (Cash.L.packD _ _ q189) q173 (@Eq.refl Bool true)
     have q195 := fun (q151 : Cash.L.D q153 2) => Cash.L.Product.conflict _ _ _ q154 _ _ _ (Cash.L.refute _ _ q172) (Cash.L.refute _ _ q193) q151 rfl
     have q199 := Cash.Proof.preL q67 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q68)
     have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q199 rfl
     have q208 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) q110 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q11 p.t.L)
     have q210 := fun (q207 : Cash.L.D q125 2) => Cash.L.Product.conflict _ _ _ q118 5 5 _ (Cash.L.packD _ _ q184) (Cash.L.packD _ _ q208) q207 rfl
     have q213 := fun (q206 : q10 < 0) => have q211 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q122 q206 :); have q212 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q211) (Cash.L.negD _ _ _ q121 (Cash.L.refute _ _ q210)) :);
       (Cash.L.botD _ q212 :)
     have q215 := fun (q201 : Cash.L.D q107 2) => have q205 := (fun (q202 : 0 ≤ q67) => have q203 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q111 q202 :); have q204 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q203) q201 :);
       (Cash.L.botD _ q204 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q11 q10)) q205 q213 :)
     have q217 := fun (q198 : Cash.L.D q104 2) => Cash.L.Product.conflict _ _ _ q200 _ 5 _ (Cash.L.refute _ _ q215) (Cash.L.packD _ _ q189) q198 (@Eq.refl Bool true)
     have q219 := fun (q197 : Cash.L.D q85 2) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q102) (Cash.L.refute _ _ q217) q197 rfl
     have q220 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q83 (Cash.L.refute _ _ q219)
     have q221 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q139)
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q221 rfl
     have q223 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) (@Cash.Proof.normAtom ℝ q11 q74) q222
     have q224 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q156) rfl
     have q225 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 100) (@Cash.Proof.normAtom ℝ q11 q75) q224
     have q226 := Eq.trans (@Cash.Rules.div_rule ℝ q11 100 q5) q225
     have q227 := Cash.Proof.preL q75 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q76)
     have q228 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (Cash.Proof.preR q9 _ _ _ 1 q227) rfl
     have q229 := Cash.Proof.normMul _ _ _ _ _ q226 (@Cash.Proof.normMul ℝ _ q8 q9 q176 _ q174 (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normAtom ℝ _ q9) q191) q228
     have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) q149 rfl
     have q231 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q11 q2 q3) q223) q229 q230
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q89) rfl
     have q233 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 100) (@Cash.Proof.normAtom ℝ q11 p.C) q232
     have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q106) (@Eq.refl Bool true)
     have q235 := @Cash.Proof.normMul ℝ _ 1 q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q107 q107 (@Cash.Proof.normOne ℝ q11) (@Cash.Proof.normAtom ℝ q11 q67) q234
     have q236 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q11 1 q10) q235) (@Cash.Proof.normAtom ℝ q11 q9) q200
     have q237 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q86 rfl
     have q238 := @Cash.Proof.cLeaf ℝ q11 q70 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have q239 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q233 q236 q237) q238
     have q240 := Cash.Proof.normSub _ _ _ _ _ q231 q239 (@Cash.Proof.ajs ℝ _ q79 _)
     have q242 := @Cash.Proof.cLeaf ℝ q11 q70 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have q243 := @Cash.Proof.cLeaf ℝ q11 q78 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have q244 := Cash.Proof.both _ _ _ _ _ _ _ q242 q243 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q245 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q70) rfl
     have q246 := Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q78) rfl
     have q247 := Cash.Proof.mulL _ _ _ _ _ _ q245 q246 (@Cash.Proof.aj ℝ _ q85 _)
     have q249 := @Cash.Proof.cLeaf ℝ q11 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q250 := @Cash.Proof.cLeaf ℝ q11 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q251 := Cash.Proof.both _ _ _ _ _ _ _ q249 q250 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q252 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@Cash.Proof.epsR ℝ q11 q70) rfl
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q78) rfl
     have q254 := Cash.Proof.mulL _ _ _ _ _ _ q252 q253 (@Cash.Proof.aj ℝ _ _ q79)
     have q256 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 100, 0⟩ q70) q79 q71 Cash.Proof.z q79 q242 (@Cash.Proof.azl ℝ q11 q79)
     have q257 := @Cash.Proof.cLeaf ℝ q11 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
     have q259 := Cash.Proof.left0 _ _ _ _ _ q257 (@Cash.Proof.azl ℝ q11 q258)
     have q261 := @Cash.Proof.cLeaf ℝ q11 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q262 := @Cash.Proof.cLeaf ℝ q11 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q263 := Cash.Proof.both _ _ _ _ _ _ _ q261 q262 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q284 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q7))
     have q292 := fun (q289 : q7 ≤ 0) => have q290 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q7 _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.normNeg ℝ _ q7 _ _ (@Cash.Proof.normAtom ℝ q11 q7) q129)
       (@Cash.Proof.azl ℝ _ _)) q289 :); have q291 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q290) (@Cash.L.negD ℝ _ _ _ 1 q129 (Cash.L.refute _ _ q135)) :); (Cash.L.botD _ q291 :)
     have q293 := fun (q283 : Cash.L.D q176 6) => have q288 := (fun (q285 : 0 < q7⁻¹) => have q286 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q178 q285 :); have q287 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q286) q283 :);
       (Cash.L.botD _ q287 :) :); (Or.elim (And.left q284) q288 q292 :)
     have q307 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q253 (@Cash.L.topD ℝ _ _)
     let q310 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
     let q313 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨100, 0, 0⟩ q89)) 1 Cash.Proof.eps
     let q314 := Cash.Proof.leaf ⟨1, 0, 0⟩ q313
     let q315 := Cash.Proof.node (Cash.Proof.node q314 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q316 := Cash.Proof.node q315 q18
     have q317 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨25, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q318 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q319 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q320 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q321 := Cash.L.assemble _ _ _ _ _ _ q318 q318 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q319 q320
     have q322 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
     have q323 := Cash.Proof.mLeaf _ _ _ (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨25, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps) rfl
     have q324 := @Cash.Proof.aLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q325 := Cash.L.assemble _ _ _ _ _ _ q322 q322 (@Cash.Proof.hpos ℝ q11 (⟨5, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨5, 0, 0⟩) rfl) q323 q324
     have q326 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q327 := Cash.L.assemble _ _ _ _ _ _ q321 q325 (@Cash.Proof.hpos ℝ q11 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q11 (⟨25, 0, 0⟩) rfl) q317 q326
     have q328 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨100, 0, 0⟩ q89)
     have q329 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q330 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q331 := Cash.Proof.left1 _ _ _ _ _ q330 (@Cash.Proof.azr ℝ q11 q314)
     have q332 := Cash.Proof.both _ _ _ _ _ _ _ q331 q329 (@Cash.Proof.azr ℝ q11 q314)
     have q333 := Cash.Proof.both _ _ _ _ _ _ _ q332 q23 (@Cash.Proof.azr ℝ q11 q314)
     have q334 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q327 (@Cash.L.linkGiven ℝ _ _ _ q90 _ (@Cash.Proof.normAtom ℝ q11 p.C) (@Cash.Proof.normAtom ℝ q11 (log p.C))) q328 q232 (@Cash.Proof.aj ℝ _ _ _) q333
     have q335 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q89) rfl
     have q336 := @Cash.L.weaken ℝ _ q90 1 3 rfl (Cash.L.refute _ _ q102)
     have q337 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q335 q336
     have q338 := fun (q312 : Cash.L.D q316 3) => Cash.L.orClash _ _ _ _ q334 q337 q312
     have q339 := @Cash.L.unpackD ℝ q11 q316 Cash.Proof.Kind.eq (Cash.L.refute _ _ q338)
     let q340 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
     have q341 := @Cash.Proof.cLeaf ℝ q11 q340 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q342 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q3)) q341
     let q343 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
     have q344 := @Cash.Proof.cLeaf ℝ q11 q343 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q345 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 (log q3⁻¹)) q344
     let q346 := Cash.Proof.leaf ⟨0, 1, 0⟩ q340
     let q347 := Cash.Proof.leaf ⟨0, 1, 0⟩ q343
     have q348 := Cash.Proof.normSub _ _ _ _ _ q342 q345 (@Cash.Proof.ajs ℝ q11 q346 q347)
     have q349 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q348 (And.right (And.right (Cash.L.Rules.inv q3)))
     have q350 := @Cash.Proof.cLeaf ℝ q11 q343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q351 := @Cash.Proof.cLeaf ℝ q11 q340 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q352 := Cash.Proof.leaf ⟨1, 0, 0⟩ q343
     let q353 := Cash.Proof.leaf ⟨1, 0, 0⟩ q340
     have q354 := @Cash.Proof.both ℝ _ q347 q346 q352 q353 Cash.Proof.z Cash.Proof.z Cash.Proof.z q350 q351 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q355 := Cash.Proof.node q352 q353
     have q356 := @Cash.L.unpackD ℝ q11 q355 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q354 (Cash.L.packD _ _ q349))
     have q357 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q343) (@Eq.refl Bool true)
     have q358 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q340) rfl
     let q359 := Cash.Proof.node q347 q346
     have q360 := @Cash.Proof.mulL ℝ _ q352 q353 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q347 q346 q359 q357 q358 (@Cash.Proof.aj ℝ q11 q347 q346)
     have q361 := Cash.Proof.hadd _ _ _ _ _ q339 (Cash.Proof.heqMul _ _ _ q356 q360) (@Cash.Proof.left1 ℝ _ q315 q18 q359 _ _ (@Cash.Proof.aj ℝ _ q18 q359) (@Cash.Proof.aj ℝ _ q315 _))
     let q362 := Cash.Proof.node q18 q258
     have q363 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q258 q18) (@Cash.Proof.aj ℝ q11 q310 q362)
     let q364 := Cash.Proof.node q310 q362
     have q365 := Cash.Proof.right0 _ _ _ _ _ q363 (@Cash.Proof.aj ℝ q11 q364 q359)
     have q366 := @Cash.Proof.aj ℝ q11 q315 (Cash.Proof.node q364 q359)
     let q369 := Cash.Proof.leaf ⟨100, 0, 0⟩ q156
     let q370 := Cash.Proof.pre (Cash.L.Lg q369) 1 Cash.Proof.eps
     let q371 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q49))) (Cash.Proof.leaf ⟨0, 1, 1⟩ q370)
     have q372 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q327 (@Cash.L.linkGiven ℝ _ _ _ _ q59 (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q11 q5) (@Cash.Proof.normAtom ℝ q11 q5) (@Cash.Proof.normAtom ℝ q11 q75))
       (@Cash.Proof.normAtom ℝ q11 (log q5⁻¹))) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q369) q224 (@Cash.Proof.left1 ℝ _ _ _ q59 _ _ (@Cash.Proof.aj ℝ _ _ q59) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q330 (@Cash.Proof.both ℝ _ _ q53 _ q59 _ _ _ q329 q57 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
     have q373 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q374 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q373 rfl
     have q375 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q375 rfl
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q49) rfl
     have q378 := Cash.Proof.mulL _ _ _ _ _ _ q376 q377 (@Cash.Proof.aj ℝ _ _ q53)
     have q379 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q53)
     have q380 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q370) rfl
     have q381 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q374 q378 q379) q380 (@Cash.Proof.aj ℝ _ _ _)
     have q382 := @Cash.Proof.cLeaf ℝ q11 q370 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q383 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q384 := @Cash.Proof.cLeaf ℝ q11 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q385 := @Cash.Proof.cLeaf ℝ q11 q49 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q386 := Cash.Proof.both _ _ _ _ _ _ _ q384 q385 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q387 := Cash.Proof.both _ _ _ _ _ _ _ q383 q386 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q388 := Cash.Proof.both _ _ _ _ _ _ _ q387 q382 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q156) rfl
     have q391 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q390 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q172))
     have q392 := fun (q368 : Cash.L.D q371 3) => have q389 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q11 (⟨2, 0, 0⟩) rfl) q381 (Cash.L.negD _ _ _ q388 q368) :); (Cash.L.orClash _ _ _ _ q372 q391 q389 :)
     have q393 := @Cash.L.unpackD ℝ q11 q371 Cash.Proof.Kind.eq (Cash.L.refute _ _ q392)
     have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q370) rfl
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q373 rfl
     have q396 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q375 rfl
     have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q49) rfl
     have q398 := Cash.Proof.mulL _ _ _ _ _ _ q396 q397 (@Cash.Proof.aj ℝ _ _ q59)
     let q399 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q59
     have q400 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q399
     let q401 := Cash.Proof.leaf ⟨0, 1, 0⟩ q370
     have q402 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q399) q401
     have q403 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q395 q398 q400) q394 q402
     let q404 := log q10
     let q405 := Cash.Proof.pre q404 1 Cash.Proof.eps
     have q406 := @Cash.Proof.cLeaf ℝ q11 q405 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q407 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q404) q406
     let q408 := log q10⁻¹
     let q409 := Cash.Proof.pre q408 1 Cash.Proof.eps
     have q410 := @Cash.Proof.cLeaf ℝ q11 q409 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q411 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q408) q410
     let q412 := Cash.Proof.leaf ⟨0, 1, 0⟩ q405
     let q413 := Cash.Proof.leaf ⟨0, 1, 0⟩ q409
     have q414 := Cash.Proof.normSub _ _ _ _ _ q407 q411 (@Cash.Proof.aj ℝ q11 q412 q413)
     have q415 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q414 (And.right (And.right (Cash.L.Rules.inv q10)))
     have q416 := @Cash.Proof.cLeaf ℝ q11 q405 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q417 := @Cash.Proof.cLeaf ℝ q11 q409 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q418 := Cash.Proof.both _ _ _ _ _ _ _ q416 q417 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q419 := Cash.Proof.leaf ⟨1, 0, 0⟩ q405
     let q420 := Cash.Proof.leaf ⟨1, 0, 0⟩ q409
     have q421 := @Cash.L.unpackD ℝ q11 (Cash.Proof.node q419 q420) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q418 (Cash.L.packD _ _ q415))
     let q422 := Cash.Proof.node q59 q419
     have q423 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q422
     have q424 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q59 q419) q423
     let q425 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q422
     have q426 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q425
     have q427 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q425) (Cash.Proof.node q401 q420)
     have q428 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q424 q426) (@Cash.Proof.aj ℝ q11 q401 q420) q427
     have q429 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q393 q403) q421 q428
     have q430 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q422 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q422 q329 (@Cash.Proof.azl ℝ q11 q422)
     have q431 := Cash.Proof.both _ _ _ _ _ _ _ q331 q430 (@Cash.Proof.aj ℝ q11 q314 q422)
     let q432 := Cash.Proof.node q362 q401
     have q433 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q362 q401) (@Cash.Proof.aj ℝ q11 q310 q432)
     let q434 := Cash.Proof.node q310 q432
     let q435 := Cash.Proof.node q359 q420
     have q436 := Cash.Proof.both _ _ _ _ _ _ _ q433 (@Cash.Proof.aj ℝ q11 q359 q420) (@Cash.Proof.aj ℝ q11 q434 q435)
     let q437 := Cash.Proof.node q434 q435
     have q438 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q314 q422) q437
     have q440 := @Cash.Proof.right0 ℝ _ q59 q419 q53 Cash.Proof.z q419 q57 (@Cash.Proof.azl ℝ q11 q419)
     let q441 := Cash.Proof.node q314 q33
     have q442 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q33 q314) q440 (@Cash.Proof.aj ℝ q11 q441 q419)
     let q443 := Cash.Proof.node q34 q52
     let q444 := Cash.Proof.node q441 q419
     have q445 := Cash.Proof.left1 _ _ _ _ _ q442 (@Cash.Proof.aj ℝ q11 q443 q444)
     have q446 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q443 q444) q437
     let q449 := Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps
     let q450 := Cash.Proof.pre q2 1 q449
     let q451 := Cash.Proof.leaf ⟨1, 0, 0⟩ q450
     let q452 := Cash.Proof.pre (Cash.L.Lg q451) 1 Cash.Proof.eps
     let q453 := Cash.Proof.leaf ⟨0, 1, 0⟩ q452
     let q454 := Cash.Proof.node q58 q453
     have q456 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q449)
     have q457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q456 rfl
     have q459 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 p.C))
     have q465 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 p.C) q97
     have q466 := @Cash.Proof.azl ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q89)
     have q467 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) q465 q466
     have q470 := fun (q464 : p.C ≤ 0) => have q468 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q467 q464 :); have q469 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q468) (Cash.L.negD _ _ _ q97 (Cash.L.refute _ _ q102)) :);
       (Cash.L.botD _ q469 :)
     have q471 := fun (q458 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q449) 6) => have q463 := (fun (q460 : 0 < p.C⁻¹) => have q461 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
       (@Cash.Proof.normAtom ℝ _ _) q110 (@Cash.Proof.azr ℝ _ _)) q460 :); have q462 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q461) q458 :); (Cash.L.botD _ q462 :) :); (Or.elim (And.left q459) q463 q470 :)
     have q473 := fun (q455 : Cash.L.D q451 6) => Cash.L.Product.conflict _ _ _ q457 1 _ _ (Cash.L.packD _ _ q146) (Cash.L.refute _ _ q471) q455 (@Eq.refl Bool true)
     have q474 := Eq.trans (@Cash.Rules.div_rule ℝ q11 q2 p.C) (@Cash.Proof.normMul ℝ _ q2 _ _ _ q451 (@Cash.Proof.normAtom ℝ q11 q2) (@Cash.Proof.normAtom ℝ _ _) q457)
     have q475 := @Cash.Proof.cLeaf ℝ q11 q450 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q476 := @Cash.Proof.normNeg ℝ _ (q2 / p.C) q451 (Cash.Proof.leaf ⟨0, 1, 0⟩ q450) q474 q475
     have q477 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) q476 (@Cash.Proof.aj ℝ _ _ _)
     have q478 := @Encoder.Design.Good.lower _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i
     have q479 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q477 q478
     have q480 := @Cash.Proof.cLeaf ℝ q11 q450 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q481 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q163) (Cash.Proof.leaf ⟨0, 1, 0⟩ q450) (Cash.Proof.leaf ⟨0, 1, 0⟩ q163) q451 Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q480 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q482 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) (@Cash.Proof.normAtom ℝ q11 (log q5))
     have q483 := @Cash.Proof.cLeaf ℝ q11 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q484 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q163) q451 (Cash.Proof.leaf ⟨1, 0, 0⟩ q163) Cash.Proof.z q451 q483 (@Cash.Proof.azl ℝ q11 q451)
     let q485 := Cash.Proof.leaf ⟨1, 0, 0⟩ q452
     have q486 := Cash.Proof.left0 _ _ _ _ _ q56 (@Cash.Proof.azl ℝ q11 q485)
     have q487 := @Cash.L.topD ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ q163)
     have q488 := @Cash.Proof.cLeaf ℝ q11 q452 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q489 := @Cash.Proof.both ℝ _ q58 q453 q52 q485 Cash.Proof.z Cash.Proof.z Cash.Proof.z q47 q488 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q492 := fun (q448 : Cash.L.D q454 2) => have q490 := (@Cash.L.negD ℝ _ q454 (Cash.Proof.node q52 q485) 2 q489 q448 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q451) q482 q484 q486 _ _ 6 1 (Cash.L.refute _ _ q473) q487 (Cash.L.negD _ _ 5 q481 (Cash.L.packD _ _ q479)) q490 (@Eq.refl Bool true) :)
     have q493 := @Cash.L.unpackD ℝ q11 q454 Cash.Proof.Kind.ge (Cash.L.refute _ _ q492)
     let q495 := Cash.Proof.pre (Cash.L.Lg q104) 1 Cash.Proof.eps
     let q496 := Cash.Proof.leaf ⟨1, 0, 0⟩ q495
     let q497 := Cash.Proof.node (Cash.Proof.node q496 q314) q310
     have q498 := @Cash.Proof.cLeaf ℝ q11 q495 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q499 := @Cash.Proof.cLeaf ℝ q11 q313 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q500 := Cash.Proof.leaf ⟨0, 1, 0⟩ q495
     let q501 := Cash.Proof.leaf ⟨0, 1, 0⟩ q313
     have q502 := @Cash.Proof.both ℝ _ q500 q501 q496 q314 Cash.Proof.z Cash.Proof.z Cash.Proof.z q498 q499 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q503 := Cash.Proof.left0 _ _ _ _ _ q502 (@Cash.Proof.azl ℝ q11 q73)
     have q504 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q328 (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q104) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q71) q237 (@Cash.Proof.ajs ℝ q11 q314 q496) q503
     have q507 := @Cash.Proof.cLeaf ℝ q11 q495 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q508 := @Cash.Proof.cLeaf ℝ q11 q313 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q509 := @Cash.Proof.both ℝ _ q496 q314 q500 q501 Cash.Proof.z Cash.Proof.z Cash.Proof.z q507 q508 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q510 := Cash.Proof.node q500 q501
     have q511 := @Cash.Proof.both ℝ _ (Cash.Proof.node q496 q314) q310 q510 q73 Cash.Proof.z Cash.Proof.z Cash.Proof.z q509 q257 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q495) (@Eq.refl Bool true)
     have q516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q313) (@Eq.refl Bool true)
     have q517 := @Cash.Proof.mulL ℝ _ q496 q314 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q500 q501 q510 q515 q516 (@Cash.Proof.aj ℝ q11 q500 q501)
     have q518 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q72) rfl
     have q519 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q496 q314) q310 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q510 q73 (Cash.Proof.node q510 q73) q517 q518 (@Cash.Proof.aj ℝ q11 q510 q73)
     let q522 := Cash.Proof.pre (Cash.L.Lg q174) 1 Cash.Proof.eps
     let q523 := Cash.Proof.leaf ⟨1, 0, 0⟩ q522
     let q524 := Cash.Proof.leaf ⟨1, 0, 0⟩ q370
     let q525 := Cash.Proof.leaf ⟨100, 0, 0⟩ q152
     let q526 := Cash.Proof.pre (Cash.L.Lg q525) 1 Cash.Proof.eps
     let q527 := Cash.Proof.leaf ⟨0, 1, 0⟩ q526
     let q528 := Cash.Proof.node q523 (Cash.Proof.node q524 q527)
     have q529 := @Cash.Proof.cLeaf ℝ q11 q522 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q530 := @Cash.Proof.cLeaf ℝ q11 q370 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q531 := Cash.Proof.leaf ⟨1, 0, 0⟩ q526
     have q532 := Cash.Proof.left0 _ _ _ _ _ q530 (@Cash.Proof.azl ℝ q11 q531)
     have q533 := Cash.Proof.both _ _ _ _ _ _ _ q529 q532 (@Cash.Proof.azl ℝ q11 q531)
     have q534 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q369) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q174) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q525) q228
       (@Cash.Proof.ajs ℝ q11 q524 q523) q533
     have q535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q152) rfl
     have q538 := @Cash.Proof.cLeaf ℝ q11 q522 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q539 := @Cash.Proof.cLeaf ℝ q11 q370 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q540 := @Cash.Proof.cLeaf ℝ q11 q526 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q541 := @Cash.Proof.both ℝ _ q524 q527 q401 q531 Cash.Proof.z Cash.Proof.z Cash.Proof.z q539 q540 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q542 := Cash.Proof.leaf ⟨0, 1, 0⟩ q522
     have q543 := @Cash.Proof.both ℝ _ q523 (Cash.Proof.node q524 q527) q542 (Cash.Proof.node q401 q531) Cash.Proof.z Cash.Proof.z Cash.Proof.z q538 q541 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q548 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)) 1 Cash.Proof.eps
     let q549 := Cash.Proof.leaf ⟨0, 1, 0⟩ q548
     let q550 := Cash.Proof.node (Cash.Proof.node q523 q34) q549
     have q551 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q11 q8) (@Cash.Proof.normAtom ℝ q11 (log q8))
     have q552 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q551 (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q174) q191 (@Cash.Proof.aj ℝ _ q39 _) (@Cash.Proof.both ℝ _ _ q549 q39 _ q523 _ q523
       (@Cash.Proof.left1 ℝ _ q523 q34 q39 _ q523 q37 (@Cash.Proof.azr ℝ _ q523)) (@Cash.Proof.cLeaf ℝ _ q548 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q523))
     have q556 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q548) (@Eq.refl Bool true)
     have q557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q522) (@Eq.refl Bool true)
     have q558 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q30) rfl
     have q559 := @Cash.Proof.mulL ℝ _ q523 q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q542 q39 (Cash.Proof.node q542 q39) q557 q558 (@Cash.Proof.aj ℝ q11 q542 q39)
     let q560 := Cash.Proof.leaf ⟨1, 0, 0⟩ q548
     have q561 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q542 q39) q560
     let q564 := Cash.Proof.node q39 q58
     have q565 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q58 q39) (@Cash.Proof.aj ℝ q11 q564 q510)
     let q566 := Cash.Proof.node q560 q453
     have q567 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q453 q560) (@Cash.Proof.aj ℝ q11 q527 q566)
     let q568 := Cash.Proof.node q73 q524
     let q569 := Cash.Proof.node q527 q566
     have q570 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q73 q524) q567 (@Cash.Proof.aj ℝ q11 q568 q569)
     have q571 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q564 q510) (Cash.Proof.node q568 q569)
     let q574 := Cash.Proof.pre (Cash.L.Lg q148) 1 Cash.Proof.eps
     let q575 := Cash.Proof.leaf ⟨0, 1, 0⟩ q574
     let q576 := Cash.Proof.node q258 (Cash.Proof.node q527 q575)
     have q577 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q148) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q525) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q79) q230 (@Cash.Proof.ajs ℝ _ _ q531)
       (@Cash.Proof.left1 ℝ _ q258 _ _ _ q258 (@Cash.Proof.both ℝ _ q527 q575 q531 _ _ _ _ q540 (@Cash.Proof.cLeaf ℝ _ q574 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q258))
     have q581 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q80) rfl
     have q582 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q526) (@Eq.refl Bool true)
     have q583 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q574) (@Eq.refl Bool true)
     let q584 := Cash.Proof.leaf ⟨1, 0, 0⟩ q574
     have q585 := Cash.Proof.mulL _ _ _ _ _ _ q582 q583 (@Cash.Proof.aj ℝ q11 q531 q584)
     have q586 := @Cash.Proof.aj ℝ q11 q81 (Cash.Proof.node q531 q584)
     let q589 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps
     let q590 := Cash.Proof.leaf ⟨1, 0, 0⟩ q589
     let q591 := Cash.Proof.node q590 (Cash.Proof.node q352 q575)
     have q592 := @Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
     have q593 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q11 q3) (@Cash.Proof.normAtom ℝ q11 q3) (@Cash.Proof.normAtom ℝ q11 q74)) (@Cash.Proof.normAtom ℝ q11 (log q3⁻¹))
     have q594 := @Cash.Proof.cLeaf ℝ q11 q589 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q595 := @Cash.Proof.left0 ℝ _ q347 q584 q352 Cash.Proof.z q584 q350 (@Cash.Proof.azl ℝ q11 q584)
     have q596 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) (Cash.Proof.node q347 q584) q590 q352 Cash.Proof.z q584 q584 q594 q595 (@Cash.Proof.azl ℝ q11 q584)
     have q597 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q592 q593 (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q148) q222 (@Cash.Proof.aj ℝ q11 q590 q352) q596
     have q599 := @Cash.Proof.cLeaf ℝ q11 q589 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q600 := @Cash.Proof.cLeaf ℝ q11 q574 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q601 := @Cash.Proof.both ℝ _ q352 q575 q347 q584 Cash.Proof.z Cash.Proof.z Cash.Proof.z q344 q600 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q602 := @Cash.Proof.both ℝ _ q590 (Cash.Proof.node q352 q575) (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) (Cash.Proof.node q347 q584) Cash.Proof.z Cash.Proof.z Cash.Proof.z q599 q601 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     let q607 := Cash.Proof.node (Cash.Proof.node q40 q412) q353
     have q613 := @Cash.Proof.cLeaf ℝ q11 q574 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q614 := @Cash.Proof.right0 ℝ _ q575 q353 q584 Cash.Proof.z q353 q613 (@Cash.Proof.azl ℝ q11 q353)
     have q615 := @Cash.Proof.right1 ℝ _ q352 (Cash.Proof.node q575 q353) q584 q353 q355 q614 (@Cash.Proof.aj ℝ q11 q352 q353)
     have q616 := Cash.Proof.left1 _ _ _ _ _ q615 (@Cash.Proof.aj ℝ q11 q531 q355)
     let q617 := Cash.Proof.node q531 q355
     have q618 := Cash.Proof.left1 _ _ _ _ _ q616 (@Cash.Proof.aj ℝ q11 q81 q617)
     have q619 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q40 (Cash.Proof.node q590 q412)) (Cash.Proof.node q81 q617)
     let q622 := Cash.Proof.node q549 q413
     let q623 := Cash.Proof.node q496 q622
     have q624 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q107 q420 (@Cash.Proof.invOther ℝ _ q10 q10 q125 q107 q119 q119 (@Cash.Proof.normAtom ℝ q11 q67)) (@Cash.Proof.normAtom ℝ q11 q408)) (@Cash.L.linkAtom ℝ _ _ _)
       (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q104) q200 (@Cash.Proof.ajs ℝ q11 q420 q560) (@Cash.Proof.left1 ℝ _ q496 q622 _ _ q496 (@Cash.Proof.both ℝ _ q549 q413 q560 q420 _ _ _ (@Cash.Proof.cLeaf ℝ _ q548 _ _
       (@Eq.refl Bool true)) q417 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q496))
     let q629 := Cash.Proof.node q590 (Cash.Proof.node q25 q453)
     have q630 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q592 (@Cash.L.linkGiven ℝ _ _ _ _ q25 (@Cash.Proof.invOther ℝ _ _ _ q90 _ (@Cash.Proof.normAtom ℝ q11 p.C) (@Cash.Proof.normAtom ℝ q11 p.C) (@Cash.Proof.normAtom ℝ _ _))
       (@Cash.Proof.normAtom ℝ q11 (log p.C⁻¹))) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q451) q457 (@Cash.Proof.aj ℝ q11 q590 q25) (@Cash.Proof.both ℝ _ _ _ q590 q25 _ q485 q485 q594 (@Cash.Proof.left0 ℝ _ q19 q485 q25 _ q485 q22
       (@Cash.Proof.azl ℝ q11 q485)) (@Cash.Proof.azl ℝ q11 q485))
     have q631 := @Cash.L.weaken ℝ _ q451 1 3 rfl (Cash.L.refute _ _ q473)
     have q633 := fun (q628 : Cash.L.D q629 3) => Cash.L.orClash _ _ _ _ q630 q631 (@Cash.L.negD ℝ _ q629 _ 3 (@Cash.Proof.both ℝ _ q590 _ _ _ _ _ _ q599 (@Cash.Proof.both ℝ _ q25 q453 q19 q485 _ _ _ q16 q488
       (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q628)
     have q634 := @Cash.L.unpackD ℝ q11 q629 Cash.Proof.Kind.eq (Cash.L.refute _ _ q633)
     have q635 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q589) (@Eq.refl Bool true)
     have q636 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q15) rfl
     have q637 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q452) (@Eq.refl Bool true)
     have q638 := @Cash.Proof.mulL ℝ _ q25 q453 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q19 q485 (Cash.Proof.node q19 q485) q636 q637 (@Cash.Proof.aj ℝ q11 q19 q485)
     have q639 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) (Cash.Proof.node q19 q485)
     have q640 := Cash.Proof.heqMul _ _ _ q634 (Cash.Proof.mulL _ _ _ _ _ _ q635 q638 q639)
     have q642 := @Cash.Proof.left0 ℝ _ q590 q412 (Cash.Proof.leaf ⟨0, 1, 0⟩ q589) Cash.Proof.z q412 q599 (@Cash.Proof.azl ℝ q11 q412)
     let q643 := Cash.Proof.node q496 q40
     have q644 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q40 q496) q642 (@Cash.Proof.aj ℝ q11 q643 q412)
     let q645 := Cash.Proof.node q622 q485
     let q646 := Cash.Proof.node q19 q81
     let q647 := Cash.Proof.node q617 q645
     have q648 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q81 q19) (@Cash.Proof.aj ℝ q11 q617 q645) (@Cash.Proof.aj ℝ q11 q646 q647)
     have q649 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q643 q412) (Cash.Proof.node q646 q647)
     let q651 := Cash.Proof.node q501 q40
     have q652 := Cash.Proof.both _ _ _ _ _ _ _ q498 (@Cash.Proof.aj ℝ q11 q501 q40) (@Cash.Proof.azl ℝ q11 q651)
     have q653 := Cash.Proof.right0 _ _ _ _ _ q652 (@Cash.Proof.aj ℝ q11 q651 q412)
     have q654 := @Cash.Proof.aj ℝ q11 q564 (Cash.Proof.node q651 q412)
     have q655 := @Cash.Proof.right0 ℝ _ q531 q355 q527 Cash.Proof.z q355 q540 (@Cash.Proof.azl ℝ q11 q355)
     have q656 := @Cash.Proof.cLeaf ℝ q11 q548 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q657 := @Cash.Proof.right0 ℝ _ q549 q413 q560 Cash.Proof.z q413 q656 (@Cash.Proof.azl ℝ q11 q413)
     have q658 := @Cash.Proof.both ℝ _ q560 q453 q622 q485 q413 Cash.Proof.z q413 q657 q488 (@Cash.Proof.azr ℝ q11 q413)
     have q659 := @Cash.Proof.both ℝ _ q527 q566 q617 q645 q355 q413 (Cash.Proof.node q355 q413) q655 q658 (@Cash.Proof.aj ℝ q11 q355 q413)
     let q660 := Cash.Proof.node q19 q73
     let q661 := Cash.Proof.node q81 q524
     have q662 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q73 q19) (@Cash.Proof.ajs ℝ q11 q524 q81) (@Cash.Proof.aj ℝ q11 q660 q661)
     have q663 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q660 q661) (Cash.Proof.node q355 q413)
     have q664 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q653 q654) (Cash.Proof.both _ _ _ _ _ _ _ q662 q659 q663) (@Cash.Proof.aj ℝ _ _ _)
     have q666 := @Cash.Proof.right1 ℝ _ q19 q73 q310 Cash.Proof.z q19 q257 (@Cash.Proof.azr ℝ q11 q19)
     have q667 := @Cash.Proof.cLeaf ℝ q11 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q668 := @Cash.Proof.left1 ℝ _ q18 q258 q81 Cash.Proof.z q18 q667 (@Cash.Proof.azr ℝ q11 q18)
     have q669 := @Cash.Proof.both ℝ _ q362 q401 q81 q524 q18 Cash.Proof.z q18 q668 q530 (@Cash.Proof.azr ℝ q11 q18)
     have q670 := @Cash.Proof.both ℝ _ q310 q432 q660 q661 q19 q18 (Cash.Proof.node q19 q18) q666 q669 (@Cash.Proof.aj ℝ q11 q19 q18)
     have q671 := Cash.Proof.both _ _ _ _ _ _ _ q354 q410 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
     have q672 := Cash.Proof.both _ _ _ _ _ _ _ q670 q671 (@Cash.Proof.azr ℝ _ _)
     have q673 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q443 q444 q564 _ _ _ _ (@Cash.Proof.both ℝ _ q34 q52 q39 q58 _ _ _ q37 q56 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q441 q419 q651 q412 _ _ _
       (@Cash.Proof.both ℝ _ q314 q33 q501 q40 _ _ _ q508 q38 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q406 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q672 (@Cash.Proof.azl ℝ _ _)
     have q676 := fun (q1 : ¬q2 / q3 * (100 / q5 * (q8 * q9)) ≤ 100 * p.C * (1 / q10 * q9)) => have q241 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q240 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q248 := (Cash.L.posScaleD _ _ _ 2
       (@Cash.Proof.hpos ℝ q11 (⟨1, 0, 99⟩) rfl) q247 (Cash.L.negD _ _ 1 q244 (Cash.L.packD _ _ q241)) :); have q255 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q254 (Cash.L.negD _ _ _ q251 q248) :);
       have q265 := (fun (q196 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) 6) => have q260 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q253 q196 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q79) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q71) q256 q259 _ _ _ 7 q260 q220 q255 (Cash.L.negD _ _ _ q263 (@Cash.L.topD ℝ q11 q82)) (@Eq.refl Bool true) :) :); have q267 := (fun
       (q147 : Cash.L.D q148 6) => Cash.L.Product.conflict _ _ _ q150 _ _ _ q147 (Cash.L.refute _ _ q195) (Cash.L.refute _ _ q265) rfl :); have q269 := (fun (q145 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) 6) =>
       Cash.L.Product.conflict _ _ _ q222 1 _ _ (Cash.L.packD _ _ q146) q145 (Cash.L.refute _ _ q267) (@Eq.refl Bool true) :); have q271 := (fun (q138 : q74 ≤ 0) => have q144 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q143 q138 :);
       have q270 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q144) (Cash.L.negD _ _ _ q140 (Cash.L.refute _ _ q269)) :); (Cash.L.botD _ q270 :) :); have q276 := (fun (q136 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q116) 6) => have q275 := (fun
       (q272 : 0 < q3) => have q273 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q3) q110 (@Cash.Proof.azr ℝ _ _)) q272 :); have q274 := (Cash.L.intersect _ 1 _
       (Cash.L.packD _ _ q273) q136 :); (Cash.L.botD _ q274 :) :); (Or.elim q137 q271 q275 :) :); have q278 := (fun (q124 : Cash.L.D q125 6) => Cash.L.Product.conflict _ _ _ q118 _ _ _ (Cash.L.refute _ _ q135)
       (Cash.L.refute _ _ q276) q124 rfl :); have q280 := (fun (q115 : q10 ≤ 0) => have q123 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 q115 :); have q279 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q123) (Cash.L.negD _ _ _ q121
       (Cash.L.refute _ _ q278)) :); (Cash.L.botD _ q279 :) :); have q281 := (fun (q105 : Cash.L.D q107 6) => have q114 := (fun (q109 : 0 < q67) => have q112 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q111 q109 :);
       have q113 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q112) q105 :); (Cash.L.botD _ q113 :) :); (Or.elim (And.left q108) q114 q280 :) :); have q297 := (fun (q295 : Cash.L.D q153 6) => Cash.L.Product.conflict _ _ _ q150 _ _ _
       (Cash.L.refute _ _ q267) q295 (Cash.L.refute _ _ q265) rfl :); have q299 := (fun (q294 : Cash.L.D q174 6) => Cash.L.Product.conflict _ _ _ q154 _ _ _ (Cash.L.refute _ _ q172) q294 (Cash.L.refute _ _ q297) rfl :); have q301 := (fun
       (q282 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q68) 6) => Cash.L.Product.conflict _ _ _ q191 _ _ _ (Cash.L.refute _ _ q293) q282 (Cash.L.refute _ _ q299) rfl :); have q303 := (fun (q103 : Cash.L.D q104 6) =>
       Cash.L.Product.conflict _ _ _ q200 _ _ _ (Cash.L.refute _ _ q281) (Cash.L.refute _ _ q301) q103 (@Eq.refl Bool true) :); have q305 := (fun (q84 : Cash.L.D q85 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q102)
       (Cash.L.refute _ _ q303) q84 rfl :); have q306 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q83 (Cash.L.refute _ _ q305) :); have q309 := (fun (q66 : Cash.L.D q82 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q79) (@Cash.L.linkAtom ℝ q11 Cash.L.Rules.realLaw q71) q256 q259 _ _ _ 6 q307 q306 q255 (Cash.L.negD _ _ _ q263 q66) (@Eq.refl Bool true) :); have q311 := (@Cash.L.unpackD ℝ q11
       (Cash.Proof.node q310 q258) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q263 (Cash.L.refute _ _ q309)) :); have q367 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q311 q361 (Cash.Proof.right1 _ _ _ _ _ q365 q366) :);
       have q439 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q367 q429 (Cash.Proof.both _ _ _ _ _ _ _ q431 q436 q438) :); have q447 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q65 q439
       (Cash.Proof.right0 _ _ _ _ _ q445 q446) :); have q505 := (@Cash.L.weaken ℝ _ q85 1 3 rfl (Cash.L.refute _ _ q305) :); have q506 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q83 q505 :); have q513 := (fun
       (q494 : Cash.L.D q497 3) => Cash.L.orClash _ _ _ _ q504 q506 (Cash.L.negD _ _ _ q511 q494) :); have q514 := (@Cash.L.unpackD ℝ q11 q497 Cash.Proof.Kind.eq (Cash.L.refute _ _ q513) :); have q520 := (Cash.Proof.hadd _ _ _ _ _ q493
       (Cash.Proof.heqMul _ _ _ q514 q519) (@Cash.Proof.both ℝ _ q58 q453 q510 q73 _ _ _ (@Cash.Proof.aj ℝ _ q58 q510) (@Cash.Proof.ajs ℝ _ q453 q73) (@Cash.Proof.aj ℝ _ _ _)) :); have q536 := (@Cash.L.weaken ℝ _ q153 1 3 rfl
       (Cash.L.refute _ _ q297) :); have q537 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q535 q536 :); have q545 := (fun (q521 : Cash.L.D q528 3) => Cash.L.orClash _ _ _ _ q534 q537
       (Cash.L.negD _ _ _ q543 q521) :); have q546 := (@Cash.L.unpackD ℝ q11 q528 Cash.Proof.Kind.eq (Cash.L.refute _ _ q545) :); have q553 := (@Cash.L.weaken ℝ _ q174 1 3 rfl (Cash.L.refute _ _ q299) :); have q554 := (fun
       (q547 : Cash.L.D q550 3) => Cash.L.orClash _ _ _ _ q552 q553 q547 :); have q555 := (@Cash.L.unpackD ℝ q11 q550 Cash.Proof.Kind.eq (Cash.L.refute _ _ q554) :); have q562 := (Cash.Proof.heqMul _ _ _ q555
       (Cash.Proof.mulL _ _ _ _ _ _ q559 q556 q561) :); have q563 := (Cash.Proof.hadd _ _ _ _ _ q546 q562 (@Cash.Proof.both ℝ _ q523 _ _ q560 q39 _ _ (@Cash.Proof.right0 ℝ _ q542 q39 q523 _ q39 q538 (@Cash.Proof.azl ℝ _ q39))
       (@Cash.Proof.left1 ℝ _ q524 q527 q560 _ _ (@Cash.Proof.aj ℝ _ q527 q560) (@Cash.Proof.aj ℝ _ q524 _)) (@Cash.Proof.aj ℝ _ q39 _)) :); have q572 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q520 q563
       (Cash.Proof.both _ _ _ _ _ _ _ q565 q570 q571) :); have q579 := (fun (q573 : Cash.L.D q576 3) => Cash.L.orClash _ _ _ _ q577 (@Cash.L.posScaleD ℝ _ _ q79 _ 3 (@Cash.Proof.hpos ℝ q11 (⟨100, 0, 0⟩) rfl) q253 (@Cash.L.weaken ℝ _ _ 1 3
       (@Eq.refl Bool true) (Cash.L.refute _ _ q265))) q573 :); have q580 := (@Cash.L.unpackD ℝ q11 q576 Cash.Proof.Kind.eq (Cash.L.refute _ _ q579) :); have q587 := (Cash.Proof.heqMul _ _ _ q580
       (Cash.Proof.mulL _ _ _ _ _ _ q581 q585 q586) :); have q598 := (@Cash.L.weaken ℝ _ q148 1 3 rfl (Cash.L.refute _ _ q267) :); have q604 := (fun (q588 : Cash.L.D q591 3) => Cash.L.orClash _ _ _ _ q597 q598
       (Cash.L.negD _ _ _ q602 q588) :); have q605 := (@Cash.L.unpackD ℝ q11 q591 Cash.Proof.Kind.eq (Cash.L.refute _ _ q604) :); have q608 := (@Cash.L.weaken ℝ _ q125 1 3 rfl (Cash.L.refute _ _ q278) :); have q610 := (fun
       (q606 : Cash.L.D q607 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ _ q125 q40 q353 q419 _ _ (@Cash.L.linkGiven ℝ _ _ q7 _ q40 (@Cash.Proof.normAtom ℝ q11 q7) (@Cash.Proof.normAtom ℝ q11 (log q7)))
       (@Cash.L.linkGiven ℝ _ _ q3 _ q353 (@Cash.Proof.normAtom ℝ q11 q3) (@Cash.Proof.normAtom ℝ q11 (log q3))) (@Cash.L.linkGiven ℝ _ _ q10 q125 q419 q119 (@Cash.Proof.normAtom ℝ q11 q404)) q118 (@Cash.Proof.aj ℝ _ q40 q353)
       (@Cash.Proof.both ℝ _ _ q346 q40 q353 q419 _ q419 (@Cash.Proof.left0 ℝ _ q33 q419 q40 _ q419 q38 (@Cash.Proof.azl ℝ q11 q419)) q351 (@Cash.Proof.azr ℝ _ q419))) q608 (@Cash.L.negD ℝ _ q607 _ 3
       (@Cash.Proof.both ℝ _ _ q353 _ q346 _ _ _ (@Cash.Proof.both ℝ _ q40 q412 q33 q419 _ _ _ q28 q416 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q341 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) q606) :);
       have q611 := (@Cash.L.unpackD ℝ q11 q607 Cash.Proof.Kind.eq (Cash.L.refute _ _ q610) :); have q612 := (Cash.Proof.hadd _ _ _ _ _ q605 q611 (@Cash.Proof.both ℝ _ q590 _ _ q353 _ _ _ (@Cash.Proof.right1 ℝ _ q40 q412 q590 _ _
       (@Cash.Proof.aj ℝ _ q590 q412) (@Cash.Proof.aj ℝ _ q40 _)) (@Cash.Proof.left1 ℝ _ q352 q575 q353 _ _ (@Cash.Proof.aj ℝ _ q575 q353) (@Cash.Proof.aj ℝ _ q352 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q620 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q587 q612 (Cash.Proof.right1 _ _ _ _ _ q618 q619) :); have q625 := (@Cash.L.weaken ℝ _ q104 1 3 rfl (Cash.L.refute _ _ q303) :); have q626 := (fun (q621 : Cash.L.D q623 3) =>
       Cash.L.orClash _ _ _ _ q624 q625 q621 :); have q627 := (@Cash.L.unpackD ℝ q11 q623 Cash.Proof.Kind.eq (Cash.L.refute _ _ q626) :); have q641 := (Cash.Proof.hadd _ _ _ _ _ q627 q640 (@Cash.Proof.both ℝ _ q496 q622 _ _ _ _ _
       (@Cash.Proof.aj ℝ _ q496 _) (@Cash.Proof.right1 ℝ _ q19 q485 q622 _ _ (@Cash.Proof.aj ℝ _ q622 q485) (@Cash.Proof.aj ℝ _ q19 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q650 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q620 q641 (Cash.Proof.both _ _ _ _ _ _ _ q644 q648 q649) :); have q665 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q572 q650 q664 :);
       have q674 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q447 q665 q673 :); have q675 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q674 (@Cash.Proof.both ℝ _ q25 _ q19 q18 _ _ _ q16 q13
       (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) :); (Cash.Proof.hfalse q675 :)
     exact Classical.byContradiction q676)

/-- Message entropy cap. -/
def cap := p.u * p.size

variable {p} [Fintype N]

namespace Raw
variable {ι : K →+* F} (a : p.Raw P ι N)

theorem base (i) :
    lanes N * (p.shelf i - 9 * p.error i) ≤
    log (a.s i).card - lanes N * (p.band i).ell := by
  unfold shelf ideal error
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := ∑ σ, rexp (-p.prec i σ)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 7)
   have q4 := @HR.Alphabet.size _ _ qi4 _ _ _ _ _ (@letters _ _ qi2 S _ _ qi4 p P ι N qi5 a i)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   have q9 := fun (q1 : ¬Nat.cast (Fintype.card N) * (HR.vol K (p.w i) - Band.ell (p.band i) + 4 * q2 - 9 * q2) ≤ log (Nat.cast (Finset.card (a.s i))) - Nat.cast (Fintype.card N) * Band.ell (p.band i)) =>
     have q6 : ((Nat.cast (Fintype.card N) * (HR.vol K (p.w i) - 5 * q2)) : ℝ) ≤ (log (Nat.cast (Finset.card (a.s i)))) := (q4 :);
     have q7 : ((log (Nat.cast (Finset.card (a.s i))) - Nat.cast (Fintype.card N) * Band.ell (p.band i)) : ℝ) < (Nat.cast (Fintype.card N) * (HR.vol K (p.w i) - Band.ell (p.band i) + 4 * q2 - 9 * q2)) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination q6 + q7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q9)

variable [Nonempty N]

theorem entropy :
    p.cap + ∑ i, p.limit i ≤ p.t.eu K N * a.x.e + 9 * p.eps := by
  have b : lanes N * (p.size + ∑ i, (p.shelf i - 9 * p.error i)) ≤ a.x.e := by
    rw [a.ok.e,p.log_card,mul_add,Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => a.base i)
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left b (by (set_option backward.isDefEq.respectTransparency false in
                                      rename_i qi1 qi2 qi3 qi4
                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos p.t _ _ qi2 _ _ qi4)
                                      have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu p.t K N)) q5
                                      have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps))
                                      have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                      have q11 := fun (q1 : ¬0 ≤ Wing.eu p.t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3)
                                        (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                      exact Classical.byContradiction q11)))
    (mul_le_mul_of_nonneg_left p.errors (by norm_num)))
  simp_rw [limit]
  rw [p.emul,cap,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
  exact le_of_eq (by ring)

theorem liquid :
    p.t.hu N * a.x.liquid (p.ticket ι a.msg) ≤
    p.θ * p.cap + ∑ i, (p.refCost i + p.price i * p.limit i) + 100 * p.C * p.eps := by
  have b := a.ok.liquid p.depth p.depth_pos p.cue (by
    intro i l σ
    obtain ⟨c,e⟩ := p.good.forecast i σ
    exact ⟨fun z => c (z l),fun m => e (m l)⟩)
  apply (mul_le_mul_of_nonneg_left b (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 qi2 qi3 qi4
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.hu_pos p.t _ _ qi4)
                                          have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu p.t N)) q5
                                          have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps))
                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                          have q11 := fun (q1 : ¬0 ≤ Wing.hu p.t N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8 (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3)
                                            (Cash.L.negD _ _ 1 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                          exact Classical.byContradiction q11))).trans
  rw [p.cue_cost,mul_add,p.hmul,Finset.mul_sum,add_assoc]
  apply add_le_add
  · rw [cap,mul_left_comm p.θ,←mul_assoc p.u,←p.postage_eq,
      mul_assoc p.h,←p.hmul (N := N),rate]
    exact le_of_eq (by ring)
  · apply (Finset.sum_le_sum fun i _ => p.sensor_fee i).trans
    rw [Finset.sum_add_distrib,←Finset.mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left p.errors (by (set_option backward.isDefEq.respectTransparency false in
                                                                     rename_i qi1 qi2 _ _
                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                                                     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                     let q4 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                                     have q5 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                     have q6 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q7 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                     have q8 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
                                                                     have q9 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                                                                     have q10 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
                                                                     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 100) (@Cash.Proof.normAtom ℝ q3 p.C) q10
                                                                     have q12 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                                                     have q13 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 100, 0⟩ q4)
                                                                     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q11 q12) q13
                                                                     have q17 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                                                     have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q19 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                     have q21 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                     have q22 := Cash.Proof.both _ _ _ _ _ _ _ q6 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                     have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.C) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                       (@Cash.Proof.normOne ℝ _) q18) (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
                                                                     have q24 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q22 (Cash.L.packD _ _ q23))
                                                                     have q26 := fun (q1 : ¬0 ≤ 100 * p.C) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.L.posScaleD _ _ _ 2
                                                                       (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 99⟩) rfl) q8 (Cash.L.negD _ _ 1 q9 (Cash.L.packD _ _ q15)) :);
                                                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q6 q7) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q16 q17 q24
                                                                          (@Cash.L.topD ℝ _ _) rfl :)
                                                                     exact Classical.byContradiction q26)))

end Raw
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
