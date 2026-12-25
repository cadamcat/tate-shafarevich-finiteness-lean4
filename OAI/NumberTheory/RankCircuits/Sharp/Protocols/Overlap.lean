-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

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

open Spectrum

structure Overlap (b l r : Band) : Prop where
  left : l.a = b.a
  right : r.b = b.b
  overlap : r.a < l.b

variable {b l r : Band} {ι : K →+* F} {m : ℕ}

theorem Overlap.tag (h : Overlap b l r) {x : Desk P α} {X : α → 𝓞 K}
    (left : PowerTag ι l m x X) (right : PowerTag ι r m x X) :
    PowerTag ι b m x X := by
  obtain ⟨z,p,q⟩ := exists_between h.overlap
  intro v G c hc
  rcases le_or_gt z c.a with low|low
  · exact right v G c ⟨p.trans_le low, by rw [h.right]; exact hc.2⟩
  rcases le_or_gt c.b z with high|high
  · exact left v G c ⟨by rw [h.left]; exact hc.1, high.trans_lt q⟩
  let i : Band := ⟨c.a,z,c.pos,low⟩
  let j : Band := ⟨z,c.b,c.pos.trans low,high⟩
  have e : G.slab c ∩ half G.H z = G.slab i := by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,G.inner_H]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans high⟩,h.2⟩⟩
  have f : G.slab c ∩ half (-G.H) (-z) = G.slab j := by
    ext k
    rw [Set.mem_inter_iff,G.mem_slab,G.mem_slab,mem_half,inner_neg_left,G.inner_H,
      neg_lt_neg_iff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨low.trans h.1,h.2⟩,h.1⟩⟩
  have cut : IsCut (G.slab c) G.H z := ⟨G.slab_cell _,G.H_ne_zero,fun _ => j.pos.ne'⟩
  let component (b : Band) := (x.world v).M.oe G (G.slab b) ((x.world v).signal X)
  have eq : component i + component j = component c := by
    apply Over.ext (Module.Free.chooseBasis ℤ (𝓞 K))
    intro a
    rw [map_add]
    unfold component
    rw [Model.coord_oe,Model.coord_oe,Model.coord_oe,←e,←f]
    exact (x.world v).M.wact.cut G cut _
  unfold component at eq
  rw [World.Tag,←eq]
  exact add_mem (left v G i ⟨by rw [h.left]; exact hc.1,q⟩)
    (right v G j ⟨p,by rw [h.right]; exact hc.2⟩)

theorem Overlap.batch (h : Overlap b l r) {x : Batch P K}
    (left : x.Tagged ι l m) (right : x.Tagged ι r m) :
    x.Tagged ι b m := fun a => h.tag (left a) (right a)

structure HalfBand (b c : Band) : Prop where
  short : c.b ≤ (3/2)*c.a
  length : b.ell ≤ 16*c.ell

set_option maxHeartbeats 4000000 in
private theorem tangent (b : Band) :
    (b.b - b.a)/b.b ≤ b.ell ∧ b.ell ≤ (b.b - b.a)/b.a := by
  rw [Band.ell,sub_div,sub_div]
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := log (b.b / b.a)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q5 := b.b⁻¹
                      let q6 := Cash.Proof.pre b.a 1 Cash.Proof.eps
                      let q7 := Cash.Proof.pre q5 1 q6
                      let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                      let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                      let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                      let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                      let q12 := Cash.Proof.node q8 q11
                      have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q14 := Cash.Proof.left0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q4 q9)
                      have q16 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q6)
                      have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q19 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q18 q19
                      have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Band.pos b)
                      let q23 := Cash.Proof.pre q5 1 Cash.Proof.eps
                      have q24 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.b))
                      let q30 := Cash.Proof.pre b.b 1 Cash.Proof.eps
                      have q31 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q31
                      have q33 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                      have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q32 q33
                      let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                      have q38 := @Cash.Proof.cLeaf ℝ q4 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q39 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
                      have q40 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q41 := Cash.Proof.both _ _ _ _ _ _ _ q31 q40 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q42 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q42
                      have q44 := @Cash.Proof.aj ℝ q4 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q43 q44
                      have q46 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q45 (Band.lt b)
                      have q47 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (log b.a))
                      have q48 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (log b.b))
                      let q49 := Cash.Proof.pre (log b.b) 1 Cash.Proof.eps
                      have q50 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q51 := Cash.Proof.pre (log b.a) 1 Cash.Proof.eps
                      let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                      have q53 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q4 q52)
                      let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
                      have q56 := fun (q36 : Cash.L.D q37 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q47 q48 (Cash.Proof.left0 _ _ _ _ _ q38 q39) q53 1 _ 2 _ (Cash.L.packD _ _ q21) q36 (Cash.L.negD _ _ 1 q41 (Cash.L.packD _ _ q46))
                        (@Cash.L.topD ℝ q4 (Cash.Proof.node q52 q54)) (@Eq.refl Bool true)
                      have q58 := fun (q29 : b.b ≤ 0) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q29 :); have q57 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q35) (Cash.L.negD _ _ _ q31 (Cash.L.refute _ _ q56)) :);
                        (Cash.L.botD _ q57 :)
                      have q59 := fun (q22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) 6) => have q28 := (fun (q25 : 0 < q5) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _
                        (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q25 :); have q27 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ q26) q22 :); (Cash.L.botD _ q27 :) :); (Or.elim (And.left q24) q28 q58 :)
                      have q61 := fun (q15 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q17 1 _ _ (Cash.L.packD _ _ q21) (Cash.L.refute _ _ q59) q15 rfl
                      have q62 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q63 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q64 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                      have q66 := @Cash.Proof.both ℝ _ q8 q11 q9 q65 Cash.Proof.z Cash.Proof.z Cash.Proof.z q63 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q67 := Cash.Proof.both _ _ _ _ _ _ _ q62 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q69 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) q14 (@Cash.Proof.left1 ℝ _ _ _ q11 q9 _
                        (@Cash.Proof.left1 ℝ _ q9 _ q11 _ q9 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.aj ℝ _ _ q9)) (Cash.L.refute _ _ q61) (Cash.L.negD _ _ _ q67 q3)
                      have q70 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q9 q65)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q67 (Cash.L.refute _ _ q69))
                      let q72 := Cash.Proof.pre b.b 1 q23
                      let q73 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
                      have q76 := @Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q56)
                      have q78 := fun (q74 : b.b = 0) => have q75 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 q74 :); have q77 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q75) (Cash.L.negD _ _ _ q31 q76) :); (Cash.L.botD _ q77 :)
                      have q80 := Cash.Proof.preL b.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q23)
                      have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
                      let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                      have q83 := @Cash.Proof.normMul ℝ _ b.b q5 q37 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q82 (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 q5) q81
                      have q84 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q85 := @Cash.Proof.normNeg ℝ _ (b.b * q5) q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q83 q84
                      have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q85 (@Cash.Proof.aj ℝ _ _ _)
                      have q90 := fun (q71 : Cash.L.D q73 3) => have q89 := (fun (q79 : b.b * q5 = 1) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 q79 :); have q88 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q87) q71 :);
                        (Cash.L.botD _ q88 :) :); (Or.elim (And.right (And.right q24)) q78 q89 :)
                      have q91 := @Cash.L.unpackD ℝ q4 q73 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90)
                      have q92 := @Cash.Proof.cLeaf ℝ q4 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.b)) q92
                      let q94 := Cash.Proof.pre (log b.b⁻¹) 1 Cash.Proof.eps
                      have q95 := @Cash.Proof.cLeaf ℝ q4 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.b⁻¹)) q95
                      let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
                      have q98 := Cash.Proof.normSub _ _ _ _ _ q93 q96 (@Cash.Proof.ajs ℝ q4 q54 q97)
                      have q99 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q98 (And.right (And.right (Cash.L.Rules.inv b.b)))
                      have q100 := @Cash.Proof.cLeaf ℝ q4 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q101 := Cash.Proof.both _ _ _ _ _ _ _ q100 q50 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                      have q103 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q101 (Cash.L.packD _ _ q99))
                      have q104 := Cash.Proof.hadd _ _ _ _ _ q91 q103 (@Cash.Proof.right0 ℝ _ q102 _ q73 _ _ (@Cash.Proof.left1 ℝ _ _ _ q102 _ _ (@Cash.Proof.aj ℝ _ _ q102) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                      have q105 := Eq.trans (@Cash.Rules.div_rule ℝ q4 b.a b.b) (@Cash.Proof.normMul ℝ _ _ q5 _ _ q9 (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 q5) q17)
                      have q106 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q107 := @Cash.Proof.normNeg ℝ _ (b.a / b.b) q9 q8 q105 q106
                      have q108 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.b) q83) q107 (@Cash.Proof.aj ℝ q4 q82 q8)
                      let q109 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      have q110 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q111 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q110
                      let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
                      have q113 := @Cash.Proof.aj ℝ q4 q82 (Cash.Proof.node q8 q112)
                      have q114 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q8 q112) q113
                      have q116 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a)) q116
                      let q118 := Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps
                      have q119 := @Cash.Proof.cLeaf ℝ q4 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹)) q119
                      let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
                      let q122 := Cash.Proof.leaf ⟨0, 1, 0⟩ q118
                      have q123 := Cash.Proof.normSub _ _ _ _ _ q117 q120 (@Cash.Proof.ajs ℝ q4 q121 q122)
                      have q124 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q123 (And.right (And.right (Cash.L.Rules.inv b.a)))
                      have q125 := @Cash.Proof.cLeaf ℝ q4 q118 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q126 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      let q128 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
                      have q129 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q128 q52) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q127 (Cash.L.packD _ _ q124))
                      let q132 := Cash.Proof.node q128 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q112)
                      let q133 := Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps
                      have q134 := Cash.Proof.preL b.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q133)
                      have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q134 rfl
                      have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q135
                      have q137 := Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.a) q136
                      have q138 := Cash.L.linkGiven _ _ _ q137 (@Cash.Proof.normAtom ℝ q4 q2)
                      have q139 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q48 (@Cash.L.linkGiven ℝ _ _ _ _ q128 (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ _ _))
                        (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹))) q138 q135 (@Cash.Proof.ajs ℝ _ _ q128) (@Cash.Proof.both ℝ _ q122 _ q128 _ _ _ _ q125 (@Cash.Proof.left0 ℝ _ q54 _ _ _ _ q50 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                      let q141 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 q133)
                      have q143 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.a))
                      have q149 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                      have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q43 q149
                      have q153 := fun (q148 : b.a ≤ 0) => have q151 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q150 q148 :); have q152 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q151) (Cash.L.negD _ _ 1 q42
                        (Cash.L.packD _ _ q21)) :); (Cash.L.botD _ q152 :)
                      have q154 := fun (q142 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) 6) => have q147 := (fun (q144 : 0 < b.a⁻¹) => have q145 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                        (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q144 :); have q146 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ q145) q142 :); (Cash.L.botD _ q146 :) :); (Or.elim (And.left q143) q147 q153 :)
                      have q156 := fun (q140 : Cash.L.D q141 6) => Cash.L.Product.conflict _ _ _ q135 _ _ _ (Cash.L.refute _ _ q56) (Cash.L.refute _ _ q154) q140 rfl
                      have q157 := @Cash.L.weaken ℝ _ q141 1 3 rfl (Cash.L.refute _ _ q156)
                      have q158 := @Cash.Proof.cLeaf ℝ q4 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
                      have q160 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q112 q54 q159 Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q158 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q161 := Cash.Proof.both _ _ _ _ _ _ _ q119 q160 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q163 := fun (q131 : Cash.L.D q132 3) => Cash.L.orClash _ _ _ _ q139 q157 (Cash.L.negD _ _ _ q161 q131)
                      have q164 := @Cash.L.unpackD ℝ q4 q132 Cash.Proof.Kind.eq (Cash.L.refute _ _ q163)
                      have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q118) rfl
                      have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q49) rfl
                      have q167 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q109) (@Eq.refl Bool true)
                      have q168 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) q112 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q54 q159 (Cash.Proof.node q54 q159) q166 q167 (@Cash.Proof.aj ℝ q4 q54 q159)
                      have q169 := @Cash.Proof.aj ℝ q4 q122 (Cash.Proof.node q54 q159)
                      have q170 := Cash.Proof.heqMul _ _ _ q164 (Cash.Proof.mulL _ _ _ _ _ _ q165 q168 q169)
                      let q172 := Cash.Proof.node q102 (Cash.Proof.node q52 q65)
                      have q173 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q47 (@Cash.L.linkGiven ℝ _ _ _ _ q102 (@Cash.Proof.invOther ℝ _ _ _ q37 _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 q5))
                        (@Cash.Proof.normAtom ℝ q4 (log b.b⁻¹))) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) q17 (@Cash.Proof.ajs ℝ q4 q52 q102) (@Cash.Proof.both ℝ _ q97 _ q102 q52 _ q11 q11 q100
                        (@Cash.Proof.left0 ℝ _ q121 q11 q52 _ q11 q126 (@Cash.Proof.azl ℝ _ q11)) (@Cash.Proof.azl ℝ _ q11))
                      have q174 := @Cash.L.weaken ℝ _ q9 1 3 rfl (Cash.L.refute _ _ q61)
                      have q175 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q176 := Cash.Proof.both _ _ _ _ _ _ _ q116 q175 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q177 := @Cash.Proof.both ℝ _ q102 (Cash.Proof.node q52 q65) q97 (Cash.Proof.node q121 q11) Cash.Proof.z Cash.Proof.z Cash.Proof.z q95 q176 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q179 := fun (q171 : Cash.L.D q172 3) => Cash.L.orClash _ _ _ _ q173 q174 (Cash.L.negD _ _ _ q177 q171)
                      have q180 := @Cash.L.unpackD ℝ q4 q172 Cash.Proof.Kind.eq (Cash.L.refute _ _ q179)
                      have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q94) rfl
                      have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q51) rfl
                      have q183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
                      have q184 := Cash.Proof.mulL _ _ _ _ _ _ q182 q183 (@Cash.Proof.aj ℝ q4 q121 q11)
                      have q185 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.node q121 q11)
                      have q186 := Cash.Proof.heqMul _ _ _ q180 (Cash.Proof.mulL _ _ _ _ _ _ q181 q184 q185)
                      let q187 := Cash.Proof.node q159 q11
                      have q188 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q159 q11) (@Cash.Proof.aj ℝ q4 q54 q187)
                      let q189 := Cash.Proof.node q122 q121
                      let q190 := Cash.Proof.node q54 q187
                      have q191 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q122 q121) q188 (@Cash.Proof.aj ℝ q4 q189 q190)
                      have q192 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.node q189 q190)
                      have q193 := Cash.Proof.hadd _ _ _ _ _ q170 q186 (Cash.Proof.right1 _ _ _ _ _ q191 q192)
                      have q194 := Cash.Proof.both _ _ _ _ _ _ _ q119 q116 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q195 := @Cash.Proof.right0 ℝ _ q159 q11 q112 Cash.Proof.z q11 q158 (@Cash.Proof.azl ℝ q4 q11)
                      let q196 := Cash.Proof.node q8 q54
                      have q197 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q8 q54) q195 (@Cash.Proof.aj ℝ q4 q196 q11)
                      let q198 := Cash.Proof.node q196 q11
                      have q199 := Cash.Proof.both _ _ _ _ _ _ _ q194 q197 (@Cash.Proof.azl ℝ q4 q198)
                      have q200 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q82 q97) q198
                      have q201 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q82 q97) q199 q200
                      have q203 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q12
                      have q204 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                      have q205 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q206 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) q102 q82 q97 Cash.Proof.z Cash.Proof.z Cash.Proof.z q205 q95 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q207 := @Cash.Proof.right1 ℝ _ q8 q54 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) Cash.Proof.z q8 q92 (@Cash.Proof.azr ℝ q4 q8)
                      have q208 := Cash.Proof.right0 _ _ _ _ _ q207 (@Cash.Proof.aj ℝ q4 q8 q11)
                      have q209 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q206 q204) q208 q203
                      have q212 := fun (q1 : ¬b.b / b.b - b.a / b.b ≤ q2) => have q115 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q108 q111 q114) (@Cash.Proof.negLE ℝ _ _ q2 q1) :);
                        have q130 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q115)) q129 (@Cash.Proof.left1 ℝ _ q82 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q82 _)) :);
                        have q202 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q130 q193 q201 :); have q210 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q104 q202 q209 :);
                        have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q70 q210 (@Cash.Proof.both ℝ _ _ _ _ q12 _ _ _ q13 (@Cash.Proof.both ℝ _ q9 q65 q8 q11 _ _ _ q106 q175 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q211 :)
                      exact Classical.byContradiction q212)
                   | (set_option backward.isDefEq.respectTransparency false in
                      let q2 := log (b.b / b.a)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q5 := Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps
                      let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                      have q7 := Cash.Proof.preL b.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                      have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                      have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q8
                      have q10 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.a) q9) (@Cash.Proof.normAtom ℝ q4 q2)
                      let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 q5)
                      let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b.b 1 Cash.Proof.eps)
                      let q15 := Cash.Proof.pre b.a 1 Cash.Proof.eps
                      have q16 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q17 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q4 q14)
                      have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q19 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                      have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q18 q19
                      have q21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Band.pos b)
                      have q22 := @Cash.Proof.cLeaf ℝ q4 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q23 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q25 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q26 := Cash.Proof.both _ _ _ _ _ _ _ q16 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ q4 b.b) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q22)
                        (@Cash.Proof.ajs ℝ _ q14 _)) (Band.lt b)
                      have q28 := Cash.L.negD _ _ 2 q24 (Cash.L.negD _ _ 1 q26 (Cash.L.packD _ _ q27))
                      have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (log b.a))
                      have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q31 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps))
                      have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q35 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log b.a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q14) 1 Cash.Proof.eps)))
                      have q37 := fun (q13 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q14) q29 q17 (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ 1 1 7 q13 (Cash.L.packD _ _ q21) q28
                        (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true)
                      have q39 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.a))
                      have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q22
                      have q46 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                      have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q45 q46
                      have q50 := fun (q44 : b.a ≤ 0) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q44 :); have q49 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q48) (Cash.L.negD _ _ 1 q22 (Cash.L.packD _ _ q21)) :);
                        (Cash.L.botD _ q49 :)
                      have q51 := fun (q38 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) 6) => have q43 := (fun (q40 : 0 < b.a⁻¹) => have q41 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                        (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q40 :); have q42 := (Cash.L.intersect _ 1 _
                        (Cash.L.packD _ _ q41) q38 :); (Cash.L.botD _ q42 :) :); (Or.elim (And.left q39) q43 q50 :)
                      have q53 := fun (q11 : Cash.L.D q12 6) => Cash.L.Product.conflict _ _ _ q8 _ _ _ (Cash.L.refute _ _ q37) (Cash.L.refute _ _ q51) q11 rfl
                      have q54 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q55 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 q5) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q56 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q58 := Cash.Proof.both _ _ _ _ _ _ _ q54 q57 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q60 := fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.b 1 q5)) q6)) 1) => Cash.L.tangentWeak _ _ _ _ q10
                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ q6 _ _ (@Cash.Proof.left1 ℝ _ _ _ q6 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) (Cash.L.refute _ _ q53) (Cash.L.negD _ _ _ q58 q3)
                      have q61 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)))) Cash.Proof.Kind.ge
                        (Cash.L.negD _ _ _ q58 (Cash.L.refute _ _ q60))
                      have q62 := Cash.Proof.preL b.a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
                      have q64 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q63
                      have q65 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.a 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q66 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b.a b.a) q64) q65
                      have q67 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 b.b b.a) q9) q66 (@Cash.Proof.ajs ℝ _ q12 _)
                      have q68 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.a 1 q5) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre b.b 1 q5) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q70 := Cash.Proof.both _ _ _ _ _ _ _ q68 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (Cash.Proof.normNeg _ _ _ q67 q70) (@Cash.Proof.right1 ℝ _ _ _ q6 _ _ (@Cash.Proof.ajs ℝ _ q6 _) (@Cash.Proof.aj ℝ _ _ _))
                      let q74 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b.a 1 q5))
                      have q77 := Cash.L.negD _ _ _ q22 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q21))
                      have q79 := fun (q75 : b.a = 0) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q75 :); have q78 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q76) q77 :); (Cash.L.botD _ q78 :)
                      have q84 := fun (q73 : Cash.L.D q74 3) => have q83 := (fun (q80 : b.a * b.a⁻¹ = 1) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ q74 (@Cash.Proof.normOne ℝ _)
                        (@Cash.Proof.normNeg ℝ _ _ _ _ q64 q65) (@Cash.Proof.aj ℝ _ _ _)) q80 :); have q82 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q81) q73 :); (Cash.L.botD _ q82 :) :); (Or.elim (And.right (And.right q39)) q79 q83 :)
                      have q85 := @Cash.L.unpackD ℝ q4 q74 Cash.Proof.Kind.eq (Cash.L.refute _ _ q84)
                      have q88 := fun (q1 : ¬q2 ≤ b.b / b.a - b.a / b.a) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q71 (@Cash.Proof.negLE ℝ _ q2 _ q1) :); have q86 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _
                        (Cash.L.packD _ _ q72)) q85 (@Cash.Proof.left0 ℝ _ _ _ q74 _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q65 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                        have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q61 q86 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q12 _ _ q6 _ _ _ q69
                        (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q87 :)
                      exact Classical.byContradiction q88))

set_option maxHeartbeats 4000000 in
private theorem length (b c : Band)
    (endpt : c.b ≤ 2*b.a) (span : (b.b-b.a)/2 ≤ c.b-c.a) :
    b.ell ≤ 16*c.ell := by
  apply (tangent b).2.trans
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre (log c.b) 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q7 := Cash.Proof.pre b.a 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q11 := Cash.Proof.node q6 q10
   have q12 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 c.b) (@Cash.Proof.normAtom ℝ q4 (log c.b))
   let q13 := Cash.Proof.pre c.b 1 Cash.Proof.eps
   have q14 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q15 := Cash.Proof.left1 _ _ _ _ _ q14 (@Cash.Proof.azr ℝ q4 q8)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q18 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q16 (@Cash.L.topD ℝ q4 q17)
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   let q21 := Cash.Proof.pre c.a 1 Cash.Proof.eps
   let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
   have q23 := Cash.Proof.left1 _ _ _ _ _ q14 (@Cash.Proof.azr ℝ q4 q22)
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c.a) q24 (@Cash.Proof.azr ℝ q4 q22)
   have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Band.pos c)
   have q27 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q28 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.both _ _ _ _ _ _ _ q27 q28 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q30 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c.a) q30
   let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c.b) q31 (@Cash.Proof.ajs ℝ q4 q20 q32)
   have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Band.lt c)
   have q35 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q22) 1 Cash.Proof.eps)
   have q37 := Cash.Proof.left1 _ _ _ _ _ q35 (@Cash.Proof.azr ℝ q4 q36)
   let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
   have q40 := fun (q19 : Cash.L.D q20 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q22) q12 q23 q37 1 _ 2 _ (Cash.L.packD _ _ q26) q19 (Cash.L.negD _ _ 1 q29 (Cash.L.packD _ _ q34))
     (@Cash.L.topD ℝ q4 (Cash.Proof.node q36 q38)) (@Eq.refl Bool true)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q7) rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 b.a) q41
   have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 c.b) q28
   have q44 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q43 q44) endpt
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q48 := @Cash.Proof.aj ℝ q4 q17 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)
   have q49 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q46 q47 q48) (Cash.L.packD _ _ q45)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q51 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q50 q44) q49
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   have q53 := Cash.Proof.left0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q4 q52)
   have q54 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q54 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q59 := fun (q3 : Cash.L.D q11 1) => have q57 := (@Cash.L.negD ℝ _ q11 (Cash.Proof.node q38 q52) 1 q56 q3 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q12 q15 q53 _ _ _ 2 q18 (Cash.L.refute _ _ q40) q51 q57 (@Eq.refl Bool true) :)
   have q60 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q38 q52) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q56 (Cash.L.refute _ _ q59))
   have q61 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
   have q62 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q63 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q65 := Cash.L.log2Upper _ _ q62 (Cash.Proof.left1 _ _ _ _ _ q63 q64)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q67 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q67 rfl
   have q69 := Cash.Proof.mulL _ _ _ _ _ _ q66 q68 (@Cash.Proof.aj ℝ _ _ _)
   have q70 := Cash.L.posScaleD _ _ _ 1 q61 q69 (Cash.L.packD _ _ q65)
   have q71 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q70
   have q72 := @Cash.Proof.hpos ℝ q4 (⟨2402265100367121, 0, 24999999⟩) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨2402265100367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 138629436, 0⟩) q67 rfl
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj ℝ _ _ _)
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log c.b)) q54
   let q77 := Cash.Proof.pre (log c.b⁻¹) 1 Cash.Proof.eps
   have q78 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log c.b⁻¹)) q78
   let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
   have q81 := Cash.Proof.normSub _ _ _ _ _ q76 q79 (@Cash.Proof.ajs ℝ q4 q38 q80)
   have q82 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q81 (And.right (And.right (Cash.L.Rules.inv c.b)))
   have q83 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q84 := Cash.Proof.both _ _ _ _ _ _ _ q83 q35 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
   have q86 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q85 q6) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q84 (Cash.L.packD _ _ q82))
   have q87 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q71 q72 q75) q86 (@Cash.Proof.right0 ℝ _ q85 q6 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q85 _ _ (@Cash.Proof.ajs ℝ _ _ q85) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ q6))
   let q89 := Cash.Proof.pre c.b⁻¹ 1 Cash.Proof.eps
   let q90 := Cash.Proof.pre c.b 1 q89
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   let q92 := Cash.Proof.pre c.a 1 q89
   let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q92
   let q94 := Cash.Proof.node q91 q93
   let q95 := Cash.Proof.pre (Cash.L.Lg q94) 1 Cash.Proof.eps
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ q95
   let q97 := Cash.Proof.node q32 q20
   let q98 := Cash.Proof.pre (Cash.L.Lg q97) 1 Cash.Proof.eps
   let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
   let q100 := Cash.Proof.node q96 q99
   let q101 := Cash.Proof.node q100 q80
   have q102 := Cash.Proof.preL c.a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q89)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q102 rfl
   have q104 := Cash.Proof.preL c.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q89)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q104 rfl
   have q106 := @Cash.Proof.mulL ℝ _ q32 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) q93 q91 q94 q103 q105 (@Cash.Proof.ajs ℝ q4 q93 q91)
   have q107 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ q20 _ (@Cash.Proof.normAtom ℝ q4 c.b) (@Cash.Proof.normAtom ℝ q4 c.b) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q4 (log c.b⁻¹))
   let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q98
   have q109 := @Cash.Proof.cLeaf ℝ q4 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q110 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.azr ℝ q4 q96)
   have q111 := @Cash.Proof.both ℝ _ q100 q80 q108 q85 q96 Cash.Proof.z q96 q110 q83 (@Cash.Proof.azr ℝ q4 q96)
   have q112 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q97) q107 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) q106 (@Cash.Proof.aj ℝ q4 q108 q85) q111
   have q115 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 c.b))
   have q121 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
   have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q43 q121
   have q125 := fun (q120 : c.b ≤ 0) => have q123 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 q120 :); have q124 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q123) (Cash.L.negD _ _ _ q28 (Cash.L.refute _ _ q40)) :);
     (Cash.L.botD _ q124 :)
   have q126 := fun (q114 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q89) 6) => have q119 := (fun (q116 : 0 < c.b⁻¹) => have q117 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q116 :); have q118 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q117) q114 :); (Cash.L.botD _ q118 :) :);
     (Or.elim (And.left q115) q119 q125 :)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q104 rfl
   have q129 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) (Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
   have q130 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q131 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q132 := @Cash.Proof.both ℝ _ q91 q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) Cash.Proof.z Cash.Proof.z Cash.Proof.z q130 q131 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q134 := fun (q113 : Cash.L.D q94 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q129) 2 _ 5 (Cash.L.negD _ _ 1 q29 (Cash.L.packD _ _ q34)) (Cash.L.refute _ _ q126) (Cash.L.negD _ _ _ q132 q113)
     (@Eq.refl Bool true)
   have q135 := @Cash.L.weaken ℝ _ q94 1 3 rfl (Cash.L.refute _ _ q134)
   have q136 := fun (q88 : Cash.L.D q101 3) => Cash.L.orClash _ _ _ _ q112 q135 q88
   have q137 := @Cash.L.unpackD ℝ q4 q101 Cash.Proof.Kind.eq (Cash.L.refute _ _ q136)
   let q139 := Cash.Proof.pre b.b 1 Cash.Proof.eps
   let q140 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   let q141 := Cash.Proof.pre (Cash.L.Lg q140) 1 Cash.Proof.eps
   let q142 := Cash.Proof.leaf ⟨1, 0, 0⟩ q141
   let q143 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q7) (Cash.Proof.leaf ⟨1, 0, 1⟩ q139)
   let q144 := Cash.Proof.pre (Cash.L.Lg q143) 1 Cash.Proof.eps
   let q145 := Cash.Proof.leaf ⟨0, 1, 0⟩ q144
   let q146 := Cash.Proof.node (Cash.Proof.node q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q145
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 1⟩ q7) (Cash.Proof.leaf ⟨1, 0, 1⟩ q139)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q151 := Cash.L.ratio _ _ _ _ _ _ (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q62 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q150 q63
   have q152 := @Cash.Proof.aj ℝ q4 q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q153 := @Cash.Proof.cLeaf ℝ q4 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q156 := @Cash.Proof.both ℝ _ q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q154 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q157 := Cash.Proof.leaf ⟨1, 0, 0⟩ q144
   have q158 := Cash.Proof.left0 _ _ _ _ _ q156 (@Cash.Proof.azl ℝ q4 q157)
   have q159 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q140) q151 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q143) (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149) q152 q158
   have q160 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := Cash.Proof.both _ _ _ _ _ _ _ q160 q161 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q163 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q165 := Cash.Proof.both _ _ _ _ _ _ _ q163 q164 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q166 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q160
   have q167 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q168 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.b) q166 q167
   have q169 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q168 (Band.lt b)
   have q170 := Cash.L.negD _ _ 1 q165 (@Cash.L.packD ℝ _ q140 Cash.Proof.Kind.gt q169)
   have q171 := Cash.L.negD _ _ _ q162 (Cash.L.weaken _ 2 3 rfl q170)
   have q172 := Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149) q171
   have q173 := @Cash.Proof.cLeaf ℝ q4 q144 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q174 := @Cash.Proof.cLeaf ℝ q4 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q175 := @Cash.Proof.both ℝ _ q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q174 q63 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q175 q173 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q178 := fun (q138 : Cash.L.D q146 3) => Cash.L.orClash _ _ _ _ q159 q172 (Cash.L.negD _ _ _ q176 q138)
   have q179 := @Cash.L.unpackD ℝ q4 q146 Cash.Proof.Kind.eq (Cash.L.refute _ _ q178)
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q144) (@Eq.refl Bool true)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q141) (@Eq.refl Bool true)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   have q183 := @Cash.Proof.aj ℝ q4 q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q184 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q155 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q157
   have q185 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183) q180 q184
   let q186 := Cash.Proof.node q80 q155
   have q187 := @Cash.Proof.aj ℝ q4 q186 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q188 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q80 q155) q187
   let q189 := Cash.Proof.node q186 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q190 := Cash.Proof.left1 _ _ _ _ _ q188 (@Cash.Proof.aj ℝ q4 q100 q189)
   have q191 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q100 q189) q157
   have q192 := Cash.Proof.hadd _ _ _ _ _ q137 (Cash.Proof.heqMul _ _ _ q179 q185) (Cash.Proof.right0 _ _ _ _ _ q190 q191)
   let q193 := Cash.Proof.pre (log b.a) 1 Cash.Proof.eps
   have q194 := @Cash.Proof.cLeaf ℝ q4 q193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q195 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a)) q194
   let q196 := Cash.Proof.pre (log b.a⁻¹) 1 Cash.Proof.eps
   have q197 := @Cash.Proof.cLeaf ℝ q4 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q198 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹)) q197
   let q199 := Cash.Proof.leaf ⟨0, 1, 0⟩ q196
   have q200 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q193) q199
   have q201 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q195 q198 q200) (And.right (And.right (Cash.L.Rules.inv b.a)))
   have q202 := @Cash.Proof.cLeaf ℝ q4 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q203 := @Cash.Proof.cLeaf ℝ q4 q193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q204 := Cash.Proof.both _ _ _ _ _ _ _ q202 q203 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q205 := Cash.Proof.leaf ⟨1, 0, 0⟩ q196
   let q206 := Cash.Proof.leaf ⟨1, 0, 0⟩ q193
   let q207 := Cash.Proof.node q205 q206
   have q208 := @Cash.L.unpackD ℝ q4 q207 Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q204 (Cash.L.packD _ _ q201))
   have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q196) rfl
   have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q193) rfl
   have q211 := Cash.Proof.mulL _ _ _ _ _ _ q209 q210 (@Cash.Proof.aj ℝ _ q199 _)
   let q213 := Cash.Proof.pre (Band.ell c) 1 Cash.Proof.eps
   let q214 := Cash.Proof.leaf ⟨1, 0, 0⟩ q213
   let q215 := Cash.Proof.pre (Cash.L.Lg q214) 1 Cash.Proof.eps
   let q216 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   have q217 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (c.b - c.a) c.b) (@Cash.Proof.normMul ℝ _ _ _ q97 _ q94 q33 (@Cash.Proof.normAtom ℝ _ _) q106)
   have q218 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell c)) (Cash.Proof.normNeg _ _ _ q217 q132) (@Cash.Proof.right1 ℝ _ _ _ q214 _ _ (@Cash.Proof.ajs ℝ _ q214 _) (@Cash.Proof.aj ℝ _ _ _))
   have q219 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q218 (@And.left _ _ (@tangent c))
   have q220 := @Cash.Proof.cLeaf ℝ q4 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q221 := @Cash.Proof.cLeaf ℝ q4 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.cLeaf ℝ q4 q213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q223 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q92) q214 q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ q213) Cash.Proof.z Cash.Proof.z Cash.Proof.z q221 q222 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q224 := Cash.Proof.both _ _ _ _ _ _ _ q220 q223 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q225 := @Cash.Proof.cLeaf ℝ q4 q213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q226 := @Cash.Proof.left1 ℝ _ q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ q213) q214 Cash.Proof.z q93 q225 (@Cash.Proof.azr ℝ q4 q93)
   have q227 := @Cash.Proof.left1 ℝ _ q91 (Cash.Proof.node q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ q213)) q214 q93 q94 q226 (@Cash.Proof.aj ℝ q4 q91 q93)
   have q228 := @Cash.Proof.cLeaf ℝ q4 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q229 := Cash.Proof.left1 _ _ _ _ _ q228 (@Cash.Proof.azr ℝ q4 q96)
   have q231 := fun (q212 : Cash.L.D (Cash.Proof.node q96 q216) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q94) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q214) q227 q229 _ _ 6 _
     (Cash.L.refute _ _ q134) (@Cash.L.topD ℝ q4 q214) (Cash.L.negD _ _ 5 q224 (Cash.L.packD _ _ q219)) q212 (@Eq.refl Bool true)
   have q232 := @Cash.Proof.cLeaf ℝ q4 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q233 := Cash.Proof.both _ _ _ _ _ _ _ q232 q228 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q234 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   have q235 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) q234) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q233 (Cash.L.refute _ _ q231))
   have q236 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
   have q237 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q238 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q239 := Cash.L.log2Lower _ _ q62 (Cash.Proof.left0 _ _ _ _ _ q237 q238)
   have q240 := Cash.Proof.both _ _ _ _ _ _ _ q237 q154 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q67 rfl
   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q241 q242 (@Cash.Proof.aj ℝ _ _ _)
   have q244 := Cash.L.posScaleD _ _ _ 2 q236 q243 (Cash.L.negD _ _ 1 q240 (Cash.L.packD _ _ q239))
   have q245 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q246 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q247 := Cash.Proof.both _ _ _ _ _ _ _ q245 q246 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q248 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q247 q244)
   have q249 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨138629438, 0, 0⟩) q67 rfl
   have q251 := Cash.Proof.mulL _ _ _ _ _ _ q249 q250 (@Cash.Proof.aj ℝ _ _ _)
   have q252 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q235 (Cash.Proof.hmul _ _ _ _ _ q248 q72 q251) (@Cash.Proof.left0 ℝ _ _ q234 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ q234))
   have q253 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q208 q211) q252 (@Cash.Proof.right1 ℝ _ _ q234 _ _ _ (@Cash.Proof.aj ℝ _ _ q234) (@Cash.Proof.aj ℝ _ _ _))
   have q254 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2402265100367121, 24999999⟩ Cash.Proof.eps) q99
   have q255 := @Cash.Proof.left0 ℝ _ q96 q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ q95) Cash.Proof.z q99 q232 (@Cash.Proof.azl ℝ q4 q99)
   have q256 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨138629438, 0, 0⟩) (⟨138629439, 0, 0⟩) rfl
   have q257 := @Cash.Proof.aj ℝ q4 q186 (Cash.Proof.leaf ⟨138629439, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q258 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2402265100367121, 24999999⟩ Cash.Proof.eps) q99
   let q259 := Cash.Proof.node q186 (Cash.Proof.leaf ⟨138629439, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q255 q254) (Cash.Proof.left1 _ _ _ _ _ q256 q257) (@Cash.Proof.aj ℝ q4 q258 q259)
   let q261 := Cash.Proof.node q199 (Cash.Proof.leaf ⟨0, 1, 0⟩ q193)
   let q262 := Cash.Proof.node q157 q234
   have q263 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q157 q234) (@Cash.Proof.aj ℝ q4 q261 q262)
   have q264 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q258 q259) (Cash.Proof.node q261 q262)
   have q265 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q192 q253 (Cash.Proof.both _ _ _ _ _ _ _ q260 q263 q264)
   have q266 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) rfl
   have q267 := Cash.Proof.right0 _ _ _ _ _ q266 (@Cash.Proof.azl ℝ q4 q99)
   have q268 := @Cash.Proof.right0 ℝ _ q80 q155 q85 Cash.Proof.z q155 q78 (@Cash.Proof.azl ℝ q4 q155)
   have q269 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 138629436, 0⟩) (⟨138629439, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q270 := @Cash.Proof.aj ℝ q4 q155 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q271 := Cash.Proof.node q155 (Cash.Proof.leaf ⟨3, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q272 := Cash.Proof.both _ _ _ _ _ _ _ q267 (Cash.Proof.both _ _ _ _ _ _ _ q268 q269 q270) (@Cash.Proof.aj ℝ q4 q99 q271)
   let q273 := Cash.Proof.node q6 q261
   have q274 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q6 q261) (@Cash.Proof.aj ℝ q4 q273 q262)
   have q275 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q99 q271) (Cash.Proof.node q273 q262)
   have q276 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q87 q265 (Cash.Proof.both _ _ _ _ _ _ _ q272 q274 q275)
   let q278 := Cash.Proof.pre b.a⁻¹ 1 Cash.Proof.eps
   let q279 := Cash.Proof.pre b.b 1 q278
   let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   let q281 := Cash.Proof.pre b.a 1 q278
   let q282 := Cash.Proof.leaf ⟨0, 1, 0⟩ q281
   let q283 := Cash.Proof.node q280 q282
   let q284 := Cash.Proof.pre (Cash.L.Lg q283) 1 Cash.Proof.eps
   let q285 := Cash.Proof.leaf ⟨1, 0, 0⟩ q284
   let q286 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨16, 0, 0⟩ q213)) 1 Cash.Proof.eps
   let q287 := Cash.Proof.leaf ⟨0, 1, 0⟩ q286
   let q288 := Cash.Proof.node q285 q287
   have q289 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨16, 0, 0⟩ q213)
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q213) rfl
   have q291 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Band.ell c)) q24 (@Cash.Proof.azr ℝ q4 q214)
   have q292 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q291 (Band.ell_pos c)
   have q293 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) q290 (Cash.L.packD _ _ q292)
   have q294 := Cash.Proof.preL b.a _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q278)
   have q295 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q294 rfl
   have q296 := Cash.Proof.preL b.b _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q278)
   have q297 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q296 rfl
   have q298 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) (Cash.Proof.leaf ⟨1, 0, 0⟩ q278) q282 q280 q283 q295 q297 (@Cash.Proof.ajs ℝ q4 q282 q280)
   have q299 := Cash.Proof.normMul _ _ _ _ _ q168 (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹)) q298
   have q300 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (b.b - b.a) b.a) q299
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q213) rfl
   have q302 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 16) (@Cash.Proof.normAtom ℝ q4 (Band.ell c)) q301
   have q303 := @Cash.Proof.cLeaf ℝ q4 q213 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q304 := Cash.Proof.normSub _ _ _ _ _ q300 (Cash.Proof.normNeg _ _ _ q302 q303) (@Cash.Proof.left1 ℝ _ q280 q282 _ _ _ (@Cash.Proof.aj ℝ _ q282 _) (@Cash.Proof.aj ℝ _ q280 _))
   have q306 := @Cash.Proof.cLeaf ℝ q4 q213 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have q307 := @Cash.Proof.left1 ℝ _ q282 (Cash.Proof.leaf ⟨0, 16, 0⟩ q213) (Cash.Proof.leaf ⟨16, 0, 0⟩ q213) Cash.Proof.z q282 q306 (@Cash.Proof.azr ℝ q4 q282)
   have q308 := @Cash.Proof.left1 ℝ _ q280 (Cash.Proof.node q282 (Cash.Proof.leaf ⟨0, 16, 0⟩ q213)) (Cash.Proof.leaf ⟨16, 0, 0⟩ q213) q282 q283 q307 (@Cash.Proof.aj ℝ q4 q280 q282)
   have q309 := @Cash.Proof.cLeaf ℝ q4 q286 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q310 := Cash.Proof.leaf ⟨1, 0, 0⟩ q286
   have q311 := @Cash.Proof.left1 ℝ _ q285 q287 q310 Cash.Proof.z q285 q309 (@Cash.Proof.azr ℝ q4 q285)
   let q316 := Cash.Proof.node (Cash.Proof.node q142 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284)) q205
   have q317 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q140) (@Cash.L.linkGiven ℝ _ _ _ _ q205 (@Cash.Proof.invOther ℝ _ _ _ q17 _ (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 b.a)
     (@Cash.Proof.normAtom ℝ q4 (b.a⁻¹))) (@Cash.Proof.normAtom ℝ q4 (log b.a⁻¹))) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q283) q298 (@Cash.Proof.aj ℝ q4 q142 q205) (@Cash.Proof.both ℝ _ _ q199 q142 q205 q285 _ q285
     (@Cash.Proof.left0 ℝ _ q155 q285 q142 _ q285 q153 (@Cash.Proof.azl ℝ _ q285)) q202 (@Cash.Proof.azr ℝ q4 q285))
   have q320 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 b.a))
   have q326 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
   have q327 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q166 q326
   have q329 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b.a) q24 (@Cash.Proof.azr ℝ q4 q17)
   have q330 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q329 (Band.pos b)
   have q332 := fun (q325 : b.a ≤ 0) => have q328 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q327 q325 :); have q331 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q328) (Cash.L.negD _ _ 1 q160 (Cash.L.packD _ _ q330)) :);
     (Cash.L.botD _ q331 :)
   have q333 := fun (q319 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q278) 6) => have q324 := (fun (q321 : 0 < b.a⁻¹) => have q322 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4
     (b.a⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q321 :); have q323 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q322) q319 :); (Cash.L.botD _ q323 :) :);
     (Or.elim (And.left q320) q324 q332 :)
   have q334 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q294 rfl
   have q335 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q296 rfl
   have q336 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q281) (Cash.Proof.leaf ⟨0, 1, 0⟩ q279)
   have q337 := @Cash.Proof.cLeaf ℝ q4 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q338 := @Cash.Proof.cLeaf ℝ q4 q281 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q339 := @Cash.Proof.both ℝ _ q280 q282 (Cash.Proof.leaf ⟨0, 1, 0⟩ q279) (Cash.Proof.leaf ⟨1, 0, 0⟩ q281) Cash.Proof.z Cash.Proof.z Cash.Proof.z q337 q338 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q341 := fun (q318 : Cash.L.D q283 6) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q334 q335 q336) 2 _ 5 q170 (Cash.L.refute _ _ q333) (Cash.L.negD _ _ _ q339 q318) (@Eq.refl Bool true)
   have q342 := @Cash.L.weaken ℝ _ q283 1 3 rfl (Cash.L.refute _ _ q341)
   have q343 := @Cash.Proof.cLeaf ℝ q4 q284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q344 := Cash.Proof.both _ _ _ _ _ _ _ q174 q343 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q345 := Cash.Proof.both _ _ _ _ _ _ _ q344 q197 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q347 := fun (q315 : Cash.L.D q316 3) => Cash.L.orClash _ _ _ _ q317 q342 (Cash.L.negD _ _ _ q345 q315)
   have q348 := @Cash.L.unpackD ℝ q4 q316 Cash.Proof.Kind.eq (Cash.L.refute _ _ q347)
   have q349 := @Cash.Proof.cLeaf ℝ q4 q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q350 := @Cash.Proof.left0 ℝ _ q285 q287 (Cash.Proof.leaf ⟨0, 1, 0⟩ q284) Cash.Proof.z q287 q349 (@Cash.Proof.azl ℝ q4 q287)
   have q351 := Cash.Proof.right1 _ _ _ _ _ q350 (@Cash.Proof.aj ℝ q4 q142 q287)
   have q352 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q142 q287) q205
   let q355 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q206 q10)
   have q356 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q16 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q330))
   have q358 := fun (q354 : Cash.L.D q355 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ _ q17 q8 _ q206 q52 _ _ q62 (@Cash.L.linkGiven ℝ _ _ _ q17 q206 (@Cash.Proof.normAtom ℝ q4 b.a) (@Cash.Proof.normAtom ℝ q4 (log b.a)))
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q41 (@Cash.Proof.aj ℝ _ _ q206) (@Cash.Proof.both ℝ _ _ _ _ q206 _ q52 q52 q63 (@Cash.Proof.left0 ℝ _ _ q52 q206 _ q52 q203 (@Cash.Proof.azl ℝ q4 q52)) (@Cash.Proof.azl ℝ q4 q52))) q356
     (@Cash.L.negD ℝ _ q355 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q154 (@Cash.Proof.both ℝ _ q206 q10 _ q52 _ _ _ q194 q55 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q354)
   have q359 := @Cash.L.unpackD ℝ q4 q355 Cash.Proof.Kind.eq (Cash.L.refute _ _ q358)
   let q361 := Cash.Proof.node q108 q145
   have q362 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q363 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q364 := Cash.Proof.left1 _ _ _ _ _ q363 (@Cash.Proof.azr ℝ q4 q32)
   have q365 := Cash.Proof.both _ _ _ _ _ _ _ q362 q364 (@Cash.Proof.azl ℝ q4 q32)
   have q366 := Cash.Proof.left0 _ _ _ _ _ q365 (@Cash.Proof.aj ℝ q4 q32 q20)
   have q367 := Cash.Proof.left1 _ _ _ _ _ q173 (@Cash.Proof.azr ℝ q4 q108)
   have q368 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149) (@Cash.L.negD ℝ _ _ q140 2 q162 q170)
   have q369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q371 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q372 := @Cash.Proof.aj ℝ q4 q32 (Cash.Proof.leaf ⟨0, 1, 1⟩ q139)
   have q373 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q7) (Cash.Proof.node q32 (Cash.Proof.leaf ⟨0, 1, 1⟩ q139))
   have q374 := Cash.Proof.mulL _ _ _ _ _ _ q369 (Cash.Proof.mulL _ _ _ _ _ _ q370 q371 q372) q373
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q376 := Cash.Proof.mulL _ _ _ _ _ _ q374 q375 (@Cash.Proof.aj ℝ _ _ q20)
   have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) rfl
   have q378 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q379 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
   have q380 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q139) rfl
   have q381 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ q139)
   let q382 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q21) (Cash.Proof.leaf ⟨0, 1, 0⟩ q139)
   have q383 := Cash.Proof.mulL _ _ _ _ _ _ q378 (Cash.Proof.mulL _ _ _ _ _ _ q379 q380 q381) (@Cash.Proof.aj ℝ q4 q17 q382)
   have q384 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q17 q382) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
   have q385 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q387 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q386
   have q388 := Cash.Proof.normMul _ _ _ _ _ q168 q387 (Cash.Proof.mulL _ _ _ _ _ _ q147 q148 q149)
   have q389 := @Eq.trans ℝ ((b.b - b.a) / 2) ((b.b - b.a) * 2⁻¹) q143 (@Cash.Rules.div_rule ℝ q4 (b.b - b.a) 2) q388
   have q390 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q391 := @Cash.Proof.cLeaf ℝ q4 q139 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q392 := Cash.Proof.both _ _ _ _ _ _ _ q390 q391 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q393 := Cash.Proof.normSub _ _ _ _ _ q33 (Cash.Proof.normNeg _ _ _ q389 q392) (@Cash.Proof.left0 ℝ _ q32 q20 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q32 _ _ q372 q373) (@Cash.Proof.aj ℝ _ _ q20))
   have q394 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q393 span
   have q395 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q383 q377 q384) (Cash.L.packD _ _ q394)
   have q396 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q376 q395
   have q398 := fun (q360 : Cash.L.D q361 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q97) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q143) q366 q367 7 _ _ _ (@Cash.L.negD ℝ _ _ q97 7
     (@Cash.Proof.both ℝ _ q22 _ q32 q20 _ _ _ q30 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.L.topD ℝ _ _)) q368 q396 q360 rfl
   have q399 := @Cash.L.unpackD ℝ q4 q361 Cash.Proof.Kind.ge (Cash.L.refute _ _ q398)
   have q400 := Cash.Proof.hadd _ _ _ _ _ q359 q399 (@Cash.Proof.both ℝ _ _ _ q108 q145 _ _ _ (@Cash.Proof.ajs ℝ _ _ q108) (@Cash.Proof.left1 ℝ _ q206 q10 q145 _ _ (@Cash.Proof.aj ℝ _ q10 q145) (@Cash.Proof.aj ℝ _ q206 _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q402 := Cash.Proof.node (Cash.Proof.node q310 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q216
   have q403 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q404 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   have q405 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q406 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q407 := Cash.L.assemble _ _ _ _ _ _ q62 q62 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q405 q406
   have q408 := Cash.L.assemble _ _ _ _ _ _ q407 q407 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q403 q404
   have q409 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q234
   have q410 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q411 := @Cash.Proof.left1 ℝ _ q310 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q310 q410 (@Cash.Proof.azr ℝ q4 q310)
   have q412 := Cash.Proof.both _ _ _ _ _ _ _ q411 q228 (@Cash.Proof.azr ℝ q4 q310)
   have q413 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q408 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q214) q289 q301 q409 q412
   have q414 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨16, 0, 0⟩) rfl) q290 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q292))
   have q415 := fun (q401 : Cash.L.D q402 3) => Cash.L.orClash _ _ _ _ q413 q414 q401
   have q416 := @Cash.L.unpackD ℝ q4 q402 Cash.Proof.Kind.eq (Cash.L.refute _ _ q415)
   have q417 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
   have q418 := @Cash.Proof.aj ℝ q4 q310 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q419 := Cash.Proof.node q310 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q420 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q417 q418) (@Cash.Proof.aj ℝ q4 q108 q419)
   let q421 := Cash.Proof.node q10 q145
   let q422 := Cash.Proof.node q421 q216
   have q423 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q421 q216) (@Cash.Proof.aj ℝ q4 q206 q422)
   have q424 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q108 q419) (Cash.Proof.node q206 q422)
   have q425 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q400 q416 (Cash.Proof.both _ _ _ _ _ _ _ q420 q423 q424)
   have q426 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q427 := @Cash.Proof.aj ℝ q4 q142 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q428 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q309 q426) q427
   let q429 := Cash.Proof.node q142 (Cash.Proof.leaf ⟨0, 3, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q430 := Cash.Proof.right1 _ _ _ _ _ q428 (@Cash.Proof.aj ℝ q4 q108 q429)
   have q431 := @Cash.Proof.right0 ℝ _ q206 q422 q205 q207 (Cash.Proof.node q207 q422) (@Cash.Proof.aj ℝ q4 q205 q206) (@Cash.Proof.aj ℝ q4 q207 q422)
   have q432 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q108 q429) (Cash.Proof.node q207 q422)
   have q434 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q435 := Cash.Proof.both _ _ _ _ _ _ _ q153 q434 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q436 := Cash.Proof.both _ _ _ _ _ _ _ q109 q435 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q437 := @Cash.Proof.left1 ℝ _ q6 q261 q207 Cash.Proof.z q6 q204 (@Cash.Proof.azr ℝ q4 q6)
   have q438 := @Cash.Proof.cLeaf ℝ q4 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q439 := @Cash.Proof.right1 ℝ _ q10 q145 q157 Cash.Proof.z q10 q438 (@Cash.Proof.azr ℝ q4 q10)
   have q440 := @Cash.Proof.cLeaf ℝ q4 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q441 := @Cash.Proof.both ℝ _ q157 q234 q421 q216 q10 Cash.Proof.z q10 q439 q440 (@Cash.Proof.azr ℝ q4 q10)
   have q442 := @Cash.Proof.both ℝ _ q273 q262 q207 q422 q6 q10 q11 q437 q441 (@Cash.Proof.aj ℝ q4 q6 q10)
   have q443 := @Cash.Proof.both ℝ _ (Cash.Proof.node q99 q271) (Cash.Proof.node q273 q262) (Cash.Proof.node q108 q429) (Cash.Proof.node q207 q422) Cash.Proof.z q11 q11 q436 q442 (@Cash.Proof.azl ℝ q4 q11)
   have q445 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q446 := Cash.Proof.both _ _ _ _ _ _ _ q35 q445 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q448 := fun (q1 : ¬(b.b - b.a) / b.a ≤ 16 * Band.ell c) => have q305 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q304 (Cash.Proof.negLE _ _ _ q1) :); have q313 := (fun (q277 : Cash.L.D q288 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q283) q289 q308 q311 _ _ 1 _ (@Cash.L.topD ℝ q4 q283) q293 (Cash.L.packD _ _ q305) q277 (@Eq.refl Bool true) :);
     have q314 := (@Cash.L.unpackD ℝ q4 q288 Cash.Proof.Kind.gt (Cash.L.refute _ _ q313) :); have q353 := (Cash.Proof.hadd _ _ _ _ _ q314 q348 (Cash.Proof.right0 _ _ _ _ _ q351 q352) :);
     have q433 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q353 q425 (Cash.Proof.both _ _ _ _ _ _ _ q430 q431 q432) :); have q444 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q276 q433 q443 :);
     have q447 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q60 q444 q446 :); (Cash.Proof.hfalse q447 :)
   exact Classical.byContradiction q448)

open Filter Topology

theorem split_band (b : Band) (ratio : b.b ≤ 2*b.a)
    {ε : ℝ} (p : 0 < ε) (x : ℝ) :
    ∃ l r, HalfBand b l ∧ HalfBand b r ∧ Overlap b l r ∧
      l.ell + r.ell ≤ b.ell + ε ∧ (l.mu+r.mu)*x ≤ b.mu*(x+1) := by
  let l : Band := ⟨b.a,(b.a+b.b)/2,b.pos,by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q6 := fun (q1 : ¬b.a < (b.a + b.b) / 2) => have q3 : (((b.a + b.b) / 2) : ℝ) ≤ b.a := ((not_lt.mp q1) :); have q4 : (b.a : ℝ) < b.b := ((Band.lt b) :);
                                               (lt_irrefl _ (by linear_combination q3 + (1 / 2) * q4 : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q6)⟩
  have mid : l.b = (b.a+b.b)/2 := rfl
  have m : (2/3)*b.b < l.b := by (set_option backward.isDefEq.respectTransparency false in
                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                  have q4 := Band.pos b
                                  have q9 := fun (q5 : ¬b.a < (b.a + b.b) / 2) => have q6 : (((b.a + b.b) / 2) : ℝ) ≤ b.a := ((not_lt.mp q5) :); have q7 : (b.a : ℝ) < b.b := ((Band.lt b) :);
                                    (lt_irrefl _ (by linear_combination q6 + (1 / 2) * q7 : (0 : ℝ) < 0) :)
                                  have q10 := Classical.byContradiction q9
                                  have q14 := Band.lt ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })
                                  have q17 := fun (q1 : ¬2 / 3 * b.b < l.b) => have q11 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
                                    have q12 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
                                    have q13 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) ≤ (2 / 3 * b.b) := ((not_lt.mp q1) :);
                                    have q15 : (b.a : ℝ) < (@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) := (q14 :); (lt_irrefl _ (by linear_combination ratio + (-(2)) * q12 + 3 * q13 + q15 : (0 : ℝ) < 0) :)
                                  exact Classical.byContradiction q17)
  have i : ∀ᶠ t in 𝓝 l.b, log l.b - log t < ε :=
    ((continuousAt_const.sub (continuousAt_id.log l.pos'.ne')).eventually
      (gt_mem_nhds (by simpa using p)))
  have j : ∀ᶠ t in 𝓝 l.b, (t⁻¹ - l.b⁻¹)*x < b.mu :=
    (((continuousAt_id.inv₀ l.pos'.ne').sub continuousAt_const).mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using b.mu_pos))
  obtain ⟨t,hi,⟨ht,he⟩,hf⟩ := (self_mem_nhdsWithin (a := l.b) (s := Set.Iio l.b)
    |> Eventually.and <| (((lt_mem_nhds m).and i).and j).filter_mono nhdsWithin_le_nhds).exists

  let r : Band := ⟨t,b.b,by (set_option backward.isDefEq.respectTransparency false in
                             have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                             have q9 := fun (q1 : ¬0 < t) => have q2 : (0 : ℝ) < b.a := ((Band.pos b) :); have q3 : (t : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q6 : ((2 / 3 * b.b) : ℝ) < t := (ht :);
                               have q7 : (b.a : ℝ) < b.b := ((Band.lt b) :); (lt_irrefl _ (by linear_combination q2 + (3 / 2) * q3 + (3 / 2) * q6 + q7 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q9),by (set_option backward.isDefEq.respectTransparency false in
                                                                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                     have q4 := Band.pos b
                                                                     have q9 := fun (q5 : ¬b.a < (b.a + b.b) / 2) => have q6 : (((b.a + b.b) / 2) : ℝ) ≤ b.a := ((not_lt.mp q5) :); have q7 : (b.a : ℝ) < b.b := ((Band.lt b) :);
                                                                       (lt_irrefl _ (by linear_combination q6 + (1 / 2) * q7 : (0 : ℝ) < 0) :)
                                                                     have q10 := Classical.byContradiction q9
                                                                     have q16 := fun (q1 : ¬t < b.b) => have q2 : (b.a : ℝ) < b.b := ((Band.lt b) :);
                                                                       have q11 : (t : ℝ) < (@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) := (hi :); have q12 : (b.b : ℝ) ≤ t := ((not_lt.mp q1) :);
                                                                       have q13 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
                                                                       have q14 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
                                                                       (lt_irrefl _ (by linear_combination q2 + 2 * q11 + 2 * q12 + 2 * q14 : (0 : ℝ) < 0) :)
                                                                     exact Classical.byContradiction q16)⟩
  refine ⟨l,r,⟨?_,length b l ?_ ?_⟩,⟨?_,length b r ratio ?_⟩,⟨rfl,rfl,hi⟩,?_,?_⟩
  · dsimp only [l]; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                     have q6 := fun (q1 : ¬(b.a + b.b) / 2 ≤ 3 / 2 * b.a) => have q4 : ((3 / 2 * b.a) : ℝ) < ((b.a + b.b) / 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination ratio + 2 * q4 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q6)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := Band.pos b
     have q9 := fun (q5 : ¬b.a < (b.a + b.b) / 2) => have q6 : (((b.a + b.b) / 2) : ℝ) ≤ b.a := ((not_lt.mp q5) :); have q7 : (b.a : ℝ) < b.b := ((Band.lt b) :); (lt_irrefl _ (by linear_combination q6 + (1 / 2) * q7 : (0 : ℝ) < 0) :)
     have q10 := Classical.byContradiction q9
     have q15 := fun (q1 : ¬l.b ≤ 2 * b.a) => have q3 : (0 : ℝ) < b.a := ((Band.pos b) :); have q11 : ((2 * b.a) : ℝ) < (@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) := ((not_le.mp q1) :);
       have q12 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
       have q13 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q4, lt := q10 })) : ℝ) = ((b.a + b.b) / 2) := (mid :); (lt_irrefl _ (by linear_combination q3 + ratio + 2 * q11 + 2 * q13 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q15)
  · dsimp only [l]; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q5 := fun (q1 : ¬(b.b - b.a) / 2 ≤ (b.a + b.b) / 2 - b.a) => have q3 : (((b.a + b.b) / 2 - b.a) : ℝ) < ((b.b - b.a) / 2) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q5)
  · dsimp only [r]; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q7 := fun (q1 : ¬b.b ≤ 3 / 2 * t) => have q4 : ((2 / 3 * b.b) : ℝ) < t := (ht :); have q5 : ((3 / 2 * t) : ℝ) < b.b := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q4 + (2 / 3) * q5 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q7)
  · dsimp only [r]; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     have q3 := Band.pos b
                     have q8 := fun (q4 : ¬b.a < (b.a + b.b) / 2) => have q5 : (((b.a + b.b) / 2) : ℝ) ≤ b.a := ((not_lt.mp q4) :); have q6 : (b.a : ℝ) < b.b := ((Band.lt b) :);
                       (lt_irrefl _ (by linear_combination q5 + (1 / 2) * q6 : (0 : ℝ) < 0) :)
                     have q9 := Classical.byContradiction q8
                     have q14 := fun (q1 : ¬(b.b - b.a) / 2 ≤ b.b - t) => have q10 : ((@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q3, lt := q9 })) : ℝ) = ((b.a + b.b) / 2) := (mid :);
                       have q11 : ((b.b - t) : ℝ) < ((b.b - b.a) / 2) := ((not_le.mp q1) :); have q12 : (t : ℝ) < (@Band.b ({ a := b.a, b := (b.a + b.b) / 2, pos := q3, lt := q9 })) := (hi :);
                       (lt_irrefl _ (by linear_combination q10 + q11 + q12 : (0 : ℝ) < 0) :)
                     exact Classical.byContradiction q14)
  · rw [Band.ell_eq,Band.ell_eq,Band.ell_eq]
    dsimp only [l,r] at he ⊢
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q5 := fun (q1 : ¬log ((b.a + b.b) / 2) - log b.a + (log b.b - log t) ≤ log b.b - log b.a + ε) => have q3 : ((log b.b - log b.a + ε) : ℝ) < (log ((b.a + b.b) / 2) - log b.a + (log b.b - log t)) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination he + q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)
  · unfold Band.mu at hf ⊢
    dsimp only [l,r] at hf ⊢
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q5 := fun (q1 : ¬(b.a⁻¹ - ((b.a + b.b) / 2)⁻¹ + (t⁻¹ - b.b⁻¹)) * x ≤ (b.a⁻¹ - b.b⁻¹) * (x + 1)) => have q3 : (((b.a⁻¹ - b.b⁻¹) * (x + 1)) : ℝ) < ((b.a⁻¹ - ((b.a + b.b) / 2)⁻¹ + (t⁻¹ - b.b⁻¹)) * x) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination hf + q3 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
