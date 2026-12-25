-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Chest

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

/-- Tagged in all lanes. -/
def Mark (ι : K →+* F) (b : Band) (m : ℕ) (x : Desk P α) (X : α → N → 𝓞 K) :=
  ∀ i, PowerTag ι b m x (fun a => X a i)

/-- Batch eligible for the band, power and log-width. -/
def Sealed (ι : K →+* F) (b : Band) (m : ℕ) (w : ℝ) (x : Batch P K) :=
  Mark ι b m x.desk x.signal ∧ Cubic w x.signal

variable {ι : K →+* F} {b : Band} {m : ℕ} {v w : ℝ}

namespace Mark
variable {x : Desk P α} {X : α → N → 𝓞 K}

theorem add (h : Mark ι b m x X) {Y} (g : Mark ι b m x Y) :
    Mark ι b m x (X + Y) := fun i => (h i).add (g i)

theorem sub (h : Mark ι b m x X) {Y} (g : Mark ι b m x Y) :
    Mark ι b m x (X - Y) := fun i => (h i).sub (g i)

theorem blank (h : x.Vanish X) : Mark ι b m x X :=
  fun i => (h.comp (fun f => f i)).powerTag


theorem narrow (h : Mark ι b m x X) {c : Band} (sub : c ⊆ b) :
    Mark ι c m x X := fun i => (h i).narrow sub

variable [Spectrum.WAPI] [IsGalois ℚ K]

theorem holds (h : Mark ι b m x X) {y : Desk P β} {p} (e : Holds x y p) :
    Mark ι b m y (X ∘ p) :=
  fun i => (h i).carry (e.signal _)

variable [Laws P]

theorem joined {y : Desk P β} {Y} (h : Mark ι b m x X) (g : Mark ι b m y Y) :
    Mark ι b m (x.pair y) (join X Y) :=
  (h.holds (Holds.fst x y)).add (g.holds (Holds.snd x y))

variable [Fintype N] [Nonempty N]

set_option maxHeartbeats 4000000 in
theorem image (h : Mark ι b m x X) (c : Cubic w X) :
    ∃ y : Batch P K, Sealed ι b m w y ∧ lanes N * y.e = x.H X ∧ lanes N * y.h ≤ x.ht := by
  obtain ⟨y,o,_⟩ := x.image_batch X
  exact ⟨y.batch,⟨o.tagged h,o.cube c⟩,by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 qi2 qi3 _ _ _ _ qi4 qi5 _
                                           let q2 : ℝ := Nat.cast (Fintype.card N)
                                           let q3 := q2 * Batch.e (Batch.On.batch y)
                                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                           let q6 := q2⁻¹
                                           let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q6 1 Cash.Proof.eps))
                                           let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps)
                                           let q11 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps)
                                           let q12 := Cash.Proof.node q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                           let q16 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                           let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                           let q18 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q17)
                                           have q19 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q6)) (@Cash.Proof.normAtom ℝ q5
                                             (log q2⁻¹))
                                           have q20 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q6 1 Cash.Proof.eps)
                                           have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Desk.H x X) _ _ _ 1 q20) rfl
                                           have q22 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)) q17
                                           have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q24 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q25 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                                           have q26 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                                           have q27 := Cash.Proof.both _ _ _ _ _ _ _ q23 (Cash.Proof.left1 _ _ _ _ _ q24 q25) q26
                                           have q28 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q19 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q21 q22 q27
                                           let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps)
                                           let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                           have q36 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps)
                                           have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q36) rfl
                                           have q40 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q41 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.azr ℝ q5 q9)
                                           have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q43 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps))
                                           have q44 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                             (Cash.L.Lg q35) 1 Cash.Proof.eps)))
                                           have q48 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                                           have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q54
                                           have q56 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                           have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q55 q56
                                           have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5)
                                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi5)
                                           have q61 := fun (q53 : q2 ≤ 0) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q53 :); have q60 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58) (Cash.L.negD _ _ 1 q54
                                             (Cash.L.packD _ _ q59)) :); (Cash.L.botD _ q60 :)
                                           have q62 := fun (q47 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps)) 6) => have q52 := (fun (q49 : 0 < q6) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                             (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q49 :);
                                             have q51 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q50) q47 :); (Cash.L.botD _ q51 :) :); (Or.elim (And.left q48) q52 q61 :)
                                           have q65 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (Desk.H x X) q2) (@Cash.Proof.normMul ℝ _ _ q6 q9 _ q7 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ q6) q21)
                                           have q66 := @Cash.Proof.normAtom ℝ q5 (Batch.e (Batch.On.batch y))
                                           have q67 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q68 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps))
                                           have q69 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q66 q67) q68
                                           have q70 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q69 (@Batch.Out.e _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ o)
                                           have q71 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Batch.e (Batch.On.batch y)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q72 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q73 := Cash.Proof.both _ _ _ _ _ _ _ q71 q72 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q74 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q6 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q75 := Cash.Proof.both _ _ _ _ _ _ _ q67 q74 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q76 := Cash.L.negD _ _ 4 q75 (Cash.L.negD _ _ 4 q73 (Cash.L.packD _ _ q70))
                                           have q77 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q5 q7)
                                           let q78 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
                                           have q79 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           let q80 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q78)
                                           have q85 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q86 := @Cash.Proof.cLeaf ℝ q5 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q87 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q89 := Cash.Proof.both _ _ _ _ _ _ _ q85 q88 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q95 := fun (q93 : Cash.L.D q80 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q77
                                             (Cash.Proof.left1 _ _ _ _ _ q79 q25) _ _ 4 _ (@Cash.L.topD ℝ q5 q7) (@Cash.L.topD ℝ q5 q31) q76 q93 rfl
                                           have q96 := @Cash.L.unpackD ℝ q5 q80 Cash.Proof.Kind.eq (Cash.L.refute _ _ q95)
                                           let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                           let q99 := Cash.Proof.node q98 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps)))
                                           have q100 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (log q2))
                                           have q101 := @Cash.Proof.aj ℝ q5 q98 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
                                           have q102 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                           have q103 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps))
                                           have q104 := Cash.Proof.both _ _ _ _ _ _ _ q102 (Cash.Proof.left0 _ _ _ _ _ q79 q103) q103
                                           have q105 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q100 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q37 q101 q104
                                           have q109 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q110 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q111 := Cash.Proof.both _ _ _ _ _ _ _ q110 q42 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q112 := Cash.Proof.both _ _ _ _ _ _ _ q109 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                           have q116 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps))
                                           have q117 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps))
                                           have q118 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q79 q116) q117
                                           have q119 := @Cash.Proof.aj ℝ q5 q98 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps)))
                                           have q121 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q98 _ (@Cash.Proof.normAtom ℝ q5 (log q2)) q109)
                                             (@Cash.Proof.normNeg ℝ _ _ q17 _ (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹)) q87) (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv q2)))
                                           have q122 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q98 q17 _ _ _ q102 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q121)
                                           have q123 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q98 q17) Cash.Proof.Kind.eq q122
                                           have q124 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                           have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q124 rfl
                                           have q126 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                           have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q126 (@Eq.refl Bool true)
                                           have q128 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                           have q129 := Cash.Proof.heqMul _ _ _ q123 (Cash.Proof.mulL _ _ _ _ _ _ q125 q127 q128)
                                           have q148 := fun (q10 : Cash.L.D q12 1) => have q82 := (fun (q30 : Cash.L.D q31 4) => have q39 := (fun (q34 : Cash.L.D q35 3) => Cash.L.Product.conflict _ _ _ q37 _ _ _
                                             (@Cash.L.topD ℝ _ _) q30 q34 rfl :); have q46 := (fun (q33 : Cash.L.D q9 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9)
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43) _ _ _ _ q33 (Cash.L.refute _ _ q39) q10 q44 (@Eq.refl Bool true) :); have q64 := (fun
                                             (q32 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q46) (Cash.L.refute _ _ q62) q32 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q77 (Cash.Proof.left1 _ _ _ _ _ q79 q25) _ _ 4 _ (Cash.L.refute _ _ q64) q30 q76
                                             (@Cash.L.topD ℝ q5 q80) (@Eq.refl Bool true) :) :); have q84 := (fun (q29 : Cash.L.D q7 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7)
                                             (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q7)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q25) _ _ 4 _ q29 (Cash.L.refute _ _ q82) q76 (@Cash.L.topD ℝ q5 q80) rfl :); have q91 := (fun (q15 : Cash.L.D q18 3) => Cash.L.orClash _ _ _ _ q28
                                             (Cash.L.refute _ _ q84) (Cash.L.negD _ _ _ q89 q15) :); have q92 := (@Cash.L.unpackD ℝ q5 q18 Cash.Proof.Kind.eq (Cash.L.refute _ _ q91) :); have q108 := (fun (q106 : Cash.L.D q35 4) =>
                                             Cash.L.Product.conflict _ _ _ q37 1 _ _ (Cash.L.packD _ _ q59) (Cash.L.refute _ _ q82) q106 rfl :); have q114 := (fun (q97 : Cash.L.D q99 3) => Cash.L.orClash _ _ _ _ q105
                                             (Cash.L.refute _ _ q108) (Cash.L.negD _ _ _ q112 q97) :); have q115 := (@Cash.L.unpackD ℝ q5 q99 Cash.Proof.Kind.eq (Cash.L.refute _ _ q114) :); have q120 := (Cash.Proof.hadd _ _ _ _ _ q96 q115
                                             (Cash.Proof.right1 _ _ _ _ _ q118 q119) :); have q130 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q120 q129 (@Cash.Proof.both ℝ _ q98 _ _ _ _ _ _ q109 (@Cash.Proof.aj ℝ _ _ _)
                                             (@Cash.Proof.azl ℝ _ _)) :); have q131 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q92 q130 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q17 _ _ _ _ _
                                             (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q86 q116) q87 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q133 := (fun (q14 : Cash.L.D q9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azr ℝ _ q9))
                                             (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ 4 q14 (@Cash.L.topD ℝ _ _) q10 (Cash.L.packD _ Cash.Proof.Kind.eq q131) rfl :); have q136 := (fun
                                             (q134 : Cash.L.D q9 4) => Cash.L.Product.conflict _ _ _ q21 _ _ _ q134 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q84) rfl :); have q137 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q133)
                                             (Cash.L.refute _ _ q136) :); have q139 := (fun (q13 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1
                                             (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q137 (Cash.L.refute _ _ q62) q13 rfl :); have q143 := (fun (q141 : Cash.L.D q35 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43) _ _ _ 4 (@Cash.L.topD ℝ q5 q9) q141 q10
                                             (Cash.L.packD _ Cash.Proof.Kind.eq q131) rfl :); have q144 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q143) (Cash.L.refute _ _ q108) :); have q146 := (fun (q140 : Cash.L.D q31 5) =>
                                             Cash.L.Product.conflict _ _ _ q37 1 _ _ (Cash.L.packD _ _ q59) q140 q144 rfl :);
                                             (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                (@Cash.Proof.azl ℝ _ q7)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 4 _ (Cash.L.refute _ _ q139) (Cash.L.refute _ _ q146) q76
                                                (@Cash.L.topD ℝ q5 q80) rfl :)
                                           have q151 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q152 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ q31 q35 (@Cash.Proof.normAtom ℝ q5 q2) q66 q37) q151
                                           have q153 := @Cash.Proof.aj ℝ q5 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                           have q154 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Desk.H x X)) q152 q153
                                           have q155 := fun (q150 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Desk.H x X)) => Cash.Proof.certify _ _ _ _ q154 q150
                                           have q157 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                           have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Desk.H x X)) q157
                                           have q159 := @Cash.Proof.ajs ℝ q5 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps))
                                           have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ q31 q35 (@Cash.Proof.normAtom ℝ q5 q2) q66 q37) q158 q159
                                           have q161 := fun (q156 : Cash.Proof.cmp Cash.Proof.Kind.gt (Desk.H x X) q3) => Cash.Proof.certify _ _ _ _ q160 q156
                                           have q210 := fun (q1 : ¬q3 = Desk.H x X) => have q163 := (fun (q149 : Cash.L.D q12 4) => Cash.L.orClash _ _ _ _ (Or.imp q155 q161 (Cash.Proof.neCases _ _ _ q1))
                                             (@Cash.L.weaken ℝ _ q12 4 6 rfl q149) (@Cash.L.negD ℝ _ q12 _ 5 (@Cash.Proof.both ℝ _ q9 _ _ q35 _ _ _ q157 q40 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.L.weaken ℝ _ q12 4 5
                                             (@Eq.refl Bool true) q149)) :); have q164 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q148) (Cash.L.refute _ _ q163) :); have q178 := (fun (q167 : Cash.L.D q31 4) => have q172 := (fun
                                             (q170 : Cash.L.D q35 3) => Cash.L.Product.conflict _ _ _ q37 _ _ _ (@Cash.L.topD ℝ _ _) q167 q170 rfl :); have q174 := (fun (q169 : Cash.L.D q9 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43) _ _ _ _ q169 (Cash.L.refute _ _ q172) q164 q44 rfl :);
                                             have q176 := (fun (q168 : Cash.L.D q7 5) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q174) (Cash.L.refute _ _ q62) q168 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q77 (Cash.Proof.left1 _ _ _ _ _ q79 q25) _ _ 4 _ (Cash.L.refute _ _ q176) q167 q76
                                             (@Cash.L.topD ℝ q5 q80) rfl :) :); have q180 := (fun (q166 : Cash.L.D q7 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7)
                                             (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q31) q77 (Cash.Proof.left1 _ _ _ _ _ q79 q25) _ _ 4 _ q166 (Cash.L.refute _ _ q178) q76 (@Cash.L.topD ℝ q5 q80) rfl :); have q182 := (fun
                                             (q165 : Cash.L.D q18 3) => Cash.L.orClash _ _ _ _ q28 (Cash.L.refute _ _ q180) (@Cash.L.negD ℝ _ q18 _ 3 q89 q165) :); have q183 := (@Cash.L.unpackD ℝ q5 q18 Cash.Proof.Kind.eq
                                             (Cash.L.refute _ _ q182) :); have q187 := (fun (q185 : Cash.L.D q35 4) => Cash.L.Product.conflict _ _ _ q37 1 _ _ (Cash.L.packD _ _ q59) (Cash.L.refute _ _ q178) q185 rfl :); have q189 := (fun
                                             (q184 : Cash.L.D q99 3) => Cash.L.orClash _ _ _ _ q105 (Cash.L.refute _ _ q187) (@Cash.L.negD ℝ _ q99 _ 3 q112 q184) :); have q190 := (@Cash.L.unpackD ℝ q5 q99 Cash.Proof.Kind.eq
                                             (Cash.L.refute _ _ q189) :); have q191 := (Cash.Proof.hadd _ _ _ _ _ q96 q190 (Cash.Proof.right1 _ _ _ _ _ q118 q119) :); have q192 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q191 q129
                                             (@Cash.Proof.both ℝ _ q98 _ _ _ _ _ _ q109 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q193 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q183 q192
                                             (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q17 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q86 q116) q87 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q195 := (fun
                                             (q8 : Cash.L.D q9 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9
                                             (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ 4 q8 (@Cash.L.topD ℝ _ _) q164
                                             (Cash.L.packD _ Cash.Proof.Kind.eq q193) rfl :); have q198 := (fun (q196 : Cash.L.D q9 4) => Cash.L.Product.conflict _ _ _ q21 _ _ _ q196 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q180) rfl :);
                                             have q199 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q195) (Cash.L.refute _ _ q198) :); have q201 := (fun (q4 : Cash.L.D q7 5) => Cash.L.Product.conflict _ _ _
                                             (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q199 (Cash.L.refute _ _ q62) q4 rfl :); have q205 := (fun (q203 : Cash.L.D q35 2) =>
                                             Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q35) q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43) _ _ _ 4
                                             (@Cash.L.topD ℝ q5 q9) q203 q164 (Cash.L.packD _ Cash.Proof.Kind.eq q193) rfl :); have q206 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q205) (Cash.L.refute _ _ q187) :); have q208 := (fun
                                             (q202 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ q37 1 _ _ (Cash.L.packD _ _ q59) q202 q206 rfl :);
                                             (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                                (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 4 _ (Cash.L.refute _ _ q201) (Cash.L.refute _ _ q208) q76 (@Cash.L.topD ℝ q5 q80) rfl :)
                                           exact Classical.byContradiction q210),by (set_option backward.isDefEq.respectTransparency false in
                                                                                     rename_i qi1 qi2 qi3 _ _ _ _ qi4 qi5 _
                                                                                     let q2 : ℝ := Nat.cast (Fintype.card N)
                                                                                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                     let q5 := q2⁻¹
                                                                                     let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.ht x) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps))
                                                                                     let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                                                     let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                     let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps)
                                                                                     let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                                                                     let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                                     let q12 := Cash.Proof.node q8 q11
                                                                                     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.ht x) 1 Cash.Proof.eps)
                                                                                     have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                       (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi5)
                                                                                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps))
                                                                                     have q21 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.ht x) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q4 q20)
                                                                                     have q23 := @Cash.Proof.normAtom ℝ q4 (Batch.h (Batch.On.batch y))
                                                                                     have q24 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps)
                                                                                     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q24) rfl
                                                                                     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q23 q25
                                                                                     have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.ht x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.ht x)) q27
                                                                                     have q29 := @Cash.Proof.aj ℝ q4 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.ht x) 1 Cash.Proof.eps))
                                                                                     let q31 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
                                                                                     have q32 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q33 := Cash.Proof.pre (Cash.L.Lg q20) 1 Cash.Proof.eps
                                                                                     let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                                                                     have q35 := Cash.Proof.left1 _ _ _ _ _ q32 (@Cash.Proof.azr ℝ q4 q34)
                                                                                     let q36 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
                                                                                     let q37 := Cash.Proof.node q34 q36
                                                                                     have q42 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                                                                     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Desk.ht x) _ _ _ 1 q42) rfl
                                                                                     have q44 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.ht x)) (@Cash.Proof.normAtom ℝ q4 q5) q43
                                                                                     have q45 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Desk.ht x) q2) q44
                                                                                     have q46 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q47 := @Cash.Proof.ajs ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps))
                                                                                     have q48 := Cash.Proof.normSub _ _ _ _ _ q45 (Cash.Proof.normNeg _ _ _ q23 q46) q47
                                                                                     have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 (@Batch.Out.h _ _ qi2 _ _ _ _ _ _ _ _ _ _ _ o)
                                                                                     have q50 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.h (Batch.On.batch y)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.ht x) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                     have q53 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.ht x) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q54 := Cash.Proof.both _ _ _ _ _ _ _ q46 q53 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                     have q55 := Cash.L.negD _ _ 6 q54 (Cash.L.negD _ _ 5 q52 (Cash.L.packD _ _ q49))
                                                                                     let q64 := Cash.Proof.node (Cash.Proof.node q8 q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q65 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 q2)
                                                                                       (@Cash.Proof.normAtom ℝ q4 q5)) (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹))
                                                                                     have q66 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q67 := Cash.Proof.left1 _ _ _ _ _ q32 (@Cash.Proof.azr ℝ q4 q8)
                                                                                     have q68 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azr ℝ q4 q8)
                                                                                     have q70 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q65
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q43 q66 q69
                                                                                     have q76 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                                                                     have q82 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q82
                                                                                     have q84 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                                                     have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q83 q84
                                                                                     have q88 := fun (q81 : q2 ≤ 0) => have q86 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q85 q81 :); have q87 := (Cash.L.intersect _ 5 2
                                                                                       (Cash.L.packD _ _ q86) (@Cash.L.negD ℝ _ _ _ 1 q82 (Cash.L.packD _ _ q18)) :); (Cash.L.botD _ q87 :)
                                                                                     have q89 := fun (q75 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) 6) => have q80 := (fun (q77 : 0 < q5) =>
                                                                                       have q78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5)
                                                                                       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q77 :);
                                                                                       have q79 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q78) q75 :); (Cash.L.botD _ q79 :) :); (Or.elim (And.left q76) q80 q88 :)
                                                                                     have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
                                                                                     have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q31) rfl
                                                                                     have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ _ _)
                                                                                     have q104 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                                                                     have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q104 (@Eq.refl Bool true)
                                                                                     have q106 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     let q109 := Cash.Proof.node (Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) q11
                                                                                     have q110 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                                                                     have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                                     have q112 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q113 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q114 := Cash.Proof.left1 _ _ _ _ _ q113 (@Cash.Proof.azr ℝ q4 q34)
                                                                                     have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q112 (@Cash.Proof.azr ℝ q4 q34)
                                                                                     have q116 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q110 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9)
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20) q25 q111 q115
                                                                                     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) rfl
                                                                                     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q33) rfl
                                                                                     have q137 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                                                                     have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q137 rfl
                                                                                     have q139 := Cash.Proof.mulL _ _ _ _ _ _ q136 q138 (@Cash.Proof.aj ℝ _ _ _)
                                                                                     have q140 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)))
                                                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                                     have q142 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                                     have q143 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))
                                                                                     have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q10))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q145 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q142 q143) q144
                                                                                     have q146 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)))
                                                                                       (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)))
                                                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                                                     have q148 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q148
                                                                                     have q150 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹)) q150
                                                                                     have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                                       (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q153 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q149 q151 q152) (And.right (And.right (Cash.L.Rules.inv q2)))
                                                                                     have q154 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q113 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q153)
                                                                                     have q155 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q154
                                                                                     have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q137 rfl
                                                                                     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q104 rfl
                                                                                     have q158 := Cash.Proof.heqMul _ _ _ q155 (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q152)
                                                                                     have q160 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q161 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                                     have q162 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                                                                                     have q163 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q32 q161) q162
                                                                                     have q164 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10))
                                                                                     have q176 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q177 := Cash.Proof.both _ _ _ _ _ _ _ q176 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                                     have q190 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q36 q11) (@Cash.Proof.aj ℝ _ q8 _)
                                                                                     have q191 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q8 (Cash.Proof.node q36 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q192 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q34 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))) (Cash.Proof.node
                                                                                       (Cash.Proof.node q8 (Cash.Proof.node q36 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                                                     have q193 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q190 q191) q192
                                                                                     have q194 := @Cash.Proof.cLeaf ℝ q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q195 := Cash.Proof.right0 _ _ _ _ _ q194 (@Cash.Proof.azl ℝ q4 q11)
                                                                                     have q196 := Cash.Proof.right1 _ _ _ _ _ q195 (@Cash.Proof.aj ℝ q4 q8 q11)
                                                                                     have q197 := @Cash.Proof.aj ℝ q4 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                                                     have q198 := @Cash.Proof.cLeaf ℝ q4 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q199 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps))
                                                                                     have q200 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                       (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                                                     have q201 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q198 q199) (Cash.Proof.right0 _ _ _ _ _ q196 q197) q200
                                                                                     have q205 := fun (q1 : ¬q2 * Batch.h (Batch.On.batch y) ≤ Desk.ht x) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                                                       (Cash.Proof.normSub _ _ _ _ _ q26 q28 q29) (Cash.Proof.negLE _ _ _ q1) :); have q97 := (fun (q71 : Cash.L.D q6 4) => have q91 := (fun
                                                                                       (q74 : Cash.L.D q15 3) => Cash.L.Product.conflict _ _ _ q43 _ _ _ q74 (Cash.L.refute _ _ q89) q71 rfl :); have q93 := (fun (q73 : Cash.L.D q20 6) =>
                                                                                       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20)
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q22 q35 _ _ 1 _ q73 (Cash.L.refute _ _ q91) (Cash.L.packD _ _ q30) (@Cash.L.topD ℝ q4 q37) rfl :);
                                                                                       have q95 := (fun (q72 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q25 1 _ _ (Cash.L.packD _ _ q18) q72 (Cash.L.refute _ _ q93) rfl :);
                                                                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9)
                                                                                       (@Cash.Proof.left0 ℝ _ _ q6 q9 _ q6 q50 (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _
                                                                                       (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q4 q8)) _ _ 5 _ q71 (Cash.L.refute _ _ q95) q55 (@Cash.L.topD ℝ q4 q12) rfl :) :); have q99 := (fun
                                                                                       (q63 : Cash.L.D q64 3) => Cash.L.orClash _ _ _ _ q70 (Cash.L.refute _ _ q97) q63 :); have q100 := (@Cash.L.unpackD ℝ q4 q64 Cash.Proof.Kind.eq
                                                                                       (Cash.L.refute _ _ q99) :); have q107 := (Cash.Proof.heqMul _ _ _ q100 (Cash.Proof.mulL _ _ _ _ _ _ q103 q105 q106) :); have q129 := (fun
                                                                                       (q118 : Cash.L.D q9 4) => have q123 := (fun (q121 : Cash.L.D q20 3) => Cash.L.Product.conflict _ _ _ q25 _ _ _ (@Cash.L.topD ℝ _ _) q118 q121 rfl :);
                                                                                       have q125 := (fun (q120 : Cash.L.D q15 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20)
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q22 q35 _ _ 1 _ (Cash.L.refute _ _ q123) q120 (Cash.L.packD _ _ q30) (@Cash.L.topD ℝ q4 q37) rfl :);
                                                                                       have q127 := (fun (q119 : Cash.L.D q6 5) => Cash.L.Product.conflict _ _ _ q43 _ _ _ (Cash.L.refute _ _ q125) (Cash.L.refute _ _ q89) q119 rfl :);
                                                                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9)
                                                                                       (@Cash.Proof.left0 ℝ _ _ q6 q9 _ q6 q50 (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 q112 (@Cash.Proof.azr ℝ q4 q8)) _ _ 5 _
                                                                                       (Cash.L.refute _ _ q127) q118 q55 (@Cash.L.topD ℝ q4 q12) rfl :) :); have q131 := (fun (q117 : Cash.L.D q20 4) => Cash.L.Product.conflict _ _ _ q25 1 _ _
                                                                                       (Cash.L.packD _ _ q18) (Cash.L.refute _ _ q129) q117 rfl :); have q133 := (fun (q108 : Cash.L.D q109 3) => Cash.L.orClash _ _ _ _ q116
                                                                                       (Cash.L.refute _ _ q131) q108 :); have q134 := (@Cash.L.unpackD ℝ q4 q109 Cash.Proof.Kind.eq (Cash.L.refute _ _ q133) :);
                                                                                       have q141 := (Cash.Proof.heqMul _ _ _ q134 (Cash.Proof.mulL _ _ _ _ _ _ q139 q135 q140) :); have q147 := (Cash.Proof.hadd _ _ _ _ _ q107 q141
                                                                                       (Cash.Proof.right1 _ _ _ _ _ q145 q146) :); have q159 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q147 q158 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q148 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q150 (@Cash.Proof.azr ℝ _ _))
                                                                                       (@Cash.Proof.aj ℝ _ _ _)) :); have q167 := (fun (q14 : Cash.L.D q15 1) => have q39 := (fun (q19 : Cash.L.D q20 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q22 q35 _ _ 1 _ q19 q14 (Cash.L.packD _ _ q30)
                                                                                       (@Cash.L.topD ℝ q4 q37) (@Eq.refl Bool true) :); have q41 := (fun (q17 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _
                                                                                       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ _ (Cash.L.packD _ _ q18) q17
                                                                                       (Cash.L.refute _ _ q39) rfl :); have q57 := (fun (q16 : Cash.L.D q12 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) (@Cash.Proof.left0 ℝ _ _ q6 q9 _ q6
                                                                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl)
                                                                                       (@Cash.Proof.azr ℝ _ q8)) _ _ 5 _ (@Cash.L.topD ℝ q4 q6) (Cash.L.refute _ _ q41) q55 q16 rfl :); have q58 := (@Cash.L.unpackD ℝ q4 q12 Cash.Proof.Kind.ge
                                                                                       (Cash.L.refute _ _ q57) :); have q61 := (fun (q59 : Cash.L.D q37 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q22 q35 _ _ 1 _ (@Cash.L.topD ℝ q4 q20) q14
                                                                                       (Cash.L.packD _ _ q30) q59 rfl :); have q62 := (@Cash.L.unpackD ℝ q4 q37 Cash.Proof.Kind.gt (Cash.L.refute _ _ q61) :);
                                                                                       have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q62 q159 (Cash.Proof.both _ _ _ _ _ _ _ q160 q163 q164) :);
                                                                                       have q166 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q165 (@Cash.Proof.both ℝ _ q8 q11 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _
                                                                                       (@Eq.refl Bool true)) q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q166 :) :); have q170 := (fun (q168 : Cash.L.D q15 4) =>
                                                                                       Cash.L.Product.conflict _ _ _ q43 _ _ _ q168 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q97) rfl :); have q171 := (Cash.L.intersect _ _ _
                                                                                       (Cash.L.refute _ _ q167) (Cash.L.refute _ _ q170) :); have q173 := (fun (q13 : Cash.L.D q6 5) => Cash.L.Product.conflict _ _ _
                                                                                       (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q171 (Cash.L.refute _ _ q89) q13 rfl :);
                                                                                       have q175 := (fun (q3 : Cash.L.D q12 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6)
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) (@Cash.Proof.left0 ℝ _ _ q6 q9 _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q6))
                                                                                       (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) _ _ 5 _ (Cash.L.refute _ _ q173)
                                                                                       (@Cash.L.topD ℝ q4 q9) q55 q3 rfl :); have q178 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q10)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q177 (Cash.L.refute _ _ q175)) :); have q183 := (fun (q181 : Cash.L.D q9 5) =>
                                                                                       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9)
                                                                                       (@Cash.Proof.left0 ℝ _ _ q6 q9 _ q6 q50 (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 q112 (@Cash.Proof.azr ℝ q4 q8)) _ _ 5 _
                                                                                       (Cash.L.refute _ _ q173) q181 q55 (@Cash.L.topD ℝ q4 q12) rfl :); have q185 := (fun (q180 : Cash.L.D q20 5) => Cash.L.Product.conflict _ _ _ q25 1 _ _
                                                                                       (Cash.L.packD _ _ q18) (Cash.L.refute _ _ q183) q180 rfl :); have q187 := (fun (q179 : Cash.L.D q37 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q20) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q22 q35 _ _ 1 _ (Cash.L.refute _ _ q185)
                                                                                       (@Cash.L.topD ℝ q4 q15) (Cash.L.packD _ _ q30) q179 rfl :); have q188 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q34 q36 _ _ _ _ _ q160 q32
                                                                                       (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.refute _ _ q187) :); have q189 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q33)
                                                                                       (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)) Cash.Proof.Kind.gt q188 :); have q202 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q189
                                                                                       (Cash.Proof.hadd _ _ _ _ _ q100 q134 q193) q201 :); have q203 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q202 q155
                                                                                       (@Cash.Proof.both ℝ _ _ _ _ _ _ q12 q12 q113 (@Cash.Proof.left1 ℝ _ q12 _ _ _ q12 q68 (@Cash.Proof.azr ℝ _ q12)) (@Cash.Proof.azl ℝ _ q12)) :);
                                                                                       have q204 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q178 q203 (@Cash.Proof.both ℝ _ _ _ q8 q11 _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _
                                                                                       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q204 :)
                                                                                     exact Classical.byContradiction q205)⟩

omit [Laws P] in
theorem batch (h : Mark ι b m x X) (c : Cubic w X) (r : Reveal x X)
    {ε : ℝ} (p : 0 < ε) :
    ∃ y : Batch P K, Sealed ι b m w y ∧ lanes N * y.e = x.H X ∧ lanes N * y.h ≤ r.r + ε := by
  obtain ⟨y,o⟩ := r.out (ε / lanes N) (by positivity)
  exact ⟨y,⟨o.tagged h,o.cube c⟩,by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 qi2 qi3 _ _ _ qi4 qi5
                                     let q2 : ℝ := Nat.cast (Fintype.card N)
                                     let q3 := q2 * Batch.e y
                                     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps)
                                     let q7 := q2⁻¹
                                     let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q7 1 Cash.Proof.eps))
                                     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps)
                                     let q12 := Cash.Proof.pre q2 1 (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps)
                                     let q13 := Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                     have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q15 := Cash.Proof.left0 _ _ _ _ _ q14 (@Cash.Proof.azl ℝ q4 q8)
                                     let q19 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                     let q21 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q20)
                                     have q22 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q7)) (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹))
                                     have q23 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q7 1 Cash.Proof.eps)
                                     have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Desk.H x X) _ _ _ 1 q23) rfl
                                     have q25 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps)) q20
                                     have q26 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q27 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q28 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                                     have q29 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19)
                                     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q26 (Cash.Proof.left1 _ _ _ _ _ q27 q28) q29
                                     have q31 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) q22 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) q24 q25 q30
                                     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                     have q38 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps)
                                     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q38) rfl
                                     have q42 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q43 := Cash.Proof.left1 _ _ _ _ _ q42 (@Cash.Proof.azr ℝ q4 q10)
                                     have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q45 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps))
                                     have q46 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps)))
                                     have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                     have q56 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q56
                                     have q58 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                     have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q57 q58
                                     have q61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi5)
                                     have q63 := fun (q55 : q2 ≤ 0) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 q55 :); have q62 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q60) (Cash.L.negD _ _ 1 q56
                                       (Cash.L.packD _ _ q61)) :); (Cash.L.botD _ q62 :)
                                     have q64 := fun (q49 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)) 6) => have q54 := (fun (q51 : 0 < q7) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                       (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q51 :);
                                       have q53 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q52) q49 :); (Cash.L.botD _ q53 :) :); (Or.elim (And.left q50) q54 q63 :)
                                     have q67 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (Desk.H x X) q2) (@Cash.Proof.normMul ℝ _ _ q7 q10 _ q8 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ q7) q24)
                                     have q68 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e y)) q68
                                     have q70 := @Cash.Proof.ajs ℝ q4 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Batch.e y) 1 Cash.Proof.eps))
                                     have q71 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q67 q69 q70) (@Batch.Out.e F _ qi2 S P K _ α N x X _ _ y o)
                                     have q72 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q7 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q73 := Cash.Proof.both _ _ _ _ _ _ _ q14 q72 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q74 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.H x X) 1 (Cash.Proof.pre q7 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q75 := Cash.Proof.both _ _ _ _ _ _ _ q68 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q76 := Cash.L.negD _ _ 4 q75 (Cash.L.negD _ _ 4 q73 (Cash.L.packD _ _ q71))
                                     let q77 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
                                     have q78 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     let q79 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q77)
                                     have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q85 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q86 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q84 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q94 := fun (q92 : Cash.L.D q79 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15
                                       (Cash.Proof.left1 _ _ _ _ _ q78 q28) _ _ 4 _ (@Cash.L.topD ℝ q4 q8) (@Cash.L.topD ℝ q4 q5) q76 q92 rfl
                                     have q95 := @Cash.L.unpackD ℝ q4 q79 Cash.Proof.Kind.eq (Cash.L.refute _ _ q94)
                                     let q97 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                     let q98 := Cash.Proof.node q97 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q77) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps)))
                                     have q99 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                     have q100 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.leaf ⟨1, 0, 0⟩ q77)
                                     have q101 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q102 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps))
                                     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q101 (Cash.Proof.left0 _ _ _ _ _ q78 q102) q102
                                     have q104 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q99 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q37) q39 q100 q103
                                     have q108 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q109 := @Cash.Proof.cLeaf ℝ q4 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q110 := Cash.Proof.both _ _ _ _ _ _ _ q109 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q111 := Cash.Proof.both _ _ _ _ _ _ _ q108 q110 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                     have q115 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps))
                                     have q116 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps))
                                     have q117 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q78 q115) q116
                                     have q118 := @Cash.Proof.aj ℝ q4 q97 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps)))
                                     have q120 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q97 _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q108) (@Cash.Proof.normNeg ℝ _ _ q20 _
                                       (@Cash.Proof.normAtom ℝ q4 (log q2⁻¹)) q86) (@Cash.Proof.aj ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv q2)))
                                     have q121 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q97 q20 _ _ _ q101 q27 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q120)
                                     have q122 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q97 q20) Cash.Proof.Kind.eq q121
                                     have q123 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)
                                     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q123 rfl
                                     have q125 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)
                                     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q125 (@Eq.refl Bool true)
                                     have q127 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                     have q128 := Cash.Proof.heqMul _ _ _ q122 (Cash.Proof.mulL _ _ _ _ _ _ q124 q126 q127)
                                     have q147 := fun (q11 : Cash.L.D q13 1) => have q81 := (fun (q33 : Cash.L.D q5 4) => have q41 := (fun (q36 : Cash.L.D q37 3) => Cash.L.Product.conflict _ _ _ q39 _ _ _
                                       (@Cash.L.topD ℝ _ _) q33 q36 rfl :); have q48 := (fun (q35 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10)
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q37) q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45) _ _ _ _ q35 (Cash.L.refute _ _ q41) q11 q46 (@Eq.refl Bool true) :); have q66 := (fun (q34 : Cash.L.D q8 6) =>
                                       Cash.L.Product.conflict _ _ _ q24 _ _ _ (Cash.L.refute _ _ q48) (Cash.L.refute _ _ q64) q34 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8)
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15 (Cash.Proof.left1 _ _ _ _ _ q78 q28) _ _ 4 _ (Cash.L.refute _ _ q66) q33 q76 (@Cash.L.topD ℝ q4 q79) (@Eq.refl Bool true) :) :); have q83 := (fun
                                       (q32 : Cash.L.D q8 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                       (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q28) _ _ 4 _ q32 (Cash.L.refute _ _ q81) q76 (@Cash.L.topD ℝ q4 q79) rfl :); have q90 := (fun (q18 : Cash.L.D q21 3) => Cash.L.orClash _ _ _ _ q31
                                       (Cash.L.refute _ _ q83) (Cash.L.negD _ _ _ q88 q18) :); have q91 := (@Cash.L.unpackD ℝ q4 q21 Cash.Proof.Kind.eq (Cash.L.refute _ _ q90) :); have q107 := (fun (q105 : Cash.L.D q37 4) =>
                                       Cash.L.Product.conflict _ _ _ q39 1 _ _ (Cash.L.packD _ _ q61) (Cash.L.refute _ _ q81) q105 rfl :); have q113 := (fun (q96 : Cash.L.D q98 3) => Cash.L.orClash _ _ _ _ q104 (Cash.L.refute _ _ q107)
                                       (Cash.L.negD _ _ _ q111 q96) :); have q114 := (@Cash.L.unpackD ℝ q4 q98 Cash.Proof.Kind.eq (Cash.L.refute _ _ q113) :); have q119 := (Cash.Proof.hadd _ _ _ _ _ q95 q114
                                       (Cash.Proof.right1 _ _ _ _ _ q117 q118) :); have q129 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q119 q128 (@Cash.Proof.both ℝ _ q97 _ _ _ _ _ _ q108 (@Cash.Proof.aj ℝ _ _ _)
                                       (@Cash.Proof.azl ℝ _ _)) :); have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q91 q129 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q20 _ _ _ _ _
                                       (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q85 q115) q86 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q132 := (fun (q17 : Cash.L.D q10 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q10))
                                       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ 4 q17 (@Cash.L.topD ℝ _ _) q11 (Cash.L.packD _ Cash.Proof.Kind.eq q130) rfl :); have q135 := (fun
                                       (q133 : Cash.L.D q10 4) => Cash.L.Product.conflict _ _ _ q24 _ _ _ q133 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q83) rfl :); have q136 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q132)
                                       (Cash.L.refute _ _ q135) :); have q138 := (fun (q16 : Cash.L.D q8 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1
                                       (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q136 (Cash.L.refute _ _ q64) q16 rfl :); have q142 := (fun (q140 : Cash.L.D q37 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q37) q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45) _ _ _ 4 (@Cash.L.topD ℝ q4 q10) q140 q11
                                       (Cash.L.packD _ Cash.Proof.Kind.eq q130) rfl :); have q143 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q142) (Cash.L.refute _ _ q107) :); have q145 := (fun (q139 : Cash.L.D q5 5) =>
                                       Cash.L.Product.conflict _ _ _ q39 1 _ _ (Cash.L.packD _ _ q61) q139 q143 rfl :);
                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 4 _ (Cash.L.refute _ _ q138) (Cash.L.refute _ _ q145) q76 (@Cash.L.topD ℝ q4 q79) rfl :)
                                     have q150 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ q5 q37 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (Batch.e y)) q39) q150
                                     have q152 := @Cash.Proof.aj ℝ q4 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                     have q153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.H x X)) q151 q152
                                     have q154 := fun (q149 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (Desk.H x X)) => Cash.Proof.certify _ _ _ _ q153 q149
                                     have q156 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q157 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Desk.H x X)) q156
                                     have q158 := @Cash.Proof.ajs ℝ q4 q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps))
                                     have q159 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 _ _ q5 q37 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (Batch.e y)) q39) q157 q158
                                     have q160 := fun (q155 : Cash.Proof.cmp Cash.Proof.Kind.gt (Desk.H x X) q3) => Cash.Proof.certify _ _ _ _ q159 q155
                                     have q209 := fun (q1 : ¬q3 = Desk.H x X) => have q162 := (fun (q148 : Cash.L.D q13 4) => Cash.L.orClash _ _ _ _ (Or.imp q154 q160 (Cash.Proof.neCases _ _ _ q1)) (@Cash.L.weaken ℝ _ q13 4 6 rfl q148)
                                       (@Cash.L.negD ℝ _ q13 _ 5 (@Cash.Proof.both ℝ _ q10 _ _ q37 _ _ _ q156 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.L.weaken ℝ _ q13 4 5 (@Eq.refl Bool true) q148)) :);
                                       have q163 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q147) (Cash.L.refute _ _ q162) :); have q177 := (fun (q166 : Cash.L.D q5 4) => have q171 := (fun (q169 : Cash.L.D q37 3) =>
                                       Cash.L.Product.conflict _ _ _ q39 _ _ _ (@Cash.L.topD ℝ _ _) q166 q169 rfl :); have q173 := (fun (q168 : Cash.L.D q10 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q37) q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45) _ _ _ _ q168 (Cash.L.refute _ _ q171) q163 q46 rfl :);
                                       have q175 := (fun (q167 : Cash.L.D q8 5) => Cash.L.Product.conflict _ _ _ q24 _ _ _ (Cash.L.refute _ _ q173) (Cash.L.refute _ _ q64) q167 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15 (Cash.Proof.left1 _ _ _ _ _ q78 q28) _ _ 4 _ (Cash.L.refute _ _ q175) q166 q76
                                       (@Cash.L.topD ℝ q4 q79) rfl :) :); have q179 := (fun (q165 : Cash.L.D q8 4) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q8)
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) q15 (Cash.Proof.left1 _ _ _ _ _ q78 q28) _ _ 4 _ q165 (Cash.L.refute _ _ q177) q76 (@Cash.L.topD ℝ q4 q79) rfl :); have q181 := (fun
                                       (q164 : Cash.L.D q21 3) => Cash.L.orClash _ _ _ _ q31 (Cash.L.refute _ _ q179) (@Cash.L.negD ℝ _ q21 _ 3 q88 q164) :); have q182 := (@Cash.L.unpackD ℝ q4 q21 Cash.Proof.Kind.eq
                                       (Cash.L.refute _ _ q181) :); have q186 := (fun (q184 : Cash.L.D q37 4) => Cash.L.Product.conflict _ _ _ q39 1 _ _ (Cash.L.packD _ _ q61) (Cash.L.refute _ _ q177) q184 rfl :); have q188 := (fun
                                       (q183 : Cash.L.D q98 3) => Cash.L.orClash _ _ _ _ q104 (Cash.L.refute _ _ q186) (@Cash.L.negD ℝ _ q98 _ 3 q111 q183) :); have q189 := (@Cash.L.unpackD ℝ q4 q98 Cash.Proof.Kind.eq
                                       (Cash.L.refute _ _ q188) :); have q190 := (Cash.Proof.hadd _ _ _ _ _ q95 q189 (Cash.Proof.right1 _ _ _ _ _ q117 q118) :); have q191 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q190 q128
                                       (@Cash.Proof.both ℝ _ q97 _ _ _ _ _ _ q108 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q192 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q182 q191 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                       (@Cash.Proof.both ℝ _ _ q20 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q85 q115) q86 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q194 := (fun (q9 : Cash.L.D q10 1) =>
                                       Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                       (@Cash.Proof.azr ℝ _ q10)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ _ 4 q9 (@Cash.L.topD ℝ _ _) q163
                                       (Cash.L.packD _ Cash.Proof.Kind.eq q192) rfl :); have q197 := (fun (q195 : Cash.L.D q10 4) => Cash.L.Product.conflict _ _ _ q24 _ _ _ q195 (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q179) rfl :);
                                       have q198 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q194) (Cash.L.refute _ _ q197) :); have q200 := (fun (q6 : Cash.L.D q8 5) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                       (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ q198 (Cash.L.refute _ _ q64) q6 rfl :); have q204 := (fun (q202 : Cash.L.D q37 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                       (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q37) q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45) _ _ _ 4 (@Cash.L.topD ℝ q4 q10) q202 q163
                                       (Cash.L.packD _ Cash.Proof.Kind.eq q192) rfl :); have q205 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q204) (Cash.L.refute _ _ q186) :); have q207 := (fun (q201 : Cash.L.D q5 6) =>
                                       Cash.L.Product.conflict _ _ _ q39 1 _ _ (Cash.L.packD _ _ q61) q201 q205 rfl :);
                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.Proof.left0 ℝ _ _ _ q5 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 4 _ (Cash.L.refute _ _ q200) (Cash.L.refute _ _ q207) q76
                                          (@Cash.L.topD ℝ q4 q79) rfl :)
                                     exact Classical.byContradiction q209),by (set_option backward.isDefEq.respectTransparency false in
                                                                               rename_i qi1 qi2 qi3 _ _ _ qi4 qi5
                                                                               let q2 : ℝ := Nat.cast (Fintype.card N)
                                                                               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                               let q5 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                                                               let q6 := Cash.Proof.pre q2 1 q5
                                                                               let q7 := Cash.Proof.pre r.r 1 q6
                                                                               let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                               let q9 := Cash.Proof.pre r.r 1 q5
                                                                               let q10 := Cash.Proof.pre ε 1 q6
                                                                               let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                                               let q12 := Cash.Proof.pre ε 1 q5
                                                                               let q13 := Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps
                                                                               let q14 := Cash.Proof.pre q2 1 q13
                                                                               let q15 := Cash.Proof.node (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) (Cash.Proof.node (Cash.Proof.node q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12))
                                                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13)))
                                                                               have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q9) (@Eq.refl Bool true)
                                                                               have q17 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                                                               have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR r.r _ _ _ 1 q17) rfl
                                                                               let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                               let q20 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                               have q21 := Cash.Proof.mulL _ _ _ _ _ _ q16 q18 (@Cash.Proof.ajs ℝ q4 q19 q20)
                                                                               have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 q13) rfl
                                                                               have q23 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q13)
                                                                               have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                                               have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ _ _ _)
                                                                               have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q12) (@Eq.refl Bool true)
                                                                               have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR ε _ _ _ 1 q17) rfl
                                                                               let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                                               let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
                                                                               have q30 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.ajs ℝ q4 q28 q29)
                                                                               let q31 := Cash.Proof.node q29 q28
                                                                               let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                                                                               let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                                               let q34 := Cash.Proof.node q32 q33
                                                                               have q35 := Cash.Proof.mulR _ _ _ _ _ _ q30 q25 (@Cash.Proof.aj ℝ q4 q31 q34)
                                                                               have q36 := Cash.Proof.mulR _ _ _ _ _ _ q21 q35 (@Cash.Proof.aj ℝ _ _ _)
                                                                               let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                               let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                                               have q41 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q41
                                                                               have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q42 (@Cash.Proof.azl ℝ q4 q39)
                                                                               have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                 (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi5)
                                                                               have q46 := Cash.L.negD _ _ _ q41 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q45))
                                                                               have q48 := fun (q40 : q2 = 0) => have q44 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q2 0 q39 q43 q40 :); have q47 := (Cash.L.intersect _ 4 3
                                                                                 (Cash.L.packD _ _ q44) q46 :); (Cash.L.botD _ q47 :)
                                                                               have q50 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q50
                                                                               have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q51 (@Cash.Proof.ajs ℝ _ _ _)
                                                                               have q54 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q55 := Cash.Proof.both _ _ _ _ _ _ _ q50 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q59 := fun (q37 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q39) 1) => have q57 := (fun (q49 : 1 ≤ q2) =>
                                                                                 have q53 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 q49 :); have q56 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q53) (Cash.L.negD _ _ _ q55 q37) :);
                                                                                 (Cash.L.botD _ q56 :) :); (Or.elim (Cash.L.Rules.natGap (Fintype.card N)) q48 q57 :)
                                                                               have q60 := Cash.Proof.preL r.r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                                                               have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                                               let q62 := Cash.Proof.pre r.r 1 Cash.Proof.eps
                                                                               let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                                                                               have q64 := @Cash.Proof.normMul ℝ _ r.r (q2⁻¹) q63 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q19 (@Cash.Proof.normAtom ℝ q4 r.r) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q61
                                                                               have q65 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q5)
                                                                               have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                                                                               let q67 := Cash.Proof.pre ε 1 Cash.Proof.eps
                                                                               let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
                                                                               have q69 := @Cash.Proof.normMul ℝ _ ε (q2⁻¹) q68 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) q28 (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q66
                                                                               have q70 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r.r q2) q64) (Eq.trans (@Cash.Rules.div_rule ℝ q4 ε q2) q69)
                                                                                 (@Cash.Proof.aj ℝ q4 q19 q28)
                                                                               have q71 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.h y)) q71
                                                                               have q73 := Cash.Proof.normSub _ _ _ _ _ q70 q72 (@Cash.Proof.left1 ℝ _ q19 q28 q33 _ _ (@Cash.Proof.aj ℝ _ q28 q33) (@Cash.Proof.aj ℝ _ q19 _))
                                                                               have q74 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q73 (@Batch.Out.h F _ qi2 S P K _ α N x X _ _ y o)
                                                                               have q75 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q76 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q77 := @Cash.Proof.both ℝ _ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) q20 q19 Cash.Proof.z Cash.Proof.z Cash.Proof.z q75 q76 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q78 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q79 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q80 := @Cash.Proof.both ℝ _ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q29 q28 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q81 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 q82 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q84 := Cash.Proof.both _ _ _ _ _ _ _ q77 q83 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q86 := fun (q3 : Cash.L.D q15 2) => Cash.L.Product.conflict _ _ _ q36 _ 5 1 (Cash.L.refute _ _ q59) (Cash.L.packD _ _ q74) (Cash.L.negD _ _ _ q84 q3) rfl
                                                                               have q87 := @Cash.L.unpackD ℝ q4 q15 Cash.Proof.Kind.ge (Cash.L.refute _ _ q86)
                                                                               have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                                                                               have q89 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (Batch.h y)) q88
                                                                               have q90 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q91 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q92 := Cash.Proof.both _ _ _ _ _ _ _ q90 q91 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ ε q63 q68 _ (@Cash.Proof.normAtom ℝ q4 r.r) (@Cash.Proof.normAtom ℝ q4 ε)
                                                                                 (@Cash.Proof.ajs ℝ _ q63 q68)) q92
                                                                               let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                                                                               let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                                                               let q96 := Cash.Proof.node q32 q94
                                                                               have q97 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q32 q94) (@Cash.Proof.aj ℝ q4 q95 q96)
                                                                               have q99 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q100 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q101 := @Cash.Proof.cLeaf ℝ q4 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                               have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q103 := Cash.Proof.both _ _ _ _ _ _ _ q99 q102 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               have q104 := Cash.Proof.both _ _ _ _ _ _ _ q90 (@Cash.Proof.both ℝ _ _ q63 q32 q94 _ _ _ q81 q91 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                                                 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                               let q107 := Cash.Proof.node q94 q33
                                                                               have q108 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q33 q94) (@Cash.Proof.aj ℝ q4 q32 q107)
                                                                               let q109 := Cash.Proof.node q32 q107
                                                                               have q110 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q4 q28 q109)
                                                                               have q111 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q95 q19) (Cash.Proof.node q28 q109)
                                                                               have q112 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q19 q95) q110 q111
                                                                               let q115 := Cash.Proof.node (Cash.Proof.node q8 q95) (Cash.Proof.node q11 q94)
                                                                               have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q67) rfl
                                                                               have q117 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                                               have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q117 rfl
                                                                               let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                                                               have q120 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119 q68 q68 q29 (Cash.Proof.node q68 q29) q116 q118 (@Cash.Proof.aj ℝ q4 q68 q29)
                                                                               have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
                                                                               have q122 := Cash.Proof.preL r.r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
                                                                               have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
                                                                               have q124 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119 q63 q63 q20 (Cash.Proof.node q20 q63) q121 q123 (@Cash.Proof.ajs ℝ q4 q63 q20)
                                                                               have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q20 q68) (Cash.Proof.node q29 q63)
                                                                               have q126 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q68 q20) (@Cash.Proof.aj ℝ q4 q29 q63) q125
                                                                               have q128 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                                                               have q130 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q42 (@Cash.Proof.azl ℝ q4 q39)
                                                                               have q133 := fun (q129 : q2 = 0) => have q131 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q130 q129 :); have q132 := (@Cash.L.intersect ℝ _ q39 4 3
                                                                                 (@Cash.L.packD ℝ _ q39 Cash.Proof.Kind.eq q131) q46 :); (Cash.L.botD _ q132 :)
                                                                               have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119
                                                                               have q136 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                               have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                               have q138 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (q2⁻¹)) q137
                                                                               have q139 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (Cash.Proof.normNeg _ _ _ q138 q136) q135
                                                                               have q143 := fun (q127 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q119) 3) => have q142 := (fun (q134 : q2 * q2⁻¹ = 1) =>
                                                                                 have q140 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q139 q134 :); have q141 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q140) q127 :);
                                                                                 (Cash.L.botD _ q141 :) :); (Or.elim (And.right (And.right q128)) q133 q142 :)
                                                                               have q145 := fun (q114 : Cash.L.D q115 3) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q120 q124 q126) _ _ 3 (@Cash.L.topD ℝ _ _)
                                                                                 (Cash.L.refute _ _ q143) (@Cash.L.negD ℝ _ q115 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q8 q95 q20 q68 _ _ _ q75 q99
                                                                                 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q11 q94 q29 q63 _ _ _ q78 q101 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                                                 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q114) rfl
                                                                               have q146 := @Cash.L.unpackD ℝ q4 q115 Cash.Proof.Kind.eq (Cash.L.refute _ _ q145)
                                                                               have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) (@Eq.refl Bool true)
                                                                               have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q67) rfl
                                                                               have q149 := @Cash.Proof.mulL ℝ _ q8 q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q20 q68 (Cash.Proof.node q20 q68) q147 q148 (@Cash.Proof.aj ℝ q4 q20 q68)
                                                                               have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q10) (@Eq.refl Bool true)
                                                                               have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q62) rfl
                                                                               have q152 := @Cash.Proof.mulL ℝ _ q11 q94 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q29 q63 (Cash.Proof.node q29 q63) q150 q151 (@Cash.Proof.aj ℝ q4 q29 q63)
                                                                               have q153 := Cash.Proof.heqMul _ _ _ q146 (Cash.Proof.mulL _ _ _ _ _ _ q149 q152 q125)
                                                                               have q154 := Cash.Proof.left0 _ _ _ _ _ q101 (@Cash.Proof.azl ℝ q4 q33)
                                                                               have q155 := Cash.Proof.left1 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q4 q32 q33)
                                                                               have q156 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q28 q29) q155 (@Cash.Proof.aj ℝ q4 q31 q34)
                                                                               have q157 := @Cash.Proof.left0 ℝ _ q95 q19 q68 Cash.Proof.z q19 q99 (@Cash.Proof.azl ℝ q4 q19)
                                                                               have q158 := @Cash.Proof.right1 ℝ _ q20 q68 (Cash.Proof.node q95 q19) q19 (Cash.Proof.node q20 q19) q157 (@Cash.Proof.aj ℝ q4 q20 q19)
                                                                               have q159 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q20 q19) (Cash.Proof.node q31 q34)
                                                                               have q162 := fun (q1 : ¬q2 * Batch.h y ≤ r.r + ε) => have q98 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q89 q93 q97)
                                                                                 (Cash.Proof.negLE _ _ _ q1) :); have q105 := (Cash.L.negD _ _ 2 q104 (Cash.L.negD _ _ 1 q103 (Cash.L.packD _ _ q98)) :); have q106 := (@Cash.L.unpackD ℝ q4
                                                                                 (Cash.Proof.node q95 q96) Cash.Proof.Kind.gt q105 :); have q113 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.L.unpackD ℝ _ _ _ (Cash.L.packD _ _ q74)) q106 q112 :);
                                                                                 have q160 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q113 q153 (Cash.Proof.both _ _ _ _ _ _ _ q158 q156 q159) :);
                                                                                 have q161 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87 q160 q84 :); (Cash.Proof.hfalse q161 :)
                                                                               exact Classical.byContradiction q162)⟩

theorem harvest [Harvest P] (h : Mark ι b m x X) (r : Reveal x X) :
    ((m : ℝ) * b.mu / dimℚ K) * x.H X ≤ r.r := by
  apply le_of_forall_pos_le_add
  intro ε p
  obtain ⟨y,o⟩ := r.out (ε / lanes N) (by positivity)
  have e := (o.tagged h).harvest
  rw [Batch.excess,o.e,mul_div_assoc'] at e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _ qi5 qi6 _
   have q2 := @NumberField.to_charZero _ _ qi4
   let q3 : ℝ := Nat.cast (finrank ℚ K)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 : ℝ := Nat.cast (Fintype.card N)
   let q6 := Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps
   have q7 := Cash.Proof.preL r.r _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 r.r) (@Cash.Proof.normAtom ℝ q4 (q5⁻¹)) q8
   have q10 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.normAtom ℝ q4 (q5⁻¹)) q11
   have q13 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 r.r q5) q9) (Eq.trans (@Cash.Rules.div_rule ℝ q4 ε q5) q12) (@Cash.Proof.ajs ℝ _ _ _)
   have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.h y)) q14
   have q16 := Cash.Proof.normSub _ _ _ _ _ q13 q15 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (@Batch.Out.h F _ qi2 S P K _ α N x X _ _ y o)
   let q19 := Cash.Proof.pre ε 1 q6
   let q20 := Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 (Cash.Proof.pre q3⁻¹ 1 (Cash.Proof.pre (Desk.H x X) 1 q6)))
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   let q22 := Cash.Proof.pre r.r 1 q6
   have q23 := Cash.Proof.preL (Desk.H x X) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q6)
   have q24 := Cash.Proof.preL (Band.mu b) _ _ _ 1 (Cash.Proof.preL (q3⁻¹) _ _ _ 1 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q24) rfl
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q10 rfl
   have q27 := Cash.Proof.mulL _ _ _ _ _ _ q25 q26 (@Cash.Proof.ajs ℝ _ _ _)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
   have q29 := Cash.Proof.mulL _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj ℝ _ _ _)
   have q30 := @Cash.Rules.div_rule ℝ q4 (Nat.cast m * Band.mu b) q3
   have q31 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Band.mu b) 1 Cash.Proof.eps)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q31) rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast m)) (@Cash.Proof.normAtom ℝ q4 (Band.mu b)) q32
   have q34 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
   have q35 := Cash.Proof.preL (Nat.cast m) _ _ _ 1 (Cash.Proof.preL (Band.mu b) _ _ _ 1 q34)
   have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
   have q37 := Cash.Proof.normMul _ _ _ _ _ q33 (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q36
   have q38 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps)
   have q39 := Cash.Proof.preL (Band.mu b) _ _ _ 1 (Cash.Proof.preL (q3⁻¹) _ _ _ 1 q38)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast m) _ _ _ 1 q39) rfl
   have q41 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans q30 q37) (@Cash.Proof.normAtom ℝ q4 (Desk.H x X)) q40
   have q42 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre r.r 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ _ ε _ _ _ (@Cash.Proof.normAtom ℝ q4 r.r) (@Cash.Proof.normAtom ℝ q4 ε) (@Cash.Proof.ajs ℝ _ _ _)) q44
   have q46 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 (Cash.Proof.pre q3⁻¹ 1 (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q47 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast m) 1 (Cash.Proof.pre (Band.mu b) 1 (Cash.Proof.pre q3⁻¹ 1 (Cash.Proof.pre (Desk.H x X) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 1, 0⟩
     (Cash.Proof.pre ε 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre r.r 1 Cash.Proof.eps))
   have q48 := Cash.Proof.normSub _ _ _ _ _ q41 q45 (Cash.Proof.right0 _ _ _ _ _ q46 q47)
   have q51 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q5))
   have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q57
   have q59 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps))
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q58 q59
   have q62 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi6)
   have q64 := fun (q56 : q5 ≤ 0) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q60 q56 :); have q63 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q61) (Cash.L.negD _ _ 1 q57 (Cash.L.packD _ _ q62)) :); (Cash.L.botD _ q63 :)
   have q65 := fun (q50 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) 6) => have q55 := (fun (q52 : 0 < q5⁻¹) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (q5⁻¹))
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q52 :); have q54 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q53) q50 :); (Cash.L.botD _ q54 :) :);
     (Or.elim (And.left q51) q55 q64 :)
   have q66 := @Cash.Proof.cLeaf ℝ q4 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.cLeaf ℝ q4 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q68 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q70 := Cash.Proof.both _ _ _ _ _ _ _ q69 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q74 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps)) q21
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.h y)) (@Cash.Proof.normNeg ℝ _ _ _ q21 (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ q5) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q4
     (q5⁻¹)) q25)) (@Cash.Proof.cLeaf ℝ _ q20 _ _ (@Eq.refl Bool true))) q74
   have q76 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q77 := Cash.Proof.normSub _ _ _ _ _ q75 q76 (@Cash.Proof.azr ℝ _ _)
   have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 e
   have q79 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ q21 _ _ _ _ _ _ q68 q14 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q78)
   have q80 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q81 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q83 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q21 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.h y) 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ 6 q82 q79)
   have q86 := fun (q1 : ¬Nat.cast m * Band.mu b / q3 * Desk.H x X ≤ r.r + ε) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q72 := (fun (q18 : Cash.L.D (Cash.Proof.node
     (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q21) (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)) 5) => Cash.L.Product.conflict _ _ _ q29 1 _ 6 (Cash.L.packD _ _ q49) (Cash.L.refute _ _ q65) (Cash.L.negD _ _ _ q70 q18) rfl :);
     have q73 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q70
     (Cash.L.refute _ _ q72)) :); have q84 := (Cash.Proof.hadd _ _ _ _ _ q73 q83 (@Cash.Proof.both ℝ _ _ _ q21 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q21 _ _ q80 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q17)) q84 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q67 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q66 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q85 :)
   exact Classical.byContradiction q86)

end Mark

namespace Sealed

variable {x : Batch P K} (h : Sealed ι b m w x)
include h

theorem marked : Mark ι b m x.desk x.signal := h.1
theorem cubic : Cubic w x.signal := h.2
theorem tagged : x.Tagged ι b m := h.1
theorem cube : x.Cube w := h.2

theorem narrow {c : Band} (sub : c ⊆ b) : Sealed ι c m w x :=
  ⟨h.marked.narrow sub,h.2⟩

theorem mono (le : w ≤ v) : Sealed ι b m v x :=
  ⟨h.1,h.cubic.mono le⟩

theorem copy [Spectrum.WAPI] [IsGalois ℚ K] {y} (c : x.Copy y) : Sealed ι b m w y :=
  ⟨c.tagged h.1,c.cube h.2⟩

theorem harvest [Laws P] [Harvest P] [IsGalois ℚ K] :
    0 ≤ x.excess b m := h.tagged.harvest

end Sealed


omit [NumberField K] in
theorem lane_e (x : Batch P K) : lanes x.I * x.e = x.desk.e :=
  mul_div_cancel₀ _ x.N_pos.ne'

omit [NumberField K] in
theorem lane_h (x : Batch P K) : lanes x.I * x.h = x.desk.ht :=
  mul_div_cancel₀ _ x.N_pos.ne'

theorem lane_excess (x : Batch P K) :
    lanes x.I * x.excess b m = x.desk.ht - ((m : ℝ) * b.mu / dimℚ K) * x.desk.e := by
  rw [Batch.excess,mul_sub,lane_h,mul_left_comm,lane_e]

theorem copy_excess {x y : Batch P K} (c : x.Copy y) : y.excess b m ≤ x.excess b m := by
  rw [Batch.excess,Batch.excess,c.e]
  exact sub_le_sub c.h le_rfl

variable [Fintype N] [Nonempty N]

omit [NumberField K] in
theorem lanes_e (x : Batch.On P K N) : lanes N * x.batch.e = x.desk.e := lane_e x.batch
omit [NumberField K] in
theorem lanes_h (x : Batch.On P K N) : lanes N * x.batch.h = x.desk.ht := lane_h x.batch

theorem lanes_excess (x : Batch.On P K N) :
    lanes N * x.batch.excess b m = x.desk.ht - ((m : ℝ) * b.mu / dimℚ K) * x.desk.e :=
  lane_excess x.batch

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
