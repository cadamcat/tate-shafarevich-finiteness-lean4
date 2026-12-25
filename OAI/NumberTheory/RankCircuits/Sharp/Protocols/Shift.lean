-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Cashbox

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

variable [Laws P]

theorem H_determine (x : Desk P α) (X : α → A) {R : α → B} (gone : x.Vanish R)
    (recover : ∀ a b, X a = X b → R a = R b → a = b) :
    x.H X = x.e := by
  have inj : Function.Injective (fun a => (X a, R a)) :=
    fun _ _ h => recover _ _ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  refine le_antisymm (x.H_le_e X) ?_
  rw [←x.H_inj inj]
  calc
    _ ≤ x.H X + x.H R := x.ctx.ent_pair_le X R
    _ = _ := by rw [gone.H_zero,add_zero]

namespace Sealed

variable [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P]
variable {ι : K →+* F} {b : Band} {m n : ℕ} {w v : ℝ}

set_option maxHeartbeats 4000000 in
/-- One downshift of a batched input. -/
private theorem move {k : ℕ} [NeZero k] [Fintype N] [Nonempty N]
    {x : Batch.On P K (N × Fin k)}
    (h : Sealed ι b m w x.batch) (big : 4 * HR.rad K ≤ exp w)
    (p : 2 ≤ n) (size : exp w / (n-1) + 2 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, Sealed ι b m v y ∧ y.excess b m ≤ x.batch.excess b m ∧
      x.batch.e ≤ y.e + dimℚ K * (log n + (w+1)/k) := by
  let f (i : N) a j := x.signal a (i,j)
  let R a i := Cashbox.roll n (f i a) k
  let Y a (ij : N × Fin k) := Cashbox.digit n (f ij.1 a) ij.2

  have width i a j : Encoder.Cube w (f i a j) := h.cubic _ _
  have tagged i : Mark ι b m x.desk (f i) := fun j => h.marked (i,j)
  have mR : Mark ι b m x.desk R := fun i => Cashbox.tag_roll (tagged i) n k
  have cR : Cubic (w + k * log n) R := fun a i => Cashbox.last p (width i a)
  let r := x.desk.reveal R
  have income : r.k.H Y = x.desk.e - x.desk.H R := by
    rw [←r.kernel.e]
    apply H_determine _ _ r.kernel.vanish
    intro a b ab cd
    apply x.inj
    funext ⟨i,j⟩
    exact congrFun (Cashbox.decode (f := f i a) (g := f i b) (congrFun cd i)
      (fun l => congrFun ab (i,l))) j
  have mY : Mark ι b m r.k Y := fun ⟨i,j⟩ =>
    Cashbox.tag_digit ((tagged i).holds r.holds)
      (r.kernel.vanish.comp (fun z => z i)) j
  have cY : Cubic v Y := fun _ _ => Cashbox.smaller p (width _ _) size _
  obtain ⟨y,yok,e,c⟩ := mY.image cY
  rw [income] at e
  refine ⟨y,yok,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (lane_pos (N × Fin k))
    rw [lanes_excess,Batch.excess,mul_sub,mul_left_comm (lanes (N × Fin k)) (_ / _),e]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7 qi8 _ qi9 qi10
     have q2 := @NumberField.to_charZero _ _ qi4
     let q3 := Nat.cast m * Band.mu b / Nat.cast (finrank ℚ K)
     have q4 := @Reveal.kernel _ _ qi2 S P x.α (N → 𝓞 K) x.desk R r
     have q5 := @Kernel.ht' _ _ qi2 _ _ _ _ (@Laws.toGrading _ _ qi2 _ _ qi5) _ _ _ _ q4
     have q8 := @Mark.harvest _ _ qi2 _ _ _ _ _ qi4 _ _ _ _ _ _ qi7 qi6 qi5 _ qi10 qi8 mR r
     have q9 := @Laws.toGrading _ _ qi2 _ _ qi5
     have q12 := fun (q1 : ¬Nat.cast (Fintype.card (N × Fin k)) * Batch.h y - q3 * (Desk.e x.desk - Desk.H x.desk R) ≤ Desk.ht x.desk - q3 * Desk.e x.desk) => have q6 : ((Desk.ht r.k + r.r) : ℝ) ≤ (Desk.ht x.desk) := (q5 :);
       have q7 : ((Desk.ht x.desk - q3 * Desk.e x.desk) : ℝ) < (Nat.cast (Fintype.card (N × Fin k)) * Batch.h y - q3 * (Desk.e x.desk - Desk.H x.desk R)) := ((not_le.mp q1) :);
       have q10 : ((q3 * Desk.H x.desk R) : ℝ) ≤ ((Desk.reveal x.desk R).r) := (q8 :); (lt_irrefl _ (by linear_combination c + q6 + q7 + q10 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q12)

  · apply le_of_mul_le_mul_left _ (lane_pos (N × Fin k))
    rw [lanes_e,mul_add,e,sub_add_eq_add_sub,le_sub_iff_add_le,add_le_add_iff_left,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_assoc,mul_left_comm (k : ℝ)]
    have hw : 4 * HR.rad K ≤ exp (w + k * log n) := by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 _ _ _ _ _ _ _
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                        let q3 := log (Nat.cast n)
                                                        let q4 := rexp (w + Nat.cast k * q3)
                                                        let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let q7 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                        let q8 := Cash.Proof.leaf ⟨4, 0, 0⟩ q7
                                                        let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                        let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                        let q11 := log q4
                                                        let q12 := Cash.Proof.pre q11 1 Cash.Proof.eps
                                                        let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                                        let q14 := Cash.Proof.node q10 q13
                                                        have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                        let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                        have q17 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q15 (@Cash.L.topD ℝ q6 q16)
                                                        have q18 := And.left (Cash.L.Rules.exp (w + Nat.cast k * q3))
                                                        have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q18
                                                        have q20 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q7) rfl
                                                        have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 4) (@Cash.Proof.normAtom ℝ q6 (HR.rad K)) q20
                                                        let q22 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                        have q23 := @Cash.Proof.cLeaf ℝ q6 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q23
                                                        let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
                                                        have q26 := Cash.Proof.normSub _ _ _ _ _ q21 q24 (@Cash.Proof.aj ℝ q6 q8 q25)
                                                        have q28 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) rfl
                                                        have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q6 q22) (@Eq.refl Bool true)
                                                        let q30 := Cash.Proof.leaf ⟨0, 1, 3⟩ q22
                                                        have q31 := Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@Cash.Proof.aj ℝ q6 q16 q30)
                                                        have q33 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q22) rfl
                                                        have q34 := @Cash.Proof.mulL ℝ _ q16 q30 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) q8 q25 (Cash.Proof.node q8 q25) q15 q33 (@Cash.Proof.aj ℝ q6 q8 q25)
                                                        let q39 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                        have q40 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q39)
                                                        have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                        have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q6 q3) q41
                                                        have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 w) q42 (@Cash.Proof.ajs ℝ _ _ _)
                                                        have q44 := @Cash.Proof.cLeaf ℝ q6 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                        have q46 := @Cash.Proof.normNeg ℝ _ q11 q45 q13 (@Cash.Proof.normAtom ℝ q6 q11) q44
                                                        let q47 := Cash.Proof.pre (Nat.cast k) 1 q39
                                                        let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                        let q49 := Cash.Proof.pre w 1 Cash.Proof.eps
                                                        have q50 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q48 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49)) q13
                                                        have q51 := And.right (Cash.L.Rules.exp (w + Nat.cast k * q3))
                                                        have q52 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q46 q50) q51
                                                        have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q12) (@Eq.refl Bool true)
                                                        have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q47) (@Eq.refl Bool true)
                                                        have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q49) rfl
                                                        let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q47
                                                        have q57 := @Cash.Proof.aj ℝ q6 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
                                                        have q58 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)) q45
                                                        have q59 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q54 q55 q57) q53 q58
                                                        have q60 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q52)) q59
                                                        let q61 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                        have q62 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log (rexp w))) q62
                                                        have q64 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q49) (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)
                                                        have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 w) q63 q64
                                                        have q66 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q65 (And.right (Cash.L.Rules.exp w))
                                                        have q67 := Cash.Proof.hadd _ _ _ _ _ q60 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q66)) (@Cash.Proof.both ℝ _ _ q45 _ _ q56 _ _ (@Cash.Proof.left1 ℝ _ q56 _ _ _ q56
                                                          (@Cash.Proof.cLeaf ℝ _ q49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q56)) (@Cash.Proof.ajs ℝ _ q45 _) (@Cash.Proof.aj ℝ _ q56 _))
                                                        let q69 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                                        have q70 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q71 := Cash.Proof.left0 _ _ _ _ _ q70 (@Cash.Proof.azl ℝ q6 q8)
                                                        have q73 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q74 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q6 q16)
                                                        have q75 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                        have q76 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q77 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q78 := Cash.Proof.both _ _ _ _ _ _ _ q76 q77 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q79 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q80 := Cash.Proof.both _ _ _ _ _ _ _ q73 q79 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q81 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q16 _ _ (@Cash.Proof.normAtom ℝ q6 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                          (@Cash.Proof.normOne ℝ _) q76) (@Cash.Proof.ajs ℝ _ q16 _)) (@HR.one_le_rad _ _ qi2)
                                                        have q82 := Cash.L.negD _ _ 6 q78 (Cash.L.negD _ _ 5 q80 (Cash.L.packD _ _ q81))
                                                        have q84 := fun (q72 : Cash.L.D q16 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q16) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q74
                                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q72 q75 q82 (@Cash.L.topD ℝ _ _) rfl
                                                        have q85 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q15 (Cash.L.refute _ _ q84)
                                                        have q86 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69)
                                                        have q87 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q88 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                        have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q90 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                        have q91 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) (Cash.Proof.leaf ⟨0, 4, 0⟩ q7)
                                                        have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) (Cash.Proof.normNeg _ _ _ q21 q90) q91
                                                        have q93 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q92 big
                                                        have q94 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp w)) (@Cash.Proof.normAtom ℝ q6 (log (rexp w)))
                                                        have q95 := @Cash.Proof.cLeaf ℝ q6 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q96 := Cash.Proof.left1 _ _ _ _ _ q95 (@Cash.Proof.azr ℝ q6 q10)
                                                        have q98 := fun (q68 : Cash.L.D (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                          (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q94 q71 q96 _ _ 6 _ q85 q86 (Cash.L.negD _ _ 5 q89 (Cash.L.packD _ _ q93)) q68 (@Eq.refl Bool true)
                                                        have q99 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q100 := Cash.Proof.both _ _ _ _ _ _ _ q99 q95 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q101 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) (Cash.Proof.leaf ⟨1, 0, 0⟩ q61)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q100 (Cash.L.refute _ _ q98))
                                                        have q103 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q104 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                                        have q105 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast k)) q103 q104
                                                        have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 (@Cash.Rules.natNonneg ℝ q6 k)
                                                        let q108 : ℝ := Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps
                                                        let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q108
                                                        have q110 := Cash.Proof.left0 _ _ _ _ _ q73 (@Cash.Proof.azl ℝ q6 q109)
                                                        have q111 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q112 := Cash.Proof.both _ _ _ _ _ _ _ q76 q111 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q115 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q116 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q115
                                                        have q117 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)
                                                        have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q116 q117
                                                        have q121 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                        have q122 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have q123 := Cash.Proof.left0 _ _ _ _ _ q122 (@Cash.Proof.azl ℝ q6 q109)
                                                        have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                        have q125 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q124 q75
                                                        have q126 := @Cash.Proof.cLeaf ℝ q6 q108 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                        have q127 := Cash.Proof.both _ _ _ _ _ _ _ q76 q126 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q128 := Cash.Proof.both _ _ _ _ _ _ _ q122 q115 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q129 := @Cash.Proof.sendCmp ℝ q6 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
                                                        have q130 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have q131 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 2) q130
                                                        have q132 := @Cash.Proof.ajs ℝ q6 q109 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                        have q133 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) q131 q132
                                                        have q134 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q133 q129)
                                                        have q135 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                        have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q108) rfl
                                                        have q137 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ q108)
                                                        have q138 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q135 q136 q137) (Cash.L.negD _ _ 5 q128 q134)
                                                        have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                        have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q108) rfl
                                                        have q141 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q109
                                                        have q142 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141) (Cash.L.negD _ _ _ q127 q138)
                                                        have q143 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q6 q3)
                                                        have q144 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q145 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q39)
                                                        have q146 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q147 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q148 := Cash.Proof.both _ _ _ _ _ _ _ q146 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                        have q149 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                          ⟨0, 1, 0⟩ q39))
                                                        have q151 := fun (q120 : Cash.L.D q109 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q143 q121 q123 (Cash.Proof.left0 _ _ _ _ _ q144 q145) _ _ _ 7 q120 q125 q142
                                                          (Cash.L.negD _ _ _ q148 q149) (@Eq.refl Bool true)
                                                        have q152 := @Cash.L.weaken ℝ _ q109 1 3 rfl (Cash.L.refute _ _ q151)
                                                        have q154 := fun (q114 : @Eq ℝ (Nat.cast n) 0) => have q119 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q118 q114 :); have q153 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q119)
                                                          (Cash.L.negD _ _ _ q115 q152) :); (Cash.L.botD _ q153 :)
                                                        have q159 := fun (q113 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q108)) 1) => have q158 := (fun (q155 : @LE.le ℝ _ 1
                                                          (Nat.cast n)) => have q156 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q109 _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast n))
                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q76) (@Cash.Proof.ajs ℝ _ q109 _)) q155 :); have q157 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q156)
                                                          (@Cash.L.negD ℝ _ _ _ 1 q112 q113) :); (Cash.L.botD _ q157 :) :); (Or.elim (Cash.L.Rules.natGap n) q154 q158 :)
                                                        have q161 := fun (q107 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q39) 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                          (@Cash.Proof.normAtom ℝ q6 q3)) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q110 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ (@Cash.L.topD ℝ q6 q109) q75 (Cash.L.negD _ _ _ q112
                                                          (Cash.L.refute _ _ q159)) q107 rfl
                                                        have q163 := fun (q102 : Cash.L.D q48 2) => Cash.L.Product.conflict _ _ _ q41 5 _ _ (Cash.L.packD _ _ q106) (Cash.L.refute _ _ q161) q102 rfl
                                                        have q164 := @Cash.L.unpackD ℝ q6 q48 Cash.Proof.Kind.ge (Cash.L.refute _ _ q163)
                                                        have q165 := Cash.Proof.hadd _ _ _ _ _ q101 q164 (@Cash.Proof.left0 ℝ _ _ _ q48 _ _ (@Cash.Proof.ajs ℝ _ _ q48) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q166 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q67 q165 (@Cash.Proof.both ℝ _ q56 _ _ _ _ q45 _ (@Cash.Proof.right0 ℝ _ q48 _ q56 _ _
                                                          (@Cash.Proof.cLeaf ℝ _ q47 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left0 ℝ _ _ q45 _ _ q45 q95 (@Cash.Proof.azl ℝ _ q45)) (@Cash.Proof.aj ℝ _ _ q45))
                                                        have q168 := fun (q1 : ¬4 * HR.rad K ≤ q4) => have q27 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (Cash.Proof.negLE _ _ _ q1) :); have q32 := (Cash.L.posScaleD _ _ _ 1
                                                          (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 3⟩) rfl) q31 (Cash.L.packD _ _ q27) :); have q35 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) q34 q32 :); have q37 := (fun
                                                          (q5 : Cash.L.D q14 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkGiven ℝ _ _ q4 _ _ (@Cash.Proof.normAtom ℝ _ q4)
                                                          (@Cash.Proof.normAtom ℝ _ q11)) (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q10 q13 _ _ q10
                                                          (@Cash.Proof.cLeaf ℝ _ q12 _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) _ 1 _ _ q17 (Cash.L.packD _ _ q19) q35 q5 rfl :); have q38 := (@Cash.L.unpackD ℝ q6 q14 Cash.Proof.Kind.gt
                                                          (Cash.L.refute _ _ q37) :); have q167 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q38 q166 (@Cash.Proof.both ℝ _ q10 q13 _ q45 _ _ _ q99 (@Cash.Proof.cLeaf ℝ _ q12 _ _
                                                          (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q167 :)
                                                        exact Classical.byContradiction q168)
    refine (cR.cap x.desk hw).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _ _ qi3 _ _
     let q2 := log (Nat.cast n)
     let q3 := w + Nat.cast k * q2
     let q4 := rdLog K
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q7 := rexp q3
     let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q10 := q7⁻¹
     let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
     let q12 := Cash.Proof.pre (HR.rad K) 1 q11
     let q13 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 4, 0⟩ q12)
     have q14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl)
     let q16 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
     let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q18 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     let q19 := Cash.Proof.leaf ⟨4, 0, 0⟩ q18
     let q20 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
     let q22 := Cash.Proof.node q17 q21
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q26 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q27 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.azl ℝ q9 q25)
     have q28 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q31 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q26 q31 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q25 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q28) (@Cash.Proof.ajs ℝ _ q25 _))
       (@HR.one_le_rad _ _ qi2)
     have q34 := Cash.L.negD _ _ 6 q30 (Cash.L.negD _ _ 5 q32 (Cash.L.packD _ _ q33))
     have q36 := fun (q24 : Cash.L.D q25 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q25) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q27 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q24 q14 q34
       (@Cash.L.topD ℝ _ _) rfl
     have q37 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q23 (Cash.L.refute _ _ q36)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q18) rfl
     have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 4) (@Cash.Proof.normAtom ℝ q9 (HR.rad K)) q38
     have q40 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.ajs ℝ _ _ _)
     have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 hw
     have q43 := @Cash.Proof.cLeaf ℝ q9 q18 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     let q44 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q45 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := Cash.Proof.both _ _ _ _ _ _ _ q43 q45 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q18) rfl
     have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q9 q44) (@Eq.refl Bool true)
     have q49 := @Cash.Proof.aj ℝ q9 q25 (Cash.Proof.leaf ⟨0, 1, 3⟩ q44)
     have q50 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q47 q48 q49) (Cash.L.negD _ _ 5 q46 (Cash.L.packD _ _ q42))
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q44) rfl
     let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q53 := Cash.Proof.mulL _ _ _ _ _ _ q23 q51 (@Cash.Proof.aj ℝ q9 q19 q52)
     have q54 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q53 q50
     have q55 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ _ _)
     have q56 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     have q58 := @Cash.Proof.left1 ℝ _ q19 q52 q57 Cash.Proof.z q19 q56 (@Cash.Proof.azr ℝ q9 q19)
     have q59 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     have q61 := Cash.Proof.left0 _ _ _ _ _ q59 (@Cash.Proof.azl ℝ q9 q60)
     have q62 := @Cash.Proof.cLeaf ℝ q9 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q63 := @Cash.Proof.cLeaf ℝ q9 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     have q65 := @Cash.Proof.both ℝ _ q17 q21 q64 q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q62 q63 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q67 := fun (q15 : Cash.L.D q22 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q19) q55 q58 q61 _ _ _ 1 q37 (@Cash.L.topD ℝ q9 q57) q54 (Cash.L.negD _ _ _ q65 q15) (@Eq.refl Bool true)
     have q68 := @Cash.L.unpackD ℝ q9 q22 Cash.Proof.Kind.ge (Cash.L.refute _ _ q67)
     let q70 := Cash.Proof.leaf ⟨4, 0, 0⟩ q12
     let q71 := Cash.Proof.pre (Cash.L.Lg q70) 1 Cash.Proof.eps
     let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     let q73 := Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps
     let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
     let q75 := Cash.Proof.node (Cash.Proof.node q60 q72) q74
     have q76 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q11)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q76 rfl
     have q78 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 q57 _ (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ q9 q7) (@Cash.Proof.normAtom ℝ _ q10)) (@Cash.Proof.normAtom ℝ _ _)
     have q79 := @Cash.Proof.cLeaf ℝ q9 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q71
     have q81 := Cash.Proof.left0 _ _ _ _ _ q63 (@Cash.Proof.azl ℝ q9 q80)
     have q82 := Cash.Proof.both _ _ _ _ _ _ _ q81 q79 (@Cash.Proof.azr ℝ q9 q80)
     have q83 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q19) q78 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q70) q77 (@Cash.Proof.aj ℝ q9 q60 q74) q82
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q12) rfl
     let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
     have q89 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 q7))
     have q95 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q45
     have q96 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q95 (@Cash.Proof.azl ℝ q9 q52)
     have q98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q7) q98 (@Cash.Proof.azr ℝ q9 q57)
     have q100 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (And.left (Cash.L.Rules.exp q3))
     have q102 := fun (q94 : q7 ≤ 0) => have q97 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 q94 :); have q101 := (Cash.L.intersect _ 5 2 (@Cash.L.packD ℝ _ q52 Cash.Proof.Kind.ge q97) (Cash.L.negD _ _ 1 q45
       (Cash.L.packD _ _ q100)) :); (Cash.L.botD _ q101 :)
     have q103 := fun (q88 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) 6) => have q93 := (fun (q90 : 0 < q10) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q10 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q10)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q90 :); have q92 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q91) q88 :); (Cash.L.botD _ q92 :) :);
       (Or.elim (And.left q89) q93 q102 :)
     have q105 := fun (q85 : Cash.L.D q86 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q36) (Cash.L.refute _ _ q103) q85 rfl
     have q106 := @Cash.L.weaken ℝ _ q86 1 3 rfl (Cash.L.refute _ _ q105)
     have q107 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q84 q106
     have q108 := @Cash.Proof.cLeaf ℝ q9 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q109 := @Cash.Proof.cLeaf ℝ q9 q71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q110 := @Cash.Proof.both ℝ _ q60 q72 q21 q80 Cash.Proof.z Cash.Proof.z Cash.Proof.z q108 q109 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q111 := @Cash.Proof.cLeaf ℝ q9 q73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q112 := @Cash.Proof.both ℝ _ (Cash.Proof.node q60 q72) q74 (Cash.Proof.node q21 q80) (Cash.Proof.leaf ⟨0, 1, 0⟩ q73) Cash.Proof.z Cash.Proof.z Cash.Proof.z q110 q111 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q114 := fun (q69 : Cash.L.D q75 3) => Cash.L.orClash _ _ _ _ q83 q107 (Cash.L.negD _ _ _ q112 q69)
     have q115 := @Cash.L.unpackD ℝ q9 q75 Cash.Proof.Kind.eq (Cash.L.refute _ _ q114)
     have q116 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q64 _ _ (@Cash.Proof.normNeg ℝ _ _ q17 q64 (@Cash.Proof.normAtom ℝ _ _) q62) (@Cash.Proof.normNeg ℝ _ _ q74 _ (@Cash.Proof.normAtom ℝ _ _) q111)
       (@Cash.Proof.aj ℝ _ q64 _)) (And.right (And.right (Cash.L.Rules.inv q7)))
     have q117 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q64 _ q17 q74 _ _ _ q59 q79 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (Cash.L.packD _ _ q116)
     have q118 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q17 q74) Cash.Proof.Kind.eq q117
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q16) (@Eq.refl Bool true)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q73) (@Eq.refl Bool true)
     have q121 := @Cash.Proof.aj ℝ q9 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q73)
     have q122 := Cash.Proof.heqMul _ _ _ q118 (Cash.Proof.mulL _ _ _ _ _ _ q119 q120 q121)
     have q123 := Cash.Proof.hadd _ _ _ _ _ q115 q122 (@Cash.Proof.right1 ℝ _ q64 _ q75 _ _ (@Cash.Proof.left1 ℝ _ _ q74 _ _ _ q111 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q64 _))
     have q124 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q68 q123 (@Cash.Proof.both ℝ _ q17 q21 q64 _ _ q72 q72 q62 (@Cash.Proof.right0 ℝ _ q60 q72 q21 _ q72 q63 (@Cash.Proof.azl ℝ _ q72)) (@Cash.Proof.azl ℝ _ q72))
     have q125 := Cash.L.negD _ _ 5 q109 (Cash.L.packD _ Cash.Proof.Kind.ge q124)
     have q126 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q70 q26 (@Cash.Proof.azl ℝ q9 q70)
     have q127 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) q84 (@Cash.L.topD ℝ q9 q86)
     have q128 := @Cash.Proof.cLeaf ℝ q9 q12 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q129 := Cash.Proof.both _ _ _ _ _ _ _ q28 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q131 := fun (q8 : Cash.L.D q13 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q70) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q126 (@Cash.Proof.azr ℝ q9 q80) _ 1 1 6 q127 q14
       (Cash.L.negD _ _ _ q129 q8) q125 (@Eq.refl Bool true)
     have q132 := @Cash.L.unpackD ℝ q9 q13 Cash.Proof.Kind.ge (Cash.L.refute _ _ q131)
     have q133 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast k) _ _ _ 1 q133) rfl
     have q135 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q9 q2) q134
     have q136 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 w) q135 (@Cash.Proof.aj ℝ _ _ _)
     have q137 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q138 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q9 2) q137
     let q139 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q9 q139) rfl
     have q141 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q138 q140
     have q142 := @Cash.Proof.cLeaf ℝ q9 q139 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q143 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q9 q4 2) q141) q142
     have q144 := Cash.Proof.normSub _ _ _ _ _ q136 q143 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q145 := Cash.Proof.normAdd _ _ _ _ _ q144 (@Eq.trans ℝ _ _ q70 (@Cash.Rules.div_rule ℝ _ _ q7) (@Cash.Proof.normMul ℝ _ _ q10 q19 _ q70 q39 (@Cash.Proof.normAtom ℝ _ q10) q77)) (@Cash.Proof.left1 ℝ _ _ _ q70 _ _
       (@Cash.Proof.left1 ℝ _ _ _ q70 _ _ (@Cash.Proof.aj ℝ _ _ q70) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q146 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q146) rfl
     have q148 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q146)
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q148 rfl
     have q150 := Cash.Proof.mulL _ _ _ _ _ _ q147 q149 (@Cash.Proof.ajs ℝ _ _ _)
     have q151 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q9 w) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q9 ((Nat.cast k)⁻¹)) q150
     have q152 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (w + 1) (Nat.cast k)) q151
     have q153 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q152 (@Cash.Proof.aj ℝ _ _ _)
     have q154 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 (Cash.Proof.pre w 1 q146))
     have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q154 rfl
     have q156 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q146)
     have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
     let q158 := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre w 1 q146)
     let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q158
     let q160 := Cash.Proof.pre (Nat.cast k) 1 q146
     let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
     have q162 := Cash.Proof.mulR _ _ _ _ _ _ q155 q157 (@Cash.Proof.aj ℝ q9 q159 q161)
     have q163 := Cash.Proof.mulR _ _ _ _ _ _ q134 q162 (@Cash.Proof.ajs ℝ _ _ _)
     have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) q153 q163
     have q165 := @Cash.Proof.cLeaf ℝ q9 q158 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q166 := @Cash.Proof.cLeaf ℝ q9 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q158
     let q168 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
     have q169 := @Cash.Proof.both ℝ _ q159 q161 q167 q168 Cash.Proof.z Cash.Proof.z Cash.Proof.z q165 q166 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q170 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q171 := Cash.Proof.both _ _ _ _ _ _ _ q169 q170 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q172 := Cash.Proof.normSub _ _ _ _ _ q145 (Cash.Proof.normNeg _ _ _ q164 q171) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q170 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q175 := Cash.Proof.pre w 1 Cash.Proof.eps
     let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
     let q177 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q176
     let q178 := Cash.Proof.node q167 q168
     let q179 := Cash.Proof.node q177 q178
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q175) rfl
     have q182 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q176
     have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 q160) (@Eq.refl Bool true)
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast k) _ _ _ 1 q148) rfl
     have q185 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q176 q168 q168 q167 q178 q183 q184 (@Cash.Proof.ajs ℝ q9 q168 q167)
     have q186 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q168 q177 q177 q178 q179 (Cash.Proof.mulL _ _ _ _ _ _ q180 q181 q182) q185 (@Cash.Proof.aj ℝ q9 q177 q178)
     have q188 := And.right (@Cash.Rules.inv_rule ℝ q9 (Nat.cast k))
     let q190 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
     have q191 := @Cash.Proof.cLeaf ℝ q9 q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q192 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) q191
     have q193 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q190)
     have q194 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q192 q193
     let q197 := Cash.Proof.leaf ⟨1, 0, 0⟩ q190
     have q198 := Cash.Proof.left0 _ _ _ _ _ q26 (@Cash.Proof.azl ℝ q9 q197)
     have q199 := @Cash.Proof.cLeaf ℝ q9 q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q200 := Cash.Proof.both _ _ _ _ _ _ _ q28 q199 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q201 := Cash.Proof.both _ _ _ _ _ _ _ q26 q191 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q202 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have q203 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q9) (@Cash.Proof.normOne ℝ q9) q202
     have q204 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q203 q28
     have q205 := @Cash.Proof.ajs ℝ q9 q197 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q206 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) q204 q205
     have q207 := @LinearOrderedCommMonoidWithZero.toIsBotZeroClass ℕ Nat.instLinearOrderedCommMonoidWithZero
     have q208 := @Cash.Proof.sendGap ℝ q9 ℕ (Cash.embeddingNat ℝ) 0 k rfl (@NeZero.pos _ _ _ q207 _ qi3)
     have q209 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q206 q208)
     have q210 := Cash.L.negD _ _ 6 q200 (Cash.L.negD _ _ 5 q201 q209)
     have q212 := fun (q196 : Cash.L.D q197 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q197 _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast k)) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q9 Cash.L.Rules.realLaw) q198
       (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q196 q14 q210 (@Cash.L.topD ℝ _ _) rfl
     have q213 := @Cash.L.weaken ℝ _ q197 1 3 rfl (Cash.L.refute _ _ q212)
     have q215 := fun (q189 : @Eq ℝ (Nat.cast k) 0) => have q195 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q194 q189 :); have q214 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q195) (Cash.L.negD _ _ _ q191 q213) :);
       (Cash.L.botD _ q214 :)
     have q221 := fun (q187 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q168) 3) => have q219 := (fun (q216 : HMul.hMul (α := ℝ) (Nat.cast k) (Nat.cast k)⁻¹ = OfNat.ofNat (nat_lit 1)) =>
       have q217 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q168 _ (@Cash.Proof.normOne ℝ q9) (@Cash.Proof.normNeg ℝ _ _ q161 q168 (@Cash.Proof.normMul ℝ _ _ _ q197 _ q161 (@Cash.Proof.normAtom ℝ q9
       (Nat.cast k)) (@Cash.Proof.normAtom ℝ q9 ((Nat.cast k)⁻¹)) q157) q166) (@Cash.Proof.aj ℝ _ _ q168)) q216 :); have q218 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q217) q187 :); (Cash.L.botD _ q218 :) :);
       (Or.elim (And.right (And.right (And.right q188))) q215 q219 :)
     have q223 := fun (q174 : Cash.L.D q179 3) => Cash.L.Product.conflict _ _ _ q186 _ _ _ (@Cash.L.topD ℝ q9 q177) (Cash.L.refute _ _ q221) q174 rfl
     have q224 := @Cash.L.unpackD ℝ q9 q179 Cash.Proof.Kind.eq (Cash.L.refute _ _ q223)
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q226 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q175) rfl
     have q227 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q175)
     have q228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q158) (@Eq.refl Bool true)
     have q229 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q160) (@Eq.refl Bool true)
     let q230 := Cash.Proof.node q159 q161
     have q231 := @Cash.Proof.mulL ℝ _ q167 q168 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q159 q161 q230 q228 q229 (@Cash.Proof.aj ℝ q9 q159 q161)
     let q232 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q175)
     have q233 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q225 q226 q227) q231 (@Cash.Proof.aj ℝ q9 q232 q230)
     have q234 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q4) q98 (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
     have q235 := Cash.Proof.hmul _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q234)) (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q140
     have q236 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q224 q233) q235 (@Cash.Proof.aj ℝ _ _ _)
     have q237 := @Cash.Proof.cLeaf ℝ q9 q175 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q238 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q239 := @Cash.Proof.cLeaf ℝ q9 q158 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q240 := @Cash.Proof.cLeaf ℝ q9 q160 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q241 := @Cash.Proof.both ℝ _ q167 q168 q159 q161 Cash.Proof.z Cash.Proof.z Cash.Proof.z q239 q240 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q242 := @Cash.Proof.both ℝ _ q176 q178 q232 q230 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.right1 _ _ _ _ _ q237 q238) q241 q238
     have q243 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70
     have q244 := @Cash.Proof.cLeaf ℝ q9 q139 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q245 := Cash.Proof.left0 _ _ _ _ _ q244 (@Cash.Proof.azl ℝ q9 q70)
     have q248 := fun (q1 : ¬q3 - q4 / 2 + 4 * HR.rad K / q7 ≤ Nat.cast k * (q2 + (w + 1) / Nat.cast k)) => have q173 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q172 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q246 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q173)) q236 (Cash.Proof.both _ _ _ _ _ _ _ q242 q245 q243) :); have q247 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q132 q246 q129 :);
       (Cash.Proof.hfalse q247 :)
     exact Classical.byContradiction q248)

omit [Laws P] [IsGalois ℚ K] [Spectrum.WAPI] [Harvest P] in
set_option maxHeartbeats 4000000 in
private theorem radix (big : 4 * HR.rad K ≤ exp v) :
    ∃ n : ℕ, 2 ≤ n ∧ exp w / (n-1) + 2 * HR.rad K ≤ exp v ∧
      log n ≤ w-v + (4 * HR.rad K / exp v + 2 * exp (v-w)) := by
  let t := exp w / (exp v - 2 * HR.rad K)
  let n := ⌈t⌉₊+1
  have lo : t ≤ n-1 := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2
                           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           let q4 := rexp v - 2 * HR.rad K
                           let q5 := Cash.Proof.pre q4⁻¹ (nat_lit 1) Cash.Proof.eps
                           have q6 := @Cash.Proof.preL _ q2 (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q5)
                           have q7 := @Cash.Proof.mLeaf _ q2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 (@Eq.refl Bool true)
                           have q8 := @Cash.Proof.normMul _ q2 _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp w)) (@Cash.Proof.normAtom ℝ q2 (q4⁻¹)) q7
                           have q9 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (rexp w) q4) q8
                           let q10 := Cash.Proof.pre (rexp w) (nat_lit 1) q5
                           have q11 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q12 := Eq.trans (@Cash.Rules.castIntToNat ℝ q2 ⌈t⌉) (@Cash.Proof.normAtom ℝ q2 (max (Int.cast ⌈t⌉) 0))
                           let q13 : ℝ := Cash.Proof.pre (max (Int.cast ⌈t⌉) (OfNat.ofNat (nat_lit 0))) (nat_lit 1) Cash.Proof.eps
                           let q14 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q13
                           have q15 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                           have q16 := @Cash.Proof.normSub _ q2 _ _ _ _ _ (Eq.trans (Cash.Rules.realNCeil t) q12) (@Cash.Proof.normNeg _ q2 _ _ _ q9 q11) q15
                           have q17 := @Nat.le_ceil ℝ semiring linearOrder FloorRing.toFloorSemiring t
                           have q18 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q16 q17
                           have q19 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q20 := @Cash.Proof.normNeg _ q2 _ _ _ (@Cash.Proof.normOne ℝ q2) q19
                           have q21 := @Cash.Proof.left0 ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) Cash.Proof.z q14 q19 (@Cash.Proof.azl ℝ q2 q14)
                           have q22 := @Cash.Proof.ajs ℝ q2 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                           have q23 := @Cash.Proof.normAdd ℝ q2 (Nat.cast ⌈t⌉₊) (Nat.cast 1) q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q14) (Eq.trans
                             (Cash.Rules.realNCeil t) q12) (@Cash.Proof.normNat ℝ q2 1) q22
                           have q24 := Eq.trans (@Cash.Rules.castNatAdd ℝ q2 ⌈t⌉₊ 1) q23
                           have q25 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q26 := @Cash.Proof.normNeg ℝ q2 (Nat.cast n - 1) q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) (@Cash.Proof.normSub _ q2 _ _ _ _ _ q24 q20 q21) q25
                           have q27 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                           have q29 := @Cash.Proof.cLeaf ℝ q2 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q30 := @Cash.Proof.both ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13) Cash.Proof.z Cash.Proof.z Cash.Proof.z q29 q25
                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q32 := fun (q1 : ¬t ≤ Nat.cast n - 1) => have q28 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ q2 _ _ _ _ _ q9 q26 q27) (Cash.Proof.negLE _ _ _ q1) :);
                             (@Cash.Proof.hfalse _ q2 (@Cash.Proof.hadd _ q2 _ _ _ _ _ q18 q28 q30) :)
                           exact Classical.byContradiction q32)
  have hi : (n:ℝ) ≤ t+2 := by
    have p : 0 ≤ t := by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q3 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                          let q4 := Cash.Proof.leaf ⟨2, 0, 0⟩ q3
                          have q5 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                          have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 (HR.rad K)) q5
                          have q7 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          let q8 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                          let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                          have q10 := @Cash.Proof.ajs ℝ q2 q9 (Cash.Proof.leaf ⟨0, 2, 0⟩ q3)
                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp v)) (Cash.Proof.normNeg _ _ _ q6 q7) q10
                          have q12 := Cash.L.linkGiven _ _ _ q11 (@Cash.Proof.normAtom ℝ _ _)
                          have q13 := @Cash.Proof.aLeaf ℝ q2 q3 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q14 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azr ℝ q2 q4)
                          have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                          let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                          have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ q3) q9
                          have q20 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q21 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                          have q22 := Cash.Proof.both _ _ _ _ _ _ _ q20 q21 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q25 := rexp v - 2 * HR.rad K
                          let q27 := q25⁻¹
                          let q30 := Cash.Proof.pre q27 1 Cash.Proof.eps
                          have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q32 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                          have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp w)) q31 q32
                          have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (And.left (Cash.L.Rules.exp w))
                          have q35 := @Cash.Proof.preL ℝ _ (rexp w) Cash.Proof.eps q30 q30 1 (@Cash.Proof.epsL ℝ q2 q30)
                          have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 (@Eq.refl Bool true)
                          have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp w)) (@Cash.Proof.normAtom ℝ q2 q27) q36
                          have q38 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (rexp w) q25) q37
                          let q39 := Cash.Proof.pre (rexp w) 1 q30
                          have q40 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q38 q40) (@Cash.Proof.azl ℝ _ _)
                          have q43 := @Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q49 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q50 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          let q52 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
                          have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q11 q51) (@Cash.Proof.azl ℝ q2 (Cash.Proof.node q4 q52))
                          have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q8) rfl
                          have q56 := Cash.Proof.mulL _ _ _ _ _ _ q16 q55 (@Cash.Proof.aj ℝ q2 q4 q52)
                          have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp v)) q31 (@Cash.Proof.azr ℝ q2 q9)
                          have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 (And.left (Cash.L.Rules.exp v))
                          have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                          have q67 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp v)) (@Cash.Proof.normAtom ℝ q2 (log (rexp v)))
                          have q68 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q69 := Cash.Proof.pre (log q25) 1 Cash.Proof.eps
                          let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
                          have q71 := Cash.Proof.left1 _ _ _ _ _ q68 (@Cash.Proof.azr ℝ q2 q70)
                          have q72 := @Cash.L.topD ℝ q2 (Cash.Proof.node q70 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps)))
                          have q76 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                          have q77 := Cash.Proof.both _ _ _ _ _ _ _ q76 q50 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q78 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q3) rfl
                          have q79 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 4) (@Cash.Proof.normAtom ℝ q2 (HR.rad K)) q78
                          have q80 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                          have q81 := @Cash.Proof.ajs ℝ q2 q9 (Cash.Proof.leaf ⟨0, 4, 0⟩ q3)
                          have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp v)) (Cash.Proof.normNeg _ _ _ q79 q80) q81
                          have q83 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 big
                          have q84 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                          have q85 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q2 q8) rfl
                          have q86 := @Cash.Proof.aj ℝ q2 q18 (Cash.Proof.leaf ⟨0, 1, 3⟩ q8)
                          have q87 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q84 q85 q86) (Cash.L.negD _ _ 5 q77 (Cash.L.packD _ _ q83))
                          have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q3) rfl
                          have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q8) rfl
                          have q90 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨4, 0, 0⟩ q3) q52
                          have q91 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90) q87
                          have q92 := @Cash.Proof.cLeaf ℝ q2 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q4) 1 Cash.Proof.eps)
                          have q94 := Cash.Proof.left1 _ _ _ _ _ q92 (@Cash.Proof.azr ℝ q2 q93)
                          have q95 := @Cash.L.topD ℝ q2 (Cash.Proof.node q93 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69))
                          have q97 := fun (q1 : ¬0 ≤ t) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) 5) =>
                            Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q30 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q30 q30 1 (@Cash.Proof.epsL ℝ _ q30)) rfl) 1 _ 2 (Cash.L.packD _ _ q34) q29 (Cash.L.negD _ _ 1 q43
                            (Cash.L.packD _ _ q42)) rfl :); have q47 := (fun (q26 : 0 ≤ q27) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q27 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q27)
                            (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q26 :); have q46 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q28)
                            (Cash.L.refute _ _ q45) :); (Cash.L.botD _ q46 :) :); have q61 := (fun (q23 : Cash.L.D (Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 1⟩ q8)) 6) => have q57 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2
                            (⟨2, 0, 0⟩) rfl) q56 q23 :); have q59 := (fun (q48 : q25 < 0) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 q48 :); have q58 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q54) q57 :);
                            (Cash.L.botD _ q58 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q2 q25)) q47 q59 :) :); have q62 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.mulL ℝ _ _ _ _ _ q9 _
                            (@Cash.Proof.mLeaf ℝ _ q3 _ q3 _ _ _ (@Cash.Proof.epsR ℝ q2 q3) rfl) (@Cash.Proof.mLeaf ℝ _ q8 _ q8 _ _ _ (@Cash.Proof.epsR ℝ _ q8) rfl) q19) (Cash.L.negD _ _ _ q22 (Cash.L.refute _ _ q61)) :); have q74 := (fun
                            (q17 : Cash.L.D q18 6) => have q66 := (Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q65 (Cash.L.negD _ _ _ q20 q17) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q12 q67 q19 q71 _ 1 _ _ q62
                            (Cash.L.packD _ _ q64) q66 q72 (@Eq.refl Bool true) :) :); have q75 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q16 (Cash.L.refute _ _ q74) :);
                            (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q4) q12 q15 q94 _ _ _ _ q75 q62 q91 q95 (@Eq.refl Bool true) :)
                          exact Classical.byContradiction q97)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Rules.div_rule ℝ q3 (rexp w) (rexp v - 2 * HR.rad K)
     have q5 := @Cash.Proof.normAtom ℝ q3 ((rexp v - 2 * HR.rad K)⁻¹)
     have q6 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (rexp v - 2 * HR.rad K)⁻¹ 1 Cash.Proof.eps)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp w) _ _ _ 1 q6) (@Eq.refl Bool true)
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q5 q7
     have q9 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q4 q8) (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
     have q10 := Eq.trans (Cash.Rules.realNCeil t) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
     have q11 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max (Int.cast ⌈t⌉) 0) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q12 := Cash.Proof.normSub _ _ _ _ _ q9 (Cash.Proof.normNeg _ _ _ q10 q11) (@Cash.Proof.aj ℝ _ _ _)
     have q13 := @Nat.ceil_lt_add_one _ _ _ _ _ instIsStrictOrderedRing p
     have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 q13
     have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (Cash.Rules.realNCeil t) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))) (@Cash.Proof.normNat ℝ q3 1) (@Cash.Proof.ajs ℝ _ _ _)
     have q16 := Eq.trans (@Cash.Rules.castNatAdd ℝ q3 ⌈t⌉₊ 1) q15
     have q17 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans q4 q8) (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.ajs ℝ _ _ _)
     have q18 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre (rexp v - 2 * HR.rad K)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.both _ _ _ _ _ _ _ q18 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q21 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q22 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre (rexp v - 2 * HR.rad K)⁻¹ 1 Cash.Proof.eps)))
     have q23 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp w) 1 (Cash.Proof.pre (rexp v - 2 * HR.rad K)⁻¹ 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre (max (Int.cast ⌈t⌉) 0) 1 Cash.Proof.eps))
     have q24 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q21 q22) q23
     have q25 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q17 q20) q24
     have q28 := fun (q1 : ¬Nat.cast n ≤ t + 2) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (Cash.Proof.negLE _ _ _ q1) :); have q27 := (Cash.Proof.hadd _ _ _ _ _ q14 q26 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q27 :)
     exact Classical.byContradiction q28)
  have p : 2 ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2
                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q5 := rexp v - 2 * HR.rad K
                        let q6 := q5⁻¹
                        let q7 := Cash.Proof.pre q6 1 Cash.Proof.eps
                        let q8 := Cash.Proof.pre (rexp w) 1 q7
                        let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                        have q10 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q7)
                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                        have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q13 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                        have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q12 q13
                        have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (And.left (Cash.L.Rules.exp w))
                        have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q5))
                        let q23 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                        have q24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q23) rfl
                        have q25 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) q24
                        have q26 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps)
                        have q28 := @Cash.Proof.aj ℝ q3 q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ q23)
                        have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) (Cash.Proof.normNeg _ _ _ q25 q26) q28
                        have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q31 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q29 q32) (@Cash.Proof.azl ℝ _ _)
                        let q36 := Cash.Proof.leaf ⟨2, 0, 0⟩ q23
                        have q37 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q38 := @Cash.Proof.aLeaf ℝ q3 q23 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q3 q36)
                        have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
                        let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                        have q43 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q44 := Cash.Proof.left0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q3 q42)
                        have q45 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                        have q46 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q47 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q48 := Cash.Proof.both _ _ _ _ _ _ _ q46 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q49 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q50 := Cash.Proof.both _ _ _ _ _ _ _ q43 q49 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q42 _ _ (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q46)
                          (@Cash.Proof.ajs ℝ _ q42 _)) (@HR.one_le_rad _ _ qi2)
                        have q52 := Cash.L.negD _ _ 6 q48 (Cash.L.negD _ _ 5 q50 (Cash.L.packD _ _ q51))
                        have q54 := fun (q41 : Cash.L.D q42 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q42) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q44
                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q41 q45 q52 (@Cash.L.topD ℝ _ _) rfl
                        have q55 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q40 (Cash.L.refute _ _ q54)
                        have q56 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                        have q57 := Cash.Proof.both _ _ _ _ _ _ _ q30 q56 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q23) rfl
                        have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) q58
                        have q60 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                        have q61 := @Cash.Proof.aj ℝ q3 q27 (Cash.Proof.leaf ⟨0, 4, 0⟩ q23)
                        have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp v)) (Cash.Proof.normNeg _ _ _ q59 q60) q61
                        have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 big
                        have q64 := Cash.L.linkGiven _ _ _ q29 (@Cash.Proof.normAtom ℝ _ _)
                        let q65 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                        have q66 := @Cash.Proof.cLeaf ℝ q3 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q36) 1 Cash.Proof.eps)
                        have q68 := Cash.Proof.left1 _ _ _ _ _ q66 (@Cash.Proof.azr ℝ q3 q67)
                        have q69 := @Cash.L.topD ℝ q3 (Cash.Proof.node q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65))
                        have q71 := fun (q35 : Cash.L.D (Cash.Proof.node q27 (Cash.Proof.leaf ⟨0, 2, 0⟩ q23)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q36) q64 q39 q68 _ _ 6 _ q55 q35
                          (Cash.L.negD _ _ 5 q57 (Cash.L.packD _ _ q63)) q69 (@Eq.refl Bool true)
                        have q73 := fun (q22 : q5 ≤ 0) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 q22 :); have q72 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q34) (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q71)) :);
                          (Cash.L.botD _ q72 :)
                        have q74 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) 6) => have q21 := (fun (q18 : 0 < q6) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _
                          (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q18 :); have q20 := (Cash.L.intersect _ 1 _
                          (Cash.L.packD _ _ q19) q16 :); (Cash.L.botD _ q20 :) :); (Or.elim (And.left q17) q21 q73 :)
                        have q76 := fun (q2 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ q11 1 _ _ (Cash.L.packD _ _ q15) (Cash.L.refute _ _ q74) q2 rfl
                        have q77 := And.right (@Cash.Rules.max_rule ℝ q3 (Int.cast ⌈t⌉) 0)
                        have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
                          (@Cash.Proof.azr ℝ _ _)) (And.left q77)
                        have q79 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNCeil t) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))) (@Cash.Proof.normNat ℝ q3 1)
                          (@Cash.Proof.ajs ℝ _ _ _)
                        have q80 := Eq.trans (@Cash.Rules.castNatAdd ℝ q3 ⌈t⌉₊ 1) q79
                        have q81 := @Cash.Proof.aLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                        let q82 : ℝ := Cash.Proof.pre (max (Int.cast ⌈t⌉) 0) 1 Cash.Proof.eps
                        let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q82
                        have q84 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q83
                        have q85 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ q80 (@Cash.Proof.normOne ℝ q3) (Cash.Proof.left0 _ _ _ _ _ q81 q84)
                        have q86 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q87 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q88 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q83 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) Cash.Proof.z Cash.Proof.z Cash.Proof.z q86 q87
                          (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q89 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast (⌈t⌉₊ + 1)) Cash.Proof.eps) _ _ q85 q88
                        have q90 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q89 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q86 (@Cash.Proof.azl ℝ _ _))
                        have q93 := @Cash.Proof.cLeaf ℝ q3 q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q95 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q96 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (rexp w) q5) (@Cash.Proof.normMul ℝ _ _ q6 _ _ q9 (@Cash.Proof.normAtom ℝ q3 (rexp w)) (@Cash.Proof.normAtom ℝ _ q6) q11)
                        have q97 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ q83 (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ q3 ⌈t⌉₊ 1) q79) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q46)
                          (@Cash.Proof.left0 ℝ _ _ q83 _ _ q83 q46 (@Cash.Proof.azl ℝ _ q83))) (Cash.Proof.normNeg _ _ _ q96 q95) (@Cash.Proof.ajs ℝ _ q83 _)
                        have q98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q97 lo
                        have q99 := @Cash.Proof.cLeaf ℝ q3 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q100 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q83 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q87 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        have q101 := @Cash.Proof.left1 ℝ _ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q82) q83 Cash.Proof.z q9 q93 (@Cash.Proof.azr ℝ q3 q9)
                        let q102 := Cash.Proof.pre (Cash.L.Lg q83) 1 Cash.Proof.eps
                        have q103 := @Cash.Proof.cLeaf ℝ q3 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps)
                        have q105 := Cash.Proof.left1 _ _ _ _ _ q103 (@Cash.Proof.azr ℝ q3 q104)
                        have q106 := @Cash.L.topD ℝ q3 (Cash.Proof.node q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ q102))
                        have q108 := fun (q1 : ¬2 ≤ n) => have q91 := (@Cash.Proof.sendGap ℝ q3 ℕ (Cash.embeddingNat ℝ) n 2 rfl (Cash.Proof.negLE _ _ _ q1) :); have q92 := (Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q90 q91) :);
                          have q94 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q78) (Cash.L.negD _ _ 5 q93 q92) :);
                          (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q83) q101 q105 _ _ 6 _ (Cash.L.refute _ _ q76) q94 (Cash.L.negD _ _ 5 q100
                             (Cash.L.packD _ _ q98)) q106 (@Eq.refl Bool true) :)
                        exact Classical.byContradiction q108)
  refine ⟨n,p,by (set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1 qi2
                  let q2 : ℝ := Nat.cast n - 1
                  have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                  let q6 := rexp v - 2 * HR.rad K
                  let q7 := q6⁻¹
                  let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
                  let q9 := Cash.Proof.pre (rexp w) 1 q8
                  let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                  let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                  let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                  let q13 := log q2
                  let q14 := Cash.Proof.pre q13 1 Cash.Proof.eps
                  let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                  have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNCeil t) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))) (@Cash.Proof.normNat ℝ q5 1)
                    (@Cash.Proof.ajs ℝ _ _ _)
                  have q17 := Eq.trans (@Cash.Rules.castNatAdd ℝ q5 ⌈t⌉₊ 1) q16
                  have q18 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q18
                  have q20 := Cash.Proof.normSub _ _ _ _ _ q17 q19 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q18 (@Cash.Proof.azl ℝ _ _))
                  have q21 := Cash.L.linkGiven _ _ _ q20 (@Cash.Proof.normAtom ℝ q5 q13)
                  have q23 := Cash.Proof.preL (rexp w) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q8)
                  have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                  have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q26 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 Cash.Proof.eps))
                  have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) q25 q26
                  have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.left (Cash.L.Rules.exp w))
                  have q30 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q6))
                  let q36 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                  have q37 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q36) rfl
                  have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) q37
                  have q39 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                  let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps)
                  have q41 := @Cash.Proof.aj ℝ q5 q40 (Cash.Proof.leaf ⟨0, 2, 0⟩ q36)
                  have q42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (Cash.Proof.normNeg _ _ _ q38 q39) q41
                  have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q44 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                  have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (Cash.Proof.normNeg _ _ _ q42 q45) (@Cash.Proof.azl ℝ _ _)
                  let q49 := Cash.Proof.leaf ⟨2, 0, 0⟩ q36
                  have q50 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q51 := @Cash.Proof.aLeaf ℝ q5 q36 (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                  have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q5 q49)
                  have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q36) rfl
                  let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
                  have q56 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q57 := Cash.Proof.left0 _ _ _ _ _ q56 (@Cash.Proof.azl ℝ q5 q55)
                  have q58 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                  have q59 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q60 := Cash.Proof.both _ _ _ _ _ _ _ q18 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q61 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q62 := Cash.Proof.both _ _ _ _ _ _ _ q56 q61 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q55 _ _ (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) q19 (@Cash.Proof.ajs ℝ _ q55 _)) (@HR.one_le_rad _ _ qi2)
                  have q64 := Cash.L.negD _ _ 6 q60 (Cash.L.negD _ _ 5 q62 (Cash.L.packD _ _ q63))
                  have q66 := fun (q54 : Cash.L.D q55 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q55) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q57 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q54 q58 q64
                    (@Cash.L.topD ℝ _ _) rfl
                  have q67 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q53 (Cash.L.refute _ _ q66)
                  have q68 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                  have q69 := Cash.Proof.both _ _ _ _ _ _ _ q43 q68 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q70 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q36) rfl
                  have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) q70
                  have q72 := @Cash.Proof.cLeaf ℝ q5 q36 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                  have q73 := @Cash.Proof.aj ℝ q5 q40 (Cash.Proof.leaf ⟨0, 4, 0⟩ q36)
                  have q74 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) (Cash.Proof.normNeg _ _ _ q71 q72) q73
                  have q75 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q74 big
                  have q76 := Cash.L.linkGiven _ _ _ q42 (@Cash.Proof.normAtom ℝ _ _)
                  let q77 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                  have q78 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q79 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
                  have q80 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)
                  have q81 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q82 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
                  let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
                  have q85 := @Cash.Proof.both ℝ _ q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) q84 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79) Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q82 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q86 := @Cash.L.topD ℝ q5 (Cash.Proof.node q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79))
                  have q88 := fun (q48 : Cash.L.D (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 2, 0⟩ q36)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q49) q76 q52
                    (Cash.Proof.left0 _ _ _ _ _ q78 q80) _ _ 6 7 q67 q48 (Cash.L.negD _ _ 5 q69 (Cash.L.packD _ _ q75)) (Cash.L.negD _ _ _ q85 q86) (@Eq.refl Bool true)
                  have q90 := fun (q35 : q6 ≤ 0) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 q35 :); have q89 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q47) (Cash.L.negD _ _ _ q45 (Cash.L.refute _ _ q88)) :);
                    (Cash.L.botD _ q89 :)
                  have q91 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => have q34 := (fun (q31 : 0 < q7) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _
                    (@Cash.Proof.normAtom ℝ _ q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q31 :); have q33 := (Cash.L.intersect _ 1 _
                    (Cash.L.packD _ _ q32) q29 :); (Cash.L.botD _ q33 :) :); (Or.elim (And.left q30) q34 q90 :)
                  have q93 := fun (q22 : Cash.L.D q10 6) => Cash.L.Product.conflict _ _ _ q24 1 _ _ (Cash.L.packD _ _ q28) (Cash.L.refute _ _ q91) q22 rfl
                  have q94 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q95 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (rexp w) q6) (@Cash.Proof.normMul ℝ _ _ q7 _ _ q10 (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ _ q7) q24)
                  have q96 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q95 q94) (@Cash.Proof.ajs ℝ _ _ _)
                  have q97 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q96 lo
                  have q98 := @Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q99 : ℝ := Cash.Proof.pre (max (Int.cast ⌈t⌉) 0) 1 Cash.Proof.eps
                  have q100 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q101 := Cash.Proof.both _ _ _ _ _ _ _ q98 q100 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q103 := fun (q4 : Cash.L.D (Cash.Proof.node q12 q15) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) q21 (@Cash.Proof.left1 ℝ _ q10 _ _ _ q10
                    (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q10)) (@Cash.Proof.left1 ℝ _ q12 q15 _ _ q12 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azr ℝ _ q12)) _ _ 6 _ (Cash.L.refute _ _ q93) (@Cash.L.topD ℝ _ _)
                    (Cash.L.negD _ _ 5 q101 (Cash.L.packD _ _ q97)) q4 rfl
                  have q104 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q105 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q106 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                  let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
                  have q108 := @Cash.Proof.both ℝ _ q12 q15 q106 q107 Cash.Proof.z Cash.Proof.z Cash.Proof.z q104 q105 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q109 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q106 q107) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q108 (Cash.L.refute _ _ q103))
                  have q110 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q81
                  let q111 := log q6⁻¹
                  let q112 := Cash.Proof.pre q111 1 Cash.Proof.eps
                  have q113 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q111) q113
                  let q115 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
                  have q116 := Cash.Proof.normSub _ _ _ _ _ q110 q114 (@Cash.Proof.aj ℝ q5 q84 q115)
                  have q117 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q116 (And.right (And.right (Cash.L.Rules.inv q6)))
                  have q118 := @Cash.Proof.cLeaf ℝ q5 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                  have q120 := @Cash.Proof.both ℝ _ q84 q115 q83 q119 Cash.Proof.z Cash.Proof.z Cash.Proof.z q78 q118 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q121 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q83 q119) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q120 (Cash.L.packD _ _ q117))
                  let q123 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                  let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                  let q125 := Cash.Proof.node q119 (Cash.Proof.node q106 q124)
                  have q126 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ q5 (log (rexp w)))
                  have q127 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q6 q6 _ _ q42 q42 (@Cash.Proof.normAtom ℝ _ q7)) (@Cash.Proof.normAtom ℝ q5 q111)
                  have q128 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q129 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q123) q124 Cash.Proof.z q12 q128 (@Cash.Proof.azr ℝ q5 q12)
                  have q130 := Cash.Proof.both _ _ _ _ _ _ _ q118 q129 (@Cash.Proof.azl ℝ q5 q12)
                  have q131 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q126 q127 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q10) q24 (@Cash.Proof.ajs ℝ q5 q124 q119) q130
                  have q132 := @Cash.L.weaken ℝ _ q10 1 3 rfl (Cash.L.refute _ _ q93)
                  have q133 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q134 := @Cash.Proof.cLeaf ℝ q5 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q135 := Cash.Proof.both _ _ _ _ _ _ _ q133 q134 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q136 := Cash.Proof.both _ _ _ _ _ _ _ q113 q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q138 := fun (q122 : Cash.L.D q125 3) => Cash.L.orClash _ _ _ _ q131 q132 (Cash.L.negD _ _ _ q136 q122)
                  have q139 := @Cash.L.unpackD ℝ q5 q125 Cash.Proof.Kind.eq (Cash.L.refute _ _ q138)
                  have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q112) (@Eq.refl Bool true)
                  have q141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
                  have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q123) rfl
                  have q143 := Cash.Proof.mulL _ _ _ _ _ _ q141 q142 (@Cash.Proof.aj ℝ _ q12 _)
                  have q144 := @Cash.Proof.aj ℝ q5 q115 (Cash.Proof.node q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q123))
                  have q145 := Cash.Proof.heqMul _ _ _ q139 (Cash.Proof.mulL _ _ _ _ _ _ q140 q143 q144)
                  have q146 := Cash.Proof.hadd _ _ _ _ _ q121 q145 (@Cash.Proof.right0 ℝ _ q115 _ _ q83 _ (@Cash.Proof.left1 ℝ _ q83 q119 q115 _ q83 q113 (@Cash.Proof.azr ℝ _ q83)) (@Cash.Proof.aj ℝ _ q83 _))
                  have q147 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q148 := @Cash.Proof.normNeg ℝ _ q13 q107 q15 (@Cash.Proof.normAtom ℝ q5 q13) q147
                  let q149 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
                  have q150 := @Cash.Proof.cLeaf ℝ q5 q149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹)) q150
                  let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q149
                  have q153 := Cash.Proof.normSub _ _ _ _ _ q148 q151 (@Cash.Proof.ajs ℝ q5 q15 q152)
                  have q154 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q153 (And.right (And.right (Cash.L.Rules.inv q2)))
                  have q155 := @Cash.Proof.cLeaf ℝ q5 q149 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  let q156 := Cash.Proof.leaf ⟨1, 0, 0⟩ q149
                  have q157 := @Cash.Proof.both ℝ _ q152 q15 q156 q107 Cash.Proof.z Cash.Proof.z Cash.Proof.z q155 q105 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q158 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q156 q107) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q157 (Cash.L.packD _ _ q154))
                  have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q149) (@Eq.refl Bool true)
                  have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q14) (@Eq.refl Bool true)
                  have q161 := @Cash.Proof.mulL ℝ _ q156 q107 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q152 q15 (Cash.Proof.node q152 q15) q159 q160 (@Cash.Proof.aj ℝ q5 q152 q15)
                  let q163 := q2⁻¹
                  let q164 := Cash.Proof.pre q163 1 Cash.Proof.eps
                  let q165 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp w) 1 q164)
                  let q166 := Cash.Proof.pre (Cash.L.Lg q165) 1 Cash.Proof.eps
                  let q167 := Cash.Proof.leaf ⟨0, 1, 0⟩ q166
                  let q168 := Cash.Proof.node q156 (Cash.Proof.node q124 q167)
                  have q169 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q126 (@Cash.L.linkGiven ℝ _ _ _ _ q156 (@Cash.Proof.invOther ℝ _ q2 q2 _ _ q20 q20 (@Cash.Proof.normAtom ℝ _ q163)) (@Cash.Proof.normAtom ℝ q5 (log q2⁻¹)))
                    (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q165) (@Cash.Proof.mLeaf ℝ _ _ q164 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q164 q164 1 (@Cash.Proof.epsL ℝ _ q164)) (@Eq.refl Bool true)) (@Cash.Proof.ajs ℝ q5 q124 q156)
                    (@Cash.Proof.both ℝ _ q152 _ q156 q124 _ _ _ q155 (@Cash.Proof.left0 ℝ _ _ _ q124 _ _ q128 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                  have q172 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q2))
                  let q180 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                  have q181 := Cash.Proof.left0 _ _ _ _ _ q56 (@Cash.Proof.azl ℝ q5 q180)
                  have q182 := @Cash.Proof.sendCmp ℝ q5 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 2 n p
                  have q183 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                  have q184 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q183
                  have q185 := Eq.trans (@Cash.Rules.castNatAdd ℝ q5 ⌈t⌉₊ 1) q16
                  have q186 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                  have q187 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q180
                  have q188 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q180 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf
                    ⟨0, 1, 0⟩ Cash.Proof.eps) q180) q186 q187
                  have q189 := Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q185 q184 q188) q182
                  have q190 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q180 _ _ _ _ _ q56 q100 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q189)
                  have q191 := @Cash.Proof.cLeaf ℝ q5 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q192 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q180 Cash.Proof.z Cash.Proof.z Cash.Proof.z q18 q191
                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q194 := fun (q179 : Cash.L.D q180 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q21 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q181 (@Cash.Proof.azr ℝ q5 q107) _ 1 5 _ q179 q58 (Cash.L.negD _ _ 6 q192 q190)
                    (@Cash.L.topD ℝ q5 q107) rfl
                  have q196 := fun (q177 : q2 ≤ 0) => have q178 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.normNeg ℝ _ q2 _ _ q20 q100)
                    (@Cash.Proof.azl ℝ _ _)) q177 :); have q195 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q178) (Cash.L.negD _ _ _ q100 (Cash.L.refute _ _ q194)) :); (Cash.L.botD _ q195 :)
                  have q197 := fun (q171 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) 6) => have q176 := (fun (q173 : 0 < q163) => have q174 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q163 _ _ _ _
                    (@Cash.Proof.normAtom ℝ _ q163) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q173 :); have q175 := (Cash.L.intersect _ 1 _
                    (Cash.L.packD _ _ q174) q171 :); (Cash.L.botD _ q175 :) :); (Or.elim (And.left q172) q176 q196 :)
                  have q198 := @Cash.Proof.preL ℝ _ (rexp w) Cash.Proof.eps q164 q164 1 (@Cash.Proof.epsL ℝ q5 q164)
                  have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 (@Eq.refl Bool true)
                  have q201 := fun (q170 : Cash.L.D q165 6) => Cash.L.Product.conflict _ _ _ q199 1 _ _ (Cash.L.packD _ _ q28) (Cash.L.refute _ _ q197) q170 (@Eq.refl Bool true)
                  have q202 := @Cash.L.weaken ℝ _ q165 1 3 rfl (Cash.L.refute _ _ q201)
                  have q203 := @Cash.Proof.cLeaf ℝ q5 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                  have q204 := Cash.Proof.both _ _ _ _ _ _ _ q134 q203 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q205 := Cash.Proof.both _ _ _ _ _ _ _ q150 q204 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q207 := fun (q162 : Cash.L.D q168 3) => Cash.L.orClash _ _ _ _ q169 q202 (Cash.L.negD _ _ _ q205 q162)
                  have q208 := @Cash.L.unpackD ℝ q5 q168 Cash.Proof.Kind.eq (Cash.L.refute _ _ q207)
                  have q209 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q158 q161) q208 (@Cash.Proof.both ℝ _ q152 q15 q156 _ _ _ _ q155 (@Cash.Proof.right1 ℝ _ q124 q167 q15 _ _ (@Cash.Proof.ajs ℝ _ q15 q167)
                    (@Cash.Proof.aj ℝ _ q124 _)) (@Cash.Proof.azl ℝ _ _))
                  have q211 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ q165 (@Cash.Rules.div_rule ℝ _ _ q2) (@Cash.Proof.normMul ℝ _ _ q163 _ _ q165 (@Cash.Proof.normAtom ℝ q5 (rexp w)) (@Cash.Proof.normAtom ℝ _ q163) q199)) q38
                    (@Cash.Proof.aj ℝ q5 q165 q49)
                  have q212 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp v)) q43
                  have q213 := Cash.Proof.normSub _ _ _ _ _ q211 q212 (@Cash.Proof.left1 ℝ _ q165 q49 _ _ _ (@Cash.Proof.ajs ℝ _ q49 _) (@Cash.Proof.aj ℝ _ q165 _))
                  have q219 := @Cash.Proof.left0 ℝ _ q167 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q166) Cash.Proof.z q15 q203 (@Cash.Proof.azl ℝ q5 q15)
                  have q220 := Cash.Proof.left1 _ _ _ _ _ q219 (@Cash.Proof.aj ℝ q5 q124 q15)
                  have q221 := @Cash.Proof.aj ℝ q5 q84 (Cash.Proof.node q124 q15)
                  have q224 := Cash.Proof.both _ _ _ _ _ _ _ q133 q147 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                  have q226 := fun (q1 : ¬rexp w / q2 + 2 * HR.rad K ≤ rexp v) => have q214 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q213 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q216 := (fun (q210 : Cash.L.D
                    (Cash.Proof.node q83 q167) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q165) q76 (@Cash.Proof.left1 ℝ _ q165 _ _ _ q165 (@Cash.Proof.both ℝ _ _ q49 q40 _ _ _ _ q50 q39
                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q165)) (@Cash.Proof.left0 ℝ _ q84 _ q83 _ _ q78 (@Cash.Proof.azl ℝ _ _)) _ _ 1 6 (@Cash.L.topD ℝ q5 q165) (Cash.L.refute _ _ q88) (Cash.L.packD _ _ q214)
                    (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ q83 q167 q84 _ _ _ _ q81 q203 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q210) rfl :); have q217 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q83 q167 q84 _ _ _ _ q81 q203
                    (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.refute _ _ q216) :); have q218 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node q84 (Cash.Proof.leaf ⟨1, 0, 0⟩ q166)) Cash.Proof.Kind.gt q217 :);
                    have q222 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q209 q218 (Cash.Proof.right1 _ _ _ _ _ q220 q221) :); have q223 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q146 q222
                    (@Cash.Proof.both ℝ _ q83 _ q84 _ _ _ _ q81 (@Cash.Proof.right0 ℝ _ q124 q15 _ q12 _ q129 (@Cash.Proof.aj ℝ _ q12 q15)) (@Cash.Proof.azl ℝ _ _)) :);
                    have q225 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q109 q223 q224 :); (Cash.Proof.hfalse q225 :)
                  exact Classical.byContradiction q226),?_⟩
  have q : t / exp (w-v) ≤ 1 + 4 * HR.rad K / exp v := by
    unfold t
    rw [exp_sub]
    have s : 0 < exp v - 2 * HR.rad K := by (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q6 := fun (q1 : ¬0 < rexp v - 2 * HR.rad K) => have q3 : ((rexp v - 2 * HR.rad K) : ℝ) ≤ 0 := ((not_lt.mp q1) :); have q4 : (1 : ℝ) ≤ (HR.rad K) := ((@HR.one_le_rad _ _ qi2) :);
                                               (lt_irrefl _ (by linear_combination q3 + 2 * q4 + big : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q6)
    field_simp
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q7 := fun (q1 : (¬rexp v ^ 2 ≤ (rexp v - 2 * HR.rad K) * (rexp v + HR.rad K * 4) :)) => have q4 : (1 : ℝ) ≤ (HR.rad K) := ((@HR.one_le_rad _ _ qi2) :);
       have q5 : (((rexp v - 2 * HR.rad K) * (rexp v + HR.rad K * 4)) : ℝ) < (rexp v ^ 2 :) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination (1 / 4) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) (sub_nonneg.mpr q4))) (sub_nonneg.mpr big)) + (1 / 8) * q5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q7)
  have r : (n:ℝ) / exp (w-v) ≤
      (1 + 4 * HR.rad K / exp v) + 2 * exp (v-w) := by
    apply (div_le_div_of_nonneg_right hi (exp_pos _).le).trans
    rw [add_div]
    exact add_le_add q (by (set_option backward.isDefEq.respectTransparency false in
                            have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let qq3 := rexp (w - v)
                            let qq4 := rexp (v - w)
                            let qq5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                            let qq6 := Cash.Proof.pre (log qq3) 1 Cash.Proof.eps
                            have qq7 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq3)) qq7
                            let qq9 := Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps
                            have qq10 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq3⁻¹)) qq10
                            let qq12 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
                            let qq13 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                            have qq14 := Cash.Proof.normSub _ _ _ _ _ qq8 qq11 (@Cash.Proof.ajs ℝ qq5 qq12 qq13)
                            have qq15 := @Cash.Proof.certify _ qq5 Cash.Proof.Kind.eq _ _ _ qq14 (And.right (And.right (Cash.L.Rules.inv qq3)))
                            have qq16 := @Cash.Proof.cLeaf ℝ qq5 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq17 := @Cash.Proof.cLeaf ℝ qq5 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq9
                            let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq6
                            have qq20 := @Cash.Proof.both ℝ _ qq13 qq12 qq18 qq19 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq16 qq17 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                            have qq21 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node qq18 qq19) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq20 (Cash.L.packD _ _ qq15))
                            have qq22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq9) (@Eq.refl Bool true)
                            have qq23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) rfl
                            have qq24 := @Cash.Proof.mulL ℝ _ qq18 qq19 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq13 qq12 (Cash.Proof.node qq13 qq12) qq22 qq23 (@Cash.Proof.aj ℝ qq5 qq13 qq12)
                            let qq25 := Cash.Proof.pre w 1 Cash.Proof.eps
                            have qq26 := @Cash.Proof.cLeaf ℝ qq5 qq25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 w) qq26
                            let qq28 := Cash.Proof.pre v 1 Cash.Proof.eps
                            let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq28
                            let qq30 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq25
                            have qq31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq5 v) qq27 (@Cash.Proof.ajs ℝ qq5 qq29 qq30)
                            let qq32 := Cash.Proof.pre (log qq4) 1 Cash.Proof.eps
                            have qq33 := @Cash.Proof.cLeaf ℝ qq5 qq32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq34 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq5 (log qq4)) qq33
                            let qq35 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq32
                            let qq36 := Cash.Proof.node qq35 qq29
                            have qq37 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq5 qq29 qq35) (@Cash.Proof.aj ℝ qq5 qq30 qq36)
                            have qq38 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq31 qq34 qq37) (And.right (Cash.L.Rules.exp (v - w)))
                            have qq39 := @Cash.Proof.cLeaf ℝ qq5 qq25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq40 := @Cash.Proof.cLeaf ℝ qq5 qq32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq41 := @Cash.Proof.cLeaf ℝ qq5 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                            have qq42 := Cash.Proof.both _ _ _ _ _ _ _ qq40 qq41 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                            have qq43 := Cash.Proof.both _ _ _ _ _ _ _ qq39 qq42 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                            have qq44 := @Cash.L.unpackD ℝ qq5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq25) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq32) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq28))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq43
                              (Cash.L.packD _ _ qq38))
                            have qq45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ qq12 _ (@Cash.Proof.normSub ℝ _ w v _ _ _ (@Cash.Proof.normAtom ℝ qq5 w) (@Cash.Proof.normNeg ℝ _ v qq29 _
                              (@Cash.Proof.normAtom ℝ qq5 v) qq41) (@Cash.Proof.aj ℝ _ _ _)) qq8 (@Cash.Proof.left1 ℝ _ _ _ qq12 _ _ (@Cash.Proof.ajs ℝ _ _ qq12) (@Cash.Proof.aj ℝ _ _ _))) (And.right (Cash.L.Rules.exp (w - v)))
                            have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq25) rfl
                            have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq6) rfl
                            have qq48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq28) rfl
                            have qq49 := Cash.Proof.mulL _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.aj ℝ qq5 qq19 qq29)
                            have qq50 := @Cash.Proof.aj ℝ qq5 qq30 (Cash.Proof.node qq19 qq29)
                            have qq51 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq45)) (Cash.Proof.mulL _ _ _ _ _ _ qq46 qq49 qq50)
                            let qq53 := Cash.Proof.node qq18 qq35
                            have qq54 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                              (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v - w)))
                            let qq55 := Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps
                            have qq56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq55) rfl
                            have qq57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 2) (@Cash.Proof.normAtom ℝ qq5 (qq3⁻¹)) qq56
                            let qq58 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                            have qq59 := @Cash.Proof.cLeaf ℝ qq5 qq58 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                            have qq60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq5 qq58) rfl
                            have qq61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq5 2) (@Cash.Proof.normAtom ℝ qq5 qq4) qq60
                            have qq62 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq5 2 qq3) qq57) (Cash.Proof.normNeg _ _ _ qq61 qq59) (@Cash.Proof.aj ℝ _ _ _)
                            have qq64 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq55) rfl
                            have qq65 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq5 qq58) rfl
                            have qq66 := Cash.Proof.mulL _ _ _ _ _ _ qq64 qq65 (@Cash.Proof.aj ℝ _ _ _)
                            have qq68 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ qq3 qq3 _ _ (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normAtom ℝ _ qq3) (@Cash.Proof.normAtom ℝ qq5 (qq3⁻¹))) (@Cash.Proof.normAtom ℝ qq5
                              (log qq3⁻¹))
                            have qq69 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq5 qq4) (@Cash.Proof.normAtom ℝ qq5 (log qq4))
                            have qq70 := @Cash.Proof.cLeaf ℝ qq5 qq58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            let qq71 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq55
                            have qq72 := Cash.Proof.left1 _ _ _ _ _ qq70 (@Cash.Proof.azr ℝ qq5 qq71)
                            have qq73 := Cash.Proof.left1 _ _ _ _ _ qq40 (@Cash.Proof.azr ℝ qq5 qq18)
                            let qq77 := Cash.Proof.node qq19 qq36
                            have qq78 := @Cash.Proof.left1 ℝ _ qq19 qq29 qq35 qq36 qq77 (@Cash.Proof.ajs ℝ qq5 qq29 qq35) (@Cash.Proof.aj ℝ qq5 qq19 qq36)
                            have qq79 := Cash.Proof.right1 _ _ _ _ _ qq78 (@Cash.Proof.aj ℝ qq5 qq18 qq77)
                            have qq80 := @Cash.Proof.aj ℝ qq5 qq30 (Cash.Proof.node qq18 qq77)
                            have qq82 := @Cash.Proof.cLeaf ℝ qq5 qq28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                            have qq83 := Cash.Proof.both _ _ _ _ _ _ _ qq33 qq82 (@Cash.Proof.azl ℝ qq5 Cash.Proof.z)
                            have qq84 := Cash.Proof.right1 _ _ _ _ _ qq83 (@Cash.Proof.azr ℝ qq5 qq19)
                            have qq85 := Cash.Proof.right1 _ _ _ _ _ qq84 (@Cash.Proof.aj ℝ qq5 qq18 qq19)
                            have qq86 := Cash.Proof.both _ _ _ _ _ _ _ qq26 qq85 (@Cash.Proof.azl ℝ _ _)
                            have qq89 := fun (qq1 : ¬2 / qq3 ≤ 2 * qq4) => have qq63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq62 (Cash.Proof.negLE _ _ _ qq1) :); have qq67 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq5
                              (⟨1, 0, 1⟩) rfl) qq66 (Cash.L.packD _ _ qq63) :); have qq75 := (fun (qq52 : Cash.L.D qq53 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq68 qq69 qq72 qq73 _ 1 _ _ (@Cash.L.topD ℝ qq5 qq71)
                              (Cash.L.packD _ _ qq54) qq67 qq52 (@Eq.refl Bool true) :); have qq76 := (@Cash.L.unpackD ℝ qq5 qq53 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq75) :); have qq81 := (Cash.Proof.hadd _ _ _ _ _ qq51 qq76
                              (Cash.Proof.left1 _ _ _ _ _ qq79 qq80) :); have qq87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq44 qq81 qq86 :); have qq88 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                              (Cash.Proof.heqMul _ _ _ qq21 qq24) qq87 qq20 :); (Cash.Proof.hfalse qq88 :)
                            exact Classical.byContradiction qq89))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq5 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq6 := rexp (w - v)
   let qq7 := Cash.Proof.pre qq6⁻¹ 1 Cash.Proof.eps
   have qq8 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
   let qq10 : ℝ := max (Int.cast ⌈t⌉) 0
   let qq11 := Cash.Proof.pre qq10 1 qq7
   let qq12 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
   let qq13 := Cash.Proof.node qq9 qq12
   let qq14 := Cash.Proof.pre (Cash.L.Lg qq13) 1 Cash.Proof.eps
   have qq15 := @Cash.Proof.cLeaf ℝ qq4 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq8 qq15 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq5 qq16 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq18 := @Cash.Proof.cLeaf ℝ qq4 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq19 := Cash.Proof.both _ _ _ _ _ _ _ qq17 qq18 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   let qq21 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
   let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq14
   let qq23 := Cash.Proof.node qq21 qq22
   let qq24 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq23
   let qq25 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq11
   have qq26 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq9
   have qq27 := @Cash.Proof.cLeaf ℝ qq4 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq28 := Cash.Proof.left1 _ _ _ _ _ qq27 (@Cash.Proof.azr ℝ qq4 qq9)
   have qq29 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq9) qq12
   have qq30 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq28 qq26) qq29
   have qq32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq7) rfl
   have qq33 := Cash.Proof.preL qq10 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq7)
   have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq33 rfl
   have qq35 := Cash.Proof.mulL _ _ _ _ _ _ qq32 qq34 (@Cash.Proof.aj ℝ qq4 qq9 qq12)
   have qq37 := Cash.Proof.normAdd _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.realNCeil t) (@Eq.trans ℝ _ qq10 _ (@Cash.Rules.castIntToNat ℝ _ _) (@Cash.Proof.normAtom ℝ _ qq10))) (@Cash.Proof.normNat ℝ qq4 1) (@Cash.Proof.ajs ℝ _ _ _)
   have qq38 := Eq.trans (@Cash.Rules.castNatAdd ℝ qq4 ⌈t⌉₊ 1) qq37
   have qq39 := Cash.L.linkGiven _ _ _ qq38 (@Cash.Proof.normAtom ℝ qq4 (log (Nat.cast n)))
   have qq40 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
   have qq41 := And.right (@Cash.Rules.max_rule ℝ qq4 (Int.cast ⌈t⌉) 0)
   have qq42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq10 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq10) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left qq41)
   have qq44 := fun (qq36 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq10 1 Cash.Proof.eps))) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq39
     (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq36 qq40 (Cash.L.packD _ _ qq42) (@Cash.L.topD ℝ _ _) rfl
   have qq46 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq6))
   have qq48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (qq6⁻¹)) qq48 (@Cash.Proof.azr ℝ qq4 qq9)
   have qq54 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq6) qq54
   have qq56 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq6 1 Cash.Proof.eps))
   have qq57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq55 qq56
   have qq59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq6 _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (w - v)))
   have qq61 := fun (qq53 : qq6 ≤ 0) => have qq58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq57 qq53 :); have qq60 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq58) (Cash.L.negD _ _ 1 qq54 (Cash.L.packD _ _ qq59)) :);
     (Cash.L.botD _ qq60 :)
   have qq62 := fun (qq45 : Cash.L.D qq9 6) => have qq52 := (fun (qq47 : 0 < qq6⁻¹) => have qq50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq49 qq47 :); have qq51 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq50) qq45 :);
     (Cash.L.botD _ qq51 :) :); (Or.elim (And.left qq46) qq52 qq61 :)
   have qq64 := fun (qq31 : Cash.L.D qq13 6) => Cash.L.Product.conflict _ _ _ qq35 _ _ _ (Cash.L.refute _ _ qq44) (Cash.L.refute _ _ qq62) qq31 rfl
   have qq66 := fun (qq20 : Cash.L.D (Cash.Proof.node qq24 qq25) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq13) (@Cash.Proof.left0 ℝ _ _ qq12 _ qq9 qq13 (@Cash.Proof.left0 ℝ _ _ qq9 _ _ qq9
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ qq9)) (@Cash.Proof.aj ℝ _ qq9 qq12)) qq30 (Cash.L.refute _ _ qq64) (@Cash.L.negD ℝ _ _ _ 1 qq19 qq20)
   have qq67 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14))) qq12) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq19
     (Cash.L.refute _ _ qq66))
   let qq68 := Cash.Proof.pre (log qq6) 1 Cash.Proof.eps
   have qq69 := @Cash.Proof.cLeaf ℝ qq4 qq68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log qq6)) qq69
   let qq71 := Cash.Proof.pre (log qq6⁻¹) 1 Cash.Proof.eps
   have qq72 := @Cash.Proof.cLeaf ℝ qq4 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq73 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log qq6⁻¹)) qq72
   let qq74 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq68
   let qq75 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
   have qq76 := Cash.Proof.normSub _ _ _ _ _ qq70 qq73 (@Cash.Proof.aj ℝ qq4 qq74 qq75)
   have qq77 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq76 (And.right (And.right (Cash.L.Rules.inv qq6)))
   have qq78 := @Cash.Proof.cLeaf ℝ qq4 qq68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq79 := @Cash.Proof.cLeaf ℝ qq4 qq71 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq68
   let qq81 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
   have qq82 := @Cash.Proof.both ℝ _ qq74 qq75 qq80 qq81 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq78 qq79 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq83 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq80 qq81) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq82 (Cash.L.packD _ _ qq77))
   let qq85 := Cash.Proof.pre (log (Nat.cast n)) 1 Cash.Proof.eps
   let qq86 := Cash.Proof.node (Cash.Proof.node qq22 qq75) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq85)
   have qq87 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ qq6 qq6 _ qq9 (@Cash.Proof.normAtom ℝ qq4 qq6) (@Cash.Proof.normAtom ℝ qq4 qq6) (@Cash.Proof.normAtom ℝ qq4 (qq6⁻¹))) (@Cash.Proof.normAtom ℝ qq4 (log qq6⁻¹))
   let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq85
   have qq89 := Cash.Proof.left1 _ _ _ _ _ qq79 (@Cash.Proof.azr ℝ qq4 qq22)
   have qq90 := @Cash.Proof.cLeaf ℝ qq4 qq85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq91 := Cash.Proof.both _ _ _ _ _ _ _ qq89 qq90 (@Cash.Proof.azr ℝ qq4 qq22)
   have qq92 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq39 qq87 (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq13) qq35 (@Cash.Proof.ajs ℝ qq4 qq88 qq81) qq91
   have qq93 := @Cash.L.weaken ℝ _ qq13 1 3 rfl (Cash.L.refute _ _ qq64)
   have qq94 := fun (qq84 : Cash.L.D qq86 3) => Cash.L.orClash _ _ _ _ qq92 qq93 qq84
   have qq95 := @Cash.L.unpackD ℝ qq4 qq86 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq94)
   have qq96 := Cash.Proof.hadd _ _ _ _ _ qq83 qq95 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq80 qq81 _ qq22 _ (@Cash.Proof.right1 ℝ _ qq22 qq75 qq81 _ qq22 qq72 (@Cash.Proof.azr ℝ qq4 qq22)) (@Cash.Proof.aj ℝ _ qq80 qq22))
     (@Cash.Proof.aj ℝ _ _ _))
   let qq97 := Cash.Proof.pre (rexp (v - w)) 1 Cash.Proof.eps
   have qq98 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq99 := Cash.Proof.pre v 1 Cash.Proof.eps
   have qq100 := @Cash.Proof.cLeaf ℝ qq4 qq99 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have qq101 := Cash.Proof.both _ _ _ _ _ _ _ qq98 qq100 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   let qq102 := Cash.Proof.pre w 1 Cash.Proof.eps
   have qq103 := @Cash.Proof.cLeaf ℝ qq4 qq102 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq104 := @Cash.Proof.cLeaf ℝ qq4 qq85 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   let qq105 := Cash.Proof.pre (rexp v)⁻¹ 1 Cash.Proof.eps
   let qq106 := Cash.Proof.pre (HR.rad K) 1 qq105
   have qq107 := @Cash.Proof.cLeaf ℝ qq4 qq106 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq108 := Cash.Proof.both _ _ _ _ _ _ _ qq107 qq104 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq109 := Cash.Proof.both _ _ _ _ _ _ _ qq108 qq103 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq110 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq109 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq102) rfl
   have qq112 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq106) (@Eq.refl Bool true)
   have qq113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq85) rfl
   let qq114 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq106
   have qq115 := @Cash.Proof.aj ℝ qq4 qq114 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq85)
   let qq116 := Cash.Proof.node qq114 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq85)
   have qq117 := @Cash.Proof.aj ℝ qq4 qq116 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq102)
   have qq118 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq112 qq113 qq115) qq111 qq117
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq97) rfl
   have qq120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq4 qq99) rfl
   have qq121 := Cash.Proof.mulL _ _ _ _ _ _ qq119 qq120 (@Cash.Proof.aj ℝ _ _ _)
   have qq122 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq97) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq99)) (Cash.Proof.node qq116 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq102))
   have qq123 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have qq124 := @Cash.Proof.cLeaf ℝ qq4 qq99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq125 := Cash.Proof.both _ _ _ _ _ _ _ qq123 qq124 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq126 := @Cash.Proof.cLeaf ℝ qq4 qq102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq127 := @Cash.Proof.cLeaf ℝ qq4 qq106 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have qq128 := @Cash.Proof.cLeaf ℝ qq4 qq85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq129 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq106
   let qq130 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq106
   have qq131 := @Cash.Proof.both ℝ _ qq129 qq88 qq130 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq85) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq127 qq128 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq132 := Cash.Proof.both _ _ _ _ _ _ _ qq131 qq126 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq133 := Cash.Proof.both _ _ _ _ _ _ _ qq125 qq132 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq134 := @Cash.Rules.div_rule ℝ qq4 (4 * HR.rad K) (rexp v)
   have qq135 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)
   have qq136 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) qq135 rfl
   have qq137 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 4) (@Cash.Proof.normAtom ℝ qq4 (HR.rad K)) qq136
   have qq138 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq105)
   have qq139 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) qq138 rfl
   have qq140 := @Cash.Proof.normMul ℝ _ (4 * HR.rad K) ((rexp v)⁻¹) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq105) qq130 qq137 (@Cash.Proof.normAtom ℝ qq4 ((rexp v)⁻¹)) qq139
   have qq141 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq97) rfl
   have qq142 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 (rexp (v - w))) qq141
   let qq143 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq97
   have qq144 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans qq134 qq140) qq142 (@Cash.Proof.ajs ℝ qq4 qq130 qq143)
   have qq145 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ w v _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNeg ℝ _ v _ _ (@Cash.Proof.normAtom ℝ _ v) qq124) (@Cash.Proof.ajs ℝ _ _ _)) qq144
     (@Cash.Proof.both ℝ _ _ _ qq143 qq130 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq143) (@Cash.Proof.ajs ℝ _ _ qq130) (@Cash.Proof.aj ℝ _ _ _))
   have qq146 := @Cash.Proof.cLeaf ℝ qq4 qq106 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   have qq147 := @Cash.Proof.cLeaf ℝ qq4 qq102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq148 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq102
   let qq149 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq102
   have qq150 := @Cash.Proof.both ℝ _ qq130 qq148 qq129 qq149 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq146 qq147 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq151 := @Cash.Proof.cLeaf ℝ qq4 qq97 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq152 := @Cash.Proof.cLeaf ℝ qq4 qq99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq153 := Cash.Proof.both _ _ _ _ _ _ _ qq151 qq152 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq154 := Cash.Proof.both _ _ _ _ _ _ _ qq153 qq150 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq155 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log (Nat.cast n))) (Cash.Proof.normNeg _ _ _ qq145 qq154) (@Cash.Proof.right1 ℝ _ _ _ qq88 _ _ (@Cash.Proof.right0 ℝ _ qq129 qq149 qq88 _ _
     (@Cash.Proof.ajs ℝ _ qq88 qq129) (@Cash.Proof.aj ℝ _ _ qq149)) (@Cash.Proof.aj ℝ _ _ _))
   let qq158 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq106
   have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq97) rfl
   have qq161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq99) rfl
   have qq162 := Cash.Proof.mulL _ _ _ _ _ _ qq160 qq161 (@Cash.Proof.aj ℝ _ _ _)
   have qq163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq102) rfl
   have qq164 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq106) rfl
   have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq85) rfl
   let qq166 := Cash.Proof.node qq129 qq88
   have qq167 := @Cash.Proof.mulL ℝ _ qq158 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq85) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq129 qq88 qq166 qq164 qq165 (@Cash.Proof.aj ℝ qq4 qq129 qq88)
   have qq168 := Cash.Proof.mulL _ _ _ _ _ _ qq167 qq163 (@Cash.Proof.aj ℝ qq4 qq166 qq149)
   let qq169 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq97
   have qq170 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq169 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq99)) (Cash.Proof.node qq166 qq149)
   have qq172 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ qq130 _ (@Cash.Proof.normOne ℝ _) (Eq.trans qq134 qq140) (@Cash.Proof.aj ℝ _ _ qq130)) qq142 (@Cash.Proof.left0 ℝ _ _ qq130 qq143 _ _ (@Cash.Proof.aj ℝ _ _ qq143)
     (@Cash.Proof.aj ℝ _ _ qq130))
   have qq173 := Eq.trans (@Cash.Rules.div_rule ℝ qq4 (Nat.cast n) qq6) (@Cash.Proof.normMul ℝ _ _ _ _ qq9 qq13 qq38 (@Cash.Proof.normAtom ℝ qq4 (qq6⁻¹)) qq35)
   have qq174 := @Cash.Proof.cLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq175 := @Cash.Proof.cLeaf ℝ qq4 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq174 qq175 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
   have qq177 := @Cash.Proof.normNeg ℝ _ (Nat.cast n / qq6) qq13 (Cash.Proof.node qq21 qq25) qq173 qq176
   let qq178 := Cash.Proof.node qq21 qq143
   have qq179 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq178
   have qq180 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq4 qq143 qq21) qq179
   have qq181 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq178) (Cash.Proof.node qq130 qq25)
   have qq182 := Cash.Proof.both _ _ _ _ _ _ _ qq180 (@Cash.Proof.aj ℝ qq4 qq130 qq25) qq181
   have qq183 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq172 qq177 qq182) r
   have qq184 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ w v qq148 _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNeg ℝ _ v _ _ (@Cash.Proof.normAtom ℝ _ v) qq124) (@Cash.Proof.ajs ℝ _ qq148 _)) qq70
     (@Cash.Proof.left0 ℝ _ _ qq148 qq74 _ _ (@Cash.Proof.ajs ℝ _ _ qq74) (@Cash.Proof.aj ℝ _ _ qq148))
   have qq185 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq184 (And.right (Cash.L.Rules.exp (w - v)))
   have qq186 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ qq148 _ qq149 _ _ _ (@Cash.Proof.both ℝ _ qq74 _ qq80 _ _ _ _ qq78 qq152 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq147 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (Cash.L.packD _ _ qq185)
   have qq187 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node (Cash.Proof.node qq80 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq99)) qq149) Cash.Proof.Kind.eq qq186
   have qq188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq102) rfl
   have qq189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq68) rfl
   have qq190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq99) rfl
   have qq191 := @Cash.Proof.aj ℝ qq4 qq74 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99)
   have qq192 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq74 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99)) qq148
   have qq193 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq189 qq190 qq191) qq188 qq192
   have qq194 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq183)) (Cash.Proof.heqMul _ _ _ qq187 qq193) (@Cash.Proof.both ℝ _ _ _ _ qq148 _ _ _ (@Cash.Proof.both ℝ _ _ qq178 qq74 _ _ _ _ (@Cash.Proof.aj ℝ _ _ qq74)
     (@Cash.Proof.aj ℝ _ qq178 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ qq130 qq25 qq148 _ _ (@Cash.Proof.ajs ℝ _ qq25 qq148) (@Cash.Proof.aj ℝ _ qq130 _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq195 := @Cash.Proof.right1 ℝ _ qq21 qq143 qq169 Cash.Proof.z qq21 qq123 (@Cash.Proof.azr ℝ qq4 qq21)
   have qq196 := @Cash.Proof.both ℝ _ qq169 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq99) qq178 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq99) qq21 Cash.Proof.z qq21 qq195 qq124 (@Cash.Proof.azr ℝ qq4 qq21)
   let qq197 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq74
   have qq198 := Cash.Proof.right1 _ _ _ _ _ qq196 (@Cash.Proof.aj ℝ qq4 qq197 qq21)
   have qq199 := @Cash.Proof.left0 ℝ _ qq129 qq88 qq130 Cash.Proof.z qq88 qq127 (@Cash.Proof.azl ℝ qq4 qq88)
   have qq200 := @Cash.Proof.right0 ℝ _ qq148 qq25 qq149 Cash.Proof.z qq25 qq126 (@Cash.Proof.azl ℝ qq4 qq25)
   let qq201 := Cash.Proof.node qq88 qq25
   have qq202 := @Cash.Proof.both ℝ _ qq166 qq149 qq130 (Cash.Proof.node qq148 qq25) qq88 qq25 qq201 qq199 qq200 (@Cash.Proof.aj ℝ qq4 qq88 qq25)
   have qq203 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.node qq197 qq21) qq201
   have qq205 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
   have qq206 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq23
   have qq207 := @Cash.Proof.both ℝ _ qq80 qq22 qq197 qq21 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq23 qq24 (Cash.Proof.right1 _ _ _ _ _ qq69 qq205) (@Cash.Proof.ajs ℝ qq4 qq22 qq21) qq206
   have qq208 := Cash.Proof.right0 _ _ _ _ _ qq90 (@Cash.Proof.azl ℝ qq4 qq25)
   have qq209 := Cash.Proof.both _ _ _ _ _ _ _ qq207 qq208 (@Cash.Proof.aj ℝ qq4 qq24 qq25)
   have qq212 := fun (qq1 : ¬log (Nat.cast n) ≤ w - v + (4 * HR.rad K / rexp v + 2 * rexp (v - w))) => have qq156 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq155 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq157 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq121 qq118 qq122) (Cash.L.negD _ _ 1 qq133 (Cash.L.packD _ _ qq156)) :); have qq159 := (@Cash.L.unpackD ℝ qq4
     (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq97) (Cash.Proof.leaf ⟨1, 0, 1⟩ qq99)) (Cash.Proof.node (Cash.Proof.node qq158 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq85)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq102))) Cash.Proof.Kind.gt
     (Cash.L.negD _ _ _ qq110 qq157) :); have qq171 := (Cash.Proof.hmul _ _ _ _ _ qq159 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq162 qq168 qq170) :);
     have qq204 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq171 qq194 (Cash.Proof.both _ _ _ _ _ _ _ qq198 qq202 qq203) :);
     have qq210 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq96 qq204 qq209 :); have qq211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq67 qq210 (@Cash.Proof.both ℝ _ _ qq12 qq24 qq25 _ _ _
     (@Cash.Proof.both ℝ _ _ _ _ qq23 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ qq9 _ qq21 qq22 _ _ _ qq174 qq27 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) qq175
     (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq211 :)
   exact Classical.byContradiction qq212)

set_option maxHeartbeats 4000000 in
/-- Descend to any large cube by finite radix exchange. -/
theorem descend {x : Batch P K} (h : Sealed ι b m w x)
    (le : v ≤ w) (big : 4 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, Sealed ι b m v y ∧ y.excess b m ≤ x.excess b m ∧
      x.e ≤ y.e + dimℚ K * (w-v + (4 * HR.rad K / exp v + 3 * exp (v-w))) := by
  obtain ⟨n,p,size,cost⟩ := radix (w := w) big
  obtain ⟨k,kbig⟩ := exists_nat_gt ((w+1)/exp (v-w))
  have wp : 0 < w := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1 qi2 _ _ _ _
                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                         let q3 := Cash.Proof.pre w 1 Cash.Proof.eps
                         have q4 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q5 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 w) q4
                         have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                         have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                         have q12 := @Cash.Proof.hpos ℝ q2 (⟨100000000, 0, 69314718⟩) rfl
                         have q13 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                         have q14 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q15 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                         have q16 := Cash.L.log2Upper _ _ q13 (Cash.Proof.left1 _ _ _ _ _ q14 q15)
                         have q17 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q18 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                         have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q18 rfl
                         have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.aj ℝ _ _ _)
                         have q21 := Cash.L.posScaleD _ _ _ 1 q12 q20 (Cash.L.packD _ _ q16)
                         have q22 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q21
                         have q23 := @Cash.Proof.hpos ℝ q2 (⟨2402265100367121, 0, 24999999⟩) rfl
                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨2402265100367121, 0, 24999999⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 138629436, 0⟩) q18 rfl
                         have q26 := Cash.Proof.mulL _ _ _ _ _ _ q24 q25 (@Cash.Proof.aj ℝ _ _ _)
                         let q28 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                         let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                         let q30 := Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps
                         let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                         have q32 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q33 := Cash.Proof.left0 _ _ _ _ _ q32 (@Cash.Proof.azl ℝ q2 q29)
                         have q34 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                         have q35 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q36 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q38 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q39 := Cash.Proof.both _ _ _ _ _ _ _ q32 q38 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q29 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q35) (@Cash.Proof.ajs ℝ _ q29 _))
                           (@HR.one_le_rad _ _ qi2)
                         have q41 := Cash.L.negD _ _ 6 q37 (Cash.L.negD _ _ 5 q39 (Cash.L.packD _ _ q40))
                         have q43 := fun (q27 : Cash.L.D q31 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q29) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q33 (@Cash.Proof.azr ℝ q2 q31) _ 1 5 _
                           (@Cash.L.topD ℝ q2 q29) q34 q41 q27 rfl
                         have q44 := @Cash.L.unpackD ℝ q2 q31 Cash.Proof.Kind.ge (Cash.L.refute _ _ q43)
                         have q45 := @Cash.Proof.hpos ℝ q2 (⟨50000000, 0, 34657358⟩) rfl
                         have q46 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                         have q47 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                         have q48 := Cash.L.log2Lower _ _ q13 (Cash.Proof.left0 _ _ _ _ _ q46 q47)
                         have q49 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := Cash.Proof.both _ _ _ _ _ _ _ q46 q49 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q51 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q18 rfl
                         have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                         have q54 := Cash.L.posScaleD _ _ _ 2 q45 q53 (Cash.L.negD _ _ 1 q50 (Cash.L.packD _ _ q48))
                         have q55 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                         have q56 := Cash.Proof.both _ _ _ _ _ _ _ q35 q55 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q57 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q56 q54)
                         have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q59 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2402265100367121, 0, 24999999⟩) (⟨138629438, 0, 0⟩) q18 rfl
                         have q60 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ _ _ _)
                         have q61 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q44 (Cash.Proof.hmul _ _ _ _ _ q57 q23 q60) (@Cash.Proof.ajs ℝ _ q31 _)
                         let q62 := Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps
                         have q63 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (log (rexp v))) q63
                         let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                         let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q62
                         have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 v) q64 (@Cash.Proof.aj ℝ q2 q65 q66)
                         have q68 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 (And.right (Cash.L.Rules.exp v))
                         have q69 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q61 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q68)) (@Cash.Proof.both ℝ _ _ q31 q65 q66 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q65 _ _ (@Cash.Proof.aj ℝ _ _ q65)
                           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q31 q66) (@Cash.Proof.aj ℝ _ _ _))
                         have q70 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2402265100367121, 0, 24999999⟩) (⟨0, 2402265100367121, 24999999⟩) rfl
                         have q71 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 138629436, 0⟩) (⟨138629438, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q72 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q65
                         let q73 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q65
                         have q74 := Cash.Proof.both _ _ _ _ _ _ _ q70 (Cash.Proof.right0 _ _ _ _ _ q71 q72) (@Cash.Proof.azl ℝ q2 q73)
                         have q75 := @Cash.Proof.aj ℝ q2 q73 (Cash.Proof.node q31 q66)
                         have q76 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q22 q23 q26) q69 (Cash.Proof.right0 _ _ _ _ _ q74 q75)
                         let q78 := Cash.Proof.leaf ⟨4, 0, 0⟩ q28
                         let q79 := Cash.Proof.pre (Cash.L.Lg q78) 1 Cash.Proof.eps
                         let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
                         let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                         let q82 := Cash.Proof.node (Cash.Proof.node q80 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q81
                         have q83 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q28) rfl
                         have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                         have q85 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q86 := Cash.L.assemble _ _ _ _ _ _ q13 q13 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q84 q85
                         have q87 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q31
                         have q88 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q89 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                         have q90 := Cash.Proof.left1 _ _ _ _ _ q89 (@Cash.Proof.azr ℝ q2 q80)
                         have q91 := Cash.Proof.both _ _ _ _ _ _ _ q90 q88 (@Cash.Proof.azr ℝ q2 q80)
                         have q92 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q86 (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q29) (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q78) q83 q87 q91
                         have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) rfl
                         have q96 := fun (q94 : Cash.L.D q29 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q29) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q33
                           (@Cash.Proof.azr ℝ q2 q31) _ 1 5 _ q94 q34 q41 (@Cash.L.topD ℝ q2 q31) rfl
                         have q97 := @Cash.L.weaken ℝ _ q29 1 3 rfl (Cash.L.refute _ _ q96)
                         have q98 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q93 q97
                         have q99 := fun (q77 : Cash.L.D q82 3) => Cash.L.orClash _ _ _ _ q92 q98 q77
                         have q100 := @Cash.L.unpackD ℝ q2 q82 Cash.Proof.Kind.eq (Cash.L.refute _ _ q99)
                         have q101 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q102 := Cash.Proof.both _ _ _ _ _ _ _ q101 q5 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q103 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q104 := Cash.Proof.both _ _ _ _ _ _ _ q103 q4 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ w v _ _ _ (@Cash.Proof.normAtom ℝ q2 w) (@Cash.Proof.normNeg ℝ _ v q65 _ (@Cash.Proof.normAtom ℝ q2 v) q101)
                           (@Cash.Proof.ajs ℝ _ _ _)) le
                         have q106 := Cash.L.negD _ _ 6 q102 (Cash.L.negD _ _ 5 q104 (Cash.L.packD _ _ q105))
                         let q107 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)
                         let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q3
                         have q109 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node q107 q108) Cash.Proof.Kind.ge q106
                         let q111 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                         have q112 := @Cash.Proof.cLeaf ℝ q2 q111 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q113 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.azr ℝ q2 q78)
                         have q114 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) q93 (Cash.L.refute _ _ q96)
                         have q115 := @Cash.L.topD ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q111)
                         have q116 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                         have q117 := @Cash.Proof.cLeaf ℝ q2 q111 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 4) (@Cash.Proof.normAtom ℝ q2 (HR.rad K)) q83
                         have q120 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                         have q121 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q111) (Cash.Proof.leaf ⟨0, 4, 0⟩ q28)
                         have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp v)) (Cash.Proof.normNeg _ _ _ q119 q120) q121
                         have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 big
                         have q124 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) rfl
                         have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q2 q111) rfl
                         have q126 := @Cash.Proof.aj ℝ q2 q29 (Cash.Proof.leaf ⟨0, 1, 3⟩ q111)
                         have q127 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126) (Cash.L.negD _ _ 5 q118 (Cash.L.packD _ _ q123))
                         have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q111) rfl
                         have q129 := @Cash.Proof.aj ℝ q2 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
                         have q130 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q93 q128 q129) q127
                         have q132 := fun (q110 : Cash.L.D (Cash.Proof.node q80 q66) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q78) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                           (@Cash.Proof.normAtom ℝ q2 (log (rexp v)))) q113 (@Cash.Proof.left1 ℝ _ q80 q66 _ _ q80 (@Cash.Proof.cLeaf ℝ _ q62 _ _ rfl) (@Cash.Proof.azr ℝ q2 q80)) _ _ _ _ q114 q115 q130 q110 rfl
                         have q133 := @Cash.Proof.cLeaf ℝ q2 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q134 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q135 := Cash.Proof.both _ _ _ _ _ _ _ q133 q134 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q136 := @Cash.L.unpackD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q79) (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q135 (Cash.L.refute _ _ q132))
                         have q137 := Cash.Proof.hadd _ _ _ _ _ q109 q136 (@Cash.Proof.both ℝ _ q107 q108 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q107 _) (@Cash.Proof.aj ℝ _ q108 _) (@Cash.Proof.aj ℝ _ _ _))
                         have q138 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                         have q139 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107
                         have q140 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q133 q138) q139
                         let q141 := Cash.Proof.node q108 (Cash.Proof.leaf ⟨1, 0, 0⟩ q62)
                         have q142 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q107) (Cash.Proof.node q81 q141)
                         have q143 := Cash.Proof.both _ _ _ _ _ _ _ q140 (@Cash.Proof.aj ℝ q2 q81 q141) q142
                         have q144 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q100 q137 q143
                         have q145 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q146 := Cash.Proof.both _ _ _ _ _ _ _ q145 (@Cash.Proof.right1 ℝ _ q108 _ q66 _ q108 q134 (@Cash.Proof.azr ℝ _ q108)) (@Cash.Proof.azl ℝ q2 q108)
                         have q147 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                         have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q101 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                         have q149 := Cash.Proof.both _ _ _ _ _ _ _ q148 q146 (@Cash.Proof.azl ℝ q2 q108)
                         have q150 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q76 q144 q149
                         have q152 := fun (q1 : ¬0 < w) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.negD _ _ 6 q4 (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q9)) :);
                           have q11 := (@Cash.L.unpackD ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3) Cash.Proof.Kind.ge q10 :); have q151 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q11 q150 q5 :); (Cash.Proof.hfalse q151 :)
                         exact Classical.byContradiction q152)
  have : NeZero k := ⟨by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          let q3 : ℝ := Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps
                          have q4 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                          let q6 := rexp (v - w)
                          let q7 := Cash.Proof.pre q6⁻¹ 1 Cash.Proof.eps
                          let q8 := Cash.Proof.pre w 1 q7
                          let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                          let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                          let q11 := Cash.Proof.node q9 q10
                          have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q7) rfl
                          have q13 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q7)
                          have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                          let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
                          have q16 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15 q10 q10 q9 q11 q12 q14 (@Cash.Proof.ajs ℝ q2 q10 q9)
                          have q18 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q19 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q18
                          have q20 := Cash.Proof.left0 _ _ _ _ _ q18 (@Cash.Proof.azl ℝ q2 q15)
                          have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 w) q21 (@Cash.Proof.azr ℝ q2 q15)
                          have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 wp
                          have q24 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                          have q26 := fun (q17 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q15) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q15) q19 q20
                            (@Cash.Proof.azr ℝ _ _) 1 2 _ _ (Cash.L.packD _ _ q23) (Cash.L.negD _ _ 1 q18 q24) q17 (@Cash.L.topD ℝ _ _) rfl
                          have q28 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q6))
                          have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (q6⁻¹)) q30 (@Cash.Proof.azr ℝ q2 q10)
                          have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q6 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q6) q36
                          have q38 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q6 1 Cash.Proof.eps))
                          have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q37 q38
                          have q41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q6) q21 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v - w)))
                          have q43 := fun (q35 : q6 ≤ 0) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q35 :); have q42 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q40) (Cash.L.negD _ _ 1 q36 (Cash.L.packD _ _ q41)) :);
                            (Cash.L.botD _ q42 :)
                          have q44 := fun (q27 : Cash.L.D q10 6) => have q34 := (fun (q29 : 0 < q6⁻¹) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 q29 :); have q33 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q32) q27 :);
                            (Cash.L.botD _ q33 :) :); (Or.elim (And.left q28) q34 q43 :)
                          have q46 := fun (q5 : Cash.L.D q11 6) => Cash.L.Product.conflict _ _ _ q16 _ _ _ (Cash.L.refute _ _ q26) (Cash.L.refute _ _ q44) q5 rfl
                          have q47 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q48 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) q48
                          have q50 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                          have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q2) q49 q50
                          have q54 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (w + 1) q6) (@Cash.Proof.normMul ℝ _ _ _ _ q10 q11 (@Cash.Proof.normAdd ℝ _ w _ q15 _ _ (@Cash.Proof.normAtom ℝ q2 w) (@Cash.Proof.normOne ℝ _)
                            (@Cash.Proof.ajs ℝ _ q15 _)) (@Cash.Proof.normAtom ℝ q2 (q6⁻¹)) q16)
                          have q55 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q56 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q57 := @Cash.Proof.both ℝ _ q9 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q58 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast k)) (Cash.Proof.normNeg _ _ _ q54 q57) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q58 kbig
                          have q60 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q61 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q62 := Cash.Proof.both _ _ _ _ _ _ _ q48 q61 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q63 := Cash.Proof.both _ _ _ _ _ _ _ q60 q62 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q64 := Cash.Proof.left0 _ _ _ _ _ q47 (@Cash.Proof.azl ℝ q2 q10)
                          have q65 := @Cash.Proof.left1 ℝ _ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q3) q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) q10 q11 q64 (@Cash.Proof.aj ℝ q2 q9 q10)
                          let q66 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 Cash.Proof.eps
                          have q67 := @Cash.Proof.cLeaf ℝ q2 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps)
                          have q69 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.azr ℝ q2 q68)
                          have q70 := @Cash.L.topD ℝ q2 (Cash.Proof.node q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ q66))
                          have q72 := fun (q1 : ¬k ≠ 0) => have q52 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.eq k 0 (Classical.byContradiction q1) :); have q53 := (Cash.L.packD _ _
                            (Cash.Proof.certify _ _ _ _ q51 q52) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q11) q4 q65 q69 _ 4 2 _ (Cash.L.refute _ _ q46) (Cash.L.negD _ _ 4 q47 q53)
                                                                        (Cash.L.negD _ _ 1 q63 (Cash.L.packD _ _ q59)) q70 (@Eq.refl Bool true) :)
                          exact Classical.byContradiction q72)⟩
  have copy := x.copy_spread (Equiv.refl (x.I × Fin k))
  obtain ⟨y,yok,c,e⟩ := move (h.copy copy) (by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 _ _ _ _
                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q5 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                let q6 := Cash.Proof.leaf ⟨4, 0, 0⟩ q5
                                                let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                let q9 := Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps
                                                let q10 := Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                let q11 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                                have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q13 := Cash.Proof.left1 _ _ _ _ _ q12 (@Cash.Proof.azr ℝ q4 q6)
                                                have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                have q16 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q14 (@Cash.L.topD ℝ q4 q15)
                                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q18 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q17 q18
                                                have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (And.left (Cash.L.Rules.exp w))
                                                have q21 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q21
                                                have q23 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) q23
                                                have q25 := @Cash.Proof.aj ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                have q27 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                have q29 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 3⟩ q11)
                                                have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                                let q36 := Cash.Proof.pre (log (rexp v)) 1 Cash.Proof.eps
                                                have q37 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp v))) q37
                                                have q39 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                                have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 v) q38 q39
                                                have q41 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 (And.right (Cash.L.Rules.exp v))
                                                have q42 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp w))) q42
                                                let q44 := Cash.Proof.pre w 1 Cash.Proof.eps
                                                have q45 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) q43 q45
                                                have q47 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q46 (And.right (Cash.L.Rules.exp w))
                                                have q48 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q49 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q51 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q50 (Cash.L.packD _ _ q47))
                                                have q52 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q41)) q51 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
                                                  (@Cash.Proof.aj ℝ _ _ _))
                                                let q54 := Cash.Proof.pre (rexp v) 1 Cash.Proof.eps
                                                have q55 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q56 := Cash.Proof.left1 _ _ _ _ _ q55 (@Cash.Proof.azr ℝ q4 q6)
                                                have q58 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q59 := Cash.Proof.left0 _ _ _ _ _ q58 (@Cash.Proof.azl ℝ q4 q15)
                                                have q60 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                have q61 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q62 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q64 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q65 := Cash.Proof.both _ _ _ _ _ _ _ q58 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q15 _ _ (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                  (@Cash.Proof.normOne ℝ _) q61) (@Cash.Proof.ajs ℝ _ q15 _)) (@HR.one_le_rad _ _ qi2)
                                                have q67 := Cash.L.negD _ _ 6 q63 (Cash.L.negD _ _ 5 q65 (Cash.L.packD _ _ q66))
                                                have q69 := fun (q57 : Cash.L.D q15 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q59
                                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q57 q60 q67 (@Cash.L.topD ℝ _ _) rfl
                                                have q70 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q14 (Cash.L.refute _ _ q69)
                                                have q71 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54)
                                                have q72 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                have q73 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q75 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                have q76 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨0, 4, 0⟩ q5)
                                                have q77 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp v)) (Cash.Proof.normNeg _ _ _ q22 q75) q76
                                                have q78 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q77 big
                                                have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                have q80 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 3⟩ q54)
                                                have q81 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q79 q80) (Cash.L.negD _ _ 5 q74 (Cash.L.packD _ _ q78))
                                                have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
                                                have q83 := @Cash.Proof.aj ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q54)
                                                have q84 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q14 q82 q83) q81
                                                have q86 := fun (q53 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6)
                                                  (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (log (rexp v)))) q56 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ q36 _ _ rfl)
                                                  (@Cash.Proof.azr ℝ _ q8)) _ _ _ _ q70 q71 q84 q53 rfl
                                                have q87 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q88 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q90 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q89 (Cash.L.refute _ _ q86))
                                                have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q92 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q94 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre v 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q95 := Cash.Proof.both _ _ _ _ _ _ _ q94 q49 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ w v _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normNeg ℝ _ v _ _ (@Cash.Proof.normAtom ℝ q4 v) q91)
                                                  (@Cash.Proof.ajs ℝ _ _ _)) le
                                                have q97 := Cash.L.negD _ _ 6 q93 (Cash.L.negD _ _ 5 q95 (Cash.L.packD _ _ q96))
                                                have q98 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre v 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)) Cash.Proof.Kind.ge q97
                                                have q99 := Cash.Proof.hadd _ _ _ _ _ q90 q98 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                have q100 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q52 q99 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q91 (@Cash.Proof.ajs ℝ _ _ _)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q88 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _))
                                                have q102 := fun (q1 : ¬4 * HR.rad K ≤ rexp w) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q22 q24 q25) (Cash.Proof.negLE _ _ _ q1) :);
                                                  have q30 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q27 q28 q29) (Cash.L.packD _ _ q26) :); have q32 := (Cash.L.posScaleD _ _ _ _
                                                  (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q14 q31 q25) q30 :); have q34 := (fun (q3 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                  (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q13 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8
                                                  (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) _ 1 _ _ q16 (Cash.L.packD _ _ q20) q32 q3 rfl :); have q35 := (@Cash.L.unpackD ℝ q4 q10 Cash.Proof.Kind.gt
                                                  (Cash.L.refute _ _ q34) :); have q101 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q35 q100 (@Cash.Proof.both ℝ _ q8 _ _ _ _ _ _ q87 q48 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                                  (Cash.Proof.hfalse q101 :)
                                                exact Classical.byContradiction q102)) p size
  refine ⟨y,yok,c.trans (copy_excess copy),?_⟩
  rw [←copy.e]
  apply e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left _ (by positivity)))
  have l : (w+1)/k ≤ exp (v-w) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := rexp (v - w)
                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                      let q4 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                      have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log q2)) q5
                                      let q7 := Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps
                                      have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log q2⁻¹)) q8
                                      let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
                                      let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                      have q12 := Cash.Proof.normSub _ _ _ _ _ q6 q9 (@Cash.Proof.ajs ℝ q3 q10 q11)
                                      have q13 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.eq _ _ _ q12 (And.right (And.right (Cash.L.Rules.inv q2)))
                                      have q14 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q15 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                      let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                      have q18 := @Cash.Proof.both ℝ _ q11 q10 q16 q17 Cash.Proof.z Cash.Proof.z Cash.Proof.z q14 q15 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q19 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q16 q17) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q18 (Cash.L.packD _ _ q13))
                                      let q21 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                      let q22 := Cash.Proof.pre w 1 q21
                                      let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                      let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
                                      let q25 := Cash.Proof.node q23 q24
                                      let q26 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                                      let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
                                      let q28 := Cash.Proof.pre (log (Nat.cast k)) 1 Cash.Proof.eps
                                      let q29 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
                                      have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q31 := Cash.Proof.left0 _ _ _ _ _ q30 (@Cash.Proof.azl ℝ q3 q25)
                                      have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q21) rfl
                                      have q34 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q21)
                                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                      let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)
                                      have q37 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q36 q24 q24 q23 q25 q33 q35 (@Cash.Proof.ajs ℝ q3 q24 q23)
                                      let q39 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q36
                                      have q40 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q41 := Cash.L.linkNeg _ _ _ (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q40
                                      have q42 := Cash.Proof.left0 _ _ _ _ _ q40 (@Cash.Proof.azl ℝ q3 q36)
                                      have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q44 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 w) q43 (@Cash.Proof.azr ℝ q3 q36)
                                      have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q44 wp
                                      have q46 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                      have q48 := fun (q38 : Cash.L.D q39 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q36) q41 q42 (@Cash.Proof.azr ℝ _ _) 1 2 _ _ (Cash.L.packD _ _ q45)
                                        (Cash.L.negD _ _ 1 q40 q46) q38 (@Cash.L.topD ℝ _ _) rfl
                                      have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q2))
                                      have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q52 (@Cash.Proof.azr ℝ q3 q24)
                                      let q58 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                      have q59 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q59
                                      have q61 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
                                      have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q60 q61
                                      have q64 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q43 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (v - w)))
                                      have q66 := fun (q57 : q2 ≤ 0) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 q57 :); have q65 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q63) (Cash.L.negD _ _ 1 q59
                                        (Cash.L.packD _ _ q64)) :); (Cash.L.botD _ q65 :)
                                      have q67 := fun (q49 : Cash.L.D q24 6) => have q56 := (fun (q51 : 0 < q2⁻¹) => have q54 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q53 q51 :); have q55 := (Cash.L.intersect _ 1 _
                                        (Cash.L.packD _ _ q54) q49 :); (Cash.L.botD _ q55 :) :); (Or.elim (And.left q50) q56 q66 :)
                                      have q69 := fun (q32 : Cash.L.D q25 6) => Cash.L.Product.conflict _ _ _ q37 _ _ _ (Cash.L.refute _ _ q48) (Cash.L.refute _ _ q67) q32 rfl
                                      have q70 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps))
                                      have q71 := @Cash.Proof.ajs ℝ q3 q36 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                      have q72 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 w) (@Cash.Proof.normOne ℝ q3) q71
                                      have q73 := Cash.Proof.normMul _ _ _ _ _ q72 (@Cash.Proof.normAtom ℝ q3 (q2⁻¹)) q37
                                      have q74 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (w + 1) q2) q73
                                      have q75 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q76 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q77 := @Cash.Proof.both ℝ _ q23 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) Cash.Proof.z Cash.Proof.z Cash.Proof.z q75 q76 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) (Cash.Proof.normNeg _ _ _ q74 q77) (@Cash.Proof.aj ℝ _ _ _)
                                      have q79 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q78 kbig
                                      have q80 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q81 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q82 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q83 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q22) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) q23 q24 Cash.Proof.z Cash.Proof.z Cash.Proof.z q81 q82 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q86 := fun (q20 : Cash.L.D (Cash.Proof.node q27 q29) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q25) (@Cash.L.linkGiven ℝ _ _ _ _ _
                                        (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) q31 (@Cash.Proof.left1 ℝ _ q27 q29 _ _ q27 (@Cash.Proof.cLeaf ℝ _ q28 _ _ rfl) (@Cash.Proof.azr ℝ _ q27)) _ _ 2 _ (Cash.L.refute _ _ q69) q70
                                        (Cash.L.negD _ _ 1 q84 (Cash.L.packD _ _ q79)) q20 rfl
                                      have q87 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q88 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q89 := Cash.Proof.both _ _ _ _ _ _ _ q87 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
                                      have q91 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q90 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q89 (Cash.L.refute _ _ q86))
                                      let q93 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
                                      let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
                                      let q95 := Cash.Proof.node (Cash.Proof.node q16 q90) q94
                                      have q96 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ q24 (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (q2⁻¹))) (@Cash.Proof.normAtom ℝ q3
                                        (log q2⁻¹))
                                      have q97 := @Cash.Proof.left0 ℝ _ q11 q27 q16 Cash.Proof.z q27 q14 (@Cash.Proof.azl ℝ q3 q27)
                                      have q98 := @Cash.Proof.cLeaf ℝ q3 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q99 := @Cash.Proof.both ℝ _ (Cash.Proof.node q11 q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) q16 q94 q27 Cash.Proof.z q27 q97 q98 (@Cash.Proof.azr ℝ q3 q27)
                                      have q100 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q39) q96 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q25) q37 (@Cash.Proof.ajs ℝ q3 q94 q16) q99
                                      have q101 := @Cash.L.weaken ℝ _ q25 1 3 rfl (Cash.L.refute _ _ q69)
                                      have q102 := @Cash.Proof.cLeaf ℝ q3 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q103 := Cash.Proof.both _ _ _ _ _ _ _ q8 q102 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q104 := @Cash.Proof.cLeaf ℝ q3 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q105 := @Cash.Proof.both ℝ _ (Cash.Proof.node q16 q90) q94 (Cash.Proof.node q11 q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93) Cash.Proof.z Cash.Proof.z Cash.Proof.z q103 q104
                                        (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q107 := fun (q92 : Cash.L.D q95 3) => Cash.L.orClash _ _ _ _ q100 q101 (Cash.L.negD _ _ _ q105 q92)
                                      have q108 := @Cash.L.unpackD ℝ q3 q95 Cash.Proof.Kind.eq (Cash.L.refute _ _ q107)
                                      have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q93) (@Eq.refl Bool true)
                                      have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) (@Eq.refl Bool true)
                                      have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q26) rfl
                                      have q112 := @Cash.Proof.mulL ℝ _ q16 q90 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11 q27 (Cash.Proof.node q11 q27) q110 q111 (@Cash.Proof.aj ℝ q3 q11 q27)
                                      have q113 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q11 q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q93)
                                      have q114 := Cash.Proof.heqMul _ _ _ q108 (Cash.Proof.mulL _ _ _ _ _ _ q112 q109 q113)
                                      have q115 := Cash.Proof.hadd _ _ _ _ _ q91 q114 (@Cash.Proof.both ℝ _ q90 _ _ _ q11 _ _ (@Cash.Proof.right1 ℝ _ q11 q27 q90 _ q11 q102 (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.ajs ℝ _ _ _)
                                        (@Cash.Proof.aj ℝ _ q11 _))
                                      have q116 := And.right (And.right (Cash.L.Rules.inv (Nat.cast k)))
                                      have q117 := @Cash.Proof.cLeaf ℝ q3 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q118 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (Nat.cast k))) q117
                                      let q119 := Cash.Proof.pre (log (Nat.cast k)⁻¹) 1 Cash.Proof.eps
                                      have q120 := @Cash.Proof.cLeaf ℝ q3 q119 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q121 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (Nat.cast k)⁻¹)) q120
                                      have q122 := @Cash.Proof.ajs ℝ q3 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q119)
                                      have q123 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q118 q121 q122) q116
                                      have q124 := @Cash.Proof.cLeaf ℝ q3 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q125 := Cash.Proof.both _ _ _ _ _ _ _ q124 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      let q126 := Cash.Proof.leaf ⟨1, 0, 0⟩ q119
                                      have q127 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q126 (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q125 (Cash.L.packD _ _ q123))
                                      have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q119) rfl
                                      have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q28) rfl
                                      have q130 := Cash.Proof.mulL _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ _ _ q29)
                                      let q132 : ℝ := Cash.Proof.pre (Nat.cast k)⁻¹ 1 Cash.Proof.eps
                                      let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q132)
                                      let q134 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
                                      let q135 := Cash.Proof.node q133 q134
                                      let q136 := Cash.Proof.pre (Cash.L.Lg q135) 1 Cash.Proof.eps
                                      let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q136
                                      let q138 := Cash.Proof.node (Cash.Proof.node q94 q126) q137
                                      have q139 := Cash.Proof.invOther _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q3 (Nat.cast k)) (@Cash.Proof.normAtom ℝ q3 ((Nat.cast k)⁻¹))
                                      have q140 := Cash.L.linkGiven _ _ _ q139 (@Cash.Proof.normAtom ℝ q3 (log (Nat.cast k)⁻¹))
                                      have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q132) rfl
                                      have q142 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q132)
                                      have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q142 rfl
                                      have q144 := Cash.Proof.mulL _ _ _ _ _ _ q141 q143 (@Cash.Proof.ajs ℝ q3 q134 q133)
                                      have q145 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q39) q140 (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q135) q144 (@Cash.Proof.aj ℝ q3 q94 q126)
                                        (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q94 q126 _ _ _ q98 q124 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
                                      have q148 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normAtom ℝ q3 (log q2))
                                      have q149 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q150 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) q134 (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) Cash.Proof.z q134 q149 (@Cash.Proof.azl ℝ q3 q134)
                                      have q151 := Cash.Proof.left1 _ _ _ _ _ q150 (@Cash.Proof.aj ℝ q3 q133 q134)
                                      let q152 := Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                                      have q153 := Cash.Proof.left0 _ _ _ _ _ q15 (@Cash.Proof.azl ℝ q3 q152)
                                      have q154 := @Cash.Proof.cLeaf ℝ q3 q136 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q155 := Cash.Proof.both _ _ _ _ _ _ _ q5 q154 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      let q156 := Cash.Proof.node q17 q137
                                      have q163 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q119) q29 q126 Cash.Proof.z q29 q124 (@Cash.Proof.azl ℝ q3 q29)
                                      have q164 := Cash.Proof.right1 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q3 q94 q29)
                                      have q165 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q94 q29) q137
                                      have q173 := Cash.Proof.both _ _ _ _ _ _ _ q8 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                      have q175 := fun (q1 : ¬(w + 1) / Nat.cast k ≤ q2) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 q135 _ _ (@Eq.trans ℝ _ _ q135
                                        (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ q39 q134 q135 q72 (@Cash.Proof.normAtom ℝ q3 ((Nat.cast k)⁻¹)) q144)) q60 (@Cash.Proof.left1 ℝ _ q133 q134 _ _ _
                                        (@Cash.Proof.ajs ℝ _ q134 _) (@Cash.Proof.aj ℝ _ q133 _))) (Cash.Proof.negLE _ _ _ q1) :); have q158 := (fun (q146 : Cash.L.D q135 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                        (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q135) q148 q151 q153 _ 1 1 7 q146 (Cash.L.packD _ _ q64) (Cash.L.packD _ _ q147) (Cash.L.negD _ _ _ q155 (@Cash.L.topD ℝ q3 q156)) (@Eq.refl Bool true) :);
                                        have q159 := (@Cash.L.weaken ℝ _ q135 1 3 rfl (Cash.L.refute _ _ q158) :); have q161 := (fun (q131 : Cash.L.D q138 3) => Cash.L.orClash _ _ _ _ q145 q159 (@Cash.L.negD ℝ _ q138 _ 3
                                        (@Cash.Proof.both ℝ _ _ q137 _ q152 _ _ _ (@Cash.Proof.both ℝ _ q94 q126 _ _ _ _ _ q104 q120 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q154 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q131) :);
                                        have q162 := (@Cash.L.unpackD ℝ q3 q138 Cash.Proof.Kind.eq (Cash.L.refute _ _ q161) :); have q166 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q127 q130) q162
                                        (Cash.Proof.right0 _ _ _ _ _ q164 q165) :); have q169 := (fun (q167 : Cash.L.D q156 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q135) q148 q151 q153 _ 1 1 6
                                        (@Cash.L.topD ℝ q3 q135) (Cash.L.packD _ _ q64) (Cash.L.packD _ _ q147) (@Cash.L.negD ℝ _ q156 _ 5 q155 q167) rfl :); have q170 := (@Cash.L.unpackD ℝ q3 (Cash.Proof.node q10 q152) Cash.Proof.Kind.gt
                                        (Cash.L.negD _ _ _ q155 (Cash.L.refute _ _ q169)) :); have q171 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q166 q170 (@Cash.Proof.right1 ℝ _ q10 q152 _ _ _
                                        (@Cash.Proof.left1 ℝ _ _ q137 q152 _ _ q154 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ q10 _)) :); have q172 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q115 q171
                                        (@Cash.Proof.both ℝ _ q11 _ q10 _ _ _ _ (@Cash.Proof.aj ℝ _ q11 q10) (@Cash.Proof.both ℝ _ _ _ q94 q29 _ _ _ q98 q117 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) :);
                                        have q174 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q19 q172 q173 :); (Cash.Proof.hfalse q174 :)
                                      exact Classical.byContradiction q175)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _ _ _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q6 := fun (q1 : ¬log (Nat.cast n) + (w + 1) / Nat.cast k ≤ w - v + (4 * HR.rad K / rexp v + 3 * rexp (v - w))) =>
     have q4 : ((w - v + (4 * HR.rad K / rexp v + 3 * rexp (v - w))) : ℝ) < (log (Nat.cast n) + (w + 1) / Nat.cast k) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination l + cost + q4 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q6)

end Sealed

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
