-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Analytic.DES.Scale

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.DES

open Real NumberField Module DeskTheory Sharp Analytic Filter

open Tally Zeta

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  {S : Scene} {P : Setup F S}

def baseW (K : Type) [Field K] [NumberField K] (w : ℝ) :=
  d K * (w - rdLog K/2)

structure CoarseItem (ι : K →+* F) (C w i : ℝ) (n : ℕ)
    (A : Band) (x : Batch P K) : Prop where
  close : Close A i
  cube : x.Cube (w+i)
  tag : x.Tagged ι (shift A i) n
  entropy : baseW K (w+i) - n * (shift A i).ell - exp (-i) ≤ x.e
  excess : x.excess (shift A i) n ≤ C * n^2 * exp (-i) * i

variable {ι : K →+* F}

lemma items (h : Coarse P ι) :
    ∃ C L : ℝ, 0 ≤ C ∧ 2 ≤ L ∧ ∀ i ≥ L, ∀ n, Dyad i n →
      ∀ᶠ w in atTop, ∃ A, ∃ x : Batch P K, CoarseItem ι C w i n A x := by
  obtain ⟨C,h⟩ := h
  obtain ⟨L,h⟩ := eventually_atTop.1 ((eventually_ge_atTop 2).and h)
  refine ⟨|C|,L,abs_nonneg _,(h L le_rfl).1,?_⟩
  intro i hi n hn
  filter_upwards [(tendsto_atTop_add_const_right _ i tendsto_id).eventually
    ((h i hi).2 n hn.1 hn.2.1 hn.2.2)] with w hw
  obtain ⟨B,x,ha,hb,c,t,e,f⟩ := hw
  refine ⟨shift B (-i), x, close_shift ha hb, c, ?_, ?_, ?_⟩ <;>
    rw [shift_comp, add_neg_cancel,shift_zero]
  · exact t
  · exact e
  · have : 0 ≤ i := by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1 qi2 qi3 qi4 _
                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q3
                        have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q4 q5
                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (And.left (h _ hi))
                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                        have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q8
                        have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q10
                        have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                        have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                        have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                        have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q20 := fun (q1 : ¬0 ≤ i) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 q15 :);
                          have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :); (Cash.Proof.hfalse q19 :)
                        exact Classical.byContradiction q20)
    exact f.trans (by gcongr; exact le_abs_self _)

/-- Low entropy deviation factor. -/
def dev (w : ℝ) (x : Batch P K) := 1 + |x.e - d K * w|

lemma dev_ge (w : ℝ) (x : Batch P K) : 1 ≤ dev w x := by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 qi3 qi4
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q3 := And.left (@Cash.Rules.abs_rule ℝ q2 (Batch.e x - d K * w))
                                                          have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                                          have q5 := @Cash.Proof.normAtom ℝ q2 (|Batch.e x - d K * w|)
                                                          have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q5 (@Cash.Proof.aj ℝ _ _ _)
                                                          have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |Batch.e x - d K * w| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q9 := Cash.Proof.both _ _ _ _ _ _ _ q7 q8 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                          have q10 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |Batch.e x - d K * w| 1 Cash.Proof.eps))
                                                          have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q6 q9) (Cash.Proof.right0 _ _ _ _ _ q7 q10)
                                                          have q14 := fun (q1 : ¬1 ≤ dev w x) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Cash.Proof.negLE _ _ _ q1) :);
                                                            (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q4 q12 q8) :)
                                                          exact Classical.byContradiction q14)

/-- Error constants. -/
def guardFee (K : Type) [Field K] [NumberField K] (C D M : ℝ) :=
  d K * C + D * (1 + d K + d K * |rdLog K|) + D*M*(1+2*d K)

def debited (A : Band) (n : ℕ) (U : ℝ) :=
  n * A.ell * (U - south n A)

lemma low_price (x : Batch P K) (A : Band) (n : ℕ) (U : ℝ) (h : south n A ≤ U) :
    d K * point (U/d K) x - debited A n U ≤
      d K * x.excess A n - (U - south n A) * x.e := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := d K * Batch.excess x A n - (U - south n A) * Batch.e x
   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) q4 q5
   have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 (@Cash.Rules.natNonneg ℝ q3 n)
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q9 := Cash.Proof.pre (Band.ell A) 1 Cash.Proof.eps
   have q10 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Band.ell A)) q8 q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 (Band.ell_pos A)
   have q13 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q9)
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
   have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q15) rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q3 (Band.mu A)) q16
   have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 U) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs ℝ _ _ _)
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 h
   have q21 := Cash.Proof.preR (Band.mu A) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q9)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 q21) rfl
   have q23 := Cash.Proof.preR U _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q9)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q23) rfl
   let q25 := Cash.Proof.pre (Nat.cast n) 2 (Cash.Proof.pre (Band.mu A) 1 q9)
   let q26 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
   let q27 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre U 1 q9)
   let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q29 := Cash.Proof.mulR _ _ _ _ _ _ q22 q24 (@Cash.Proof.ajs ℝ q3 q26 q28)
   have q30 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q12 q14) q20 q29
   have q32 := @to_charZero _ _ qi4
   let q33 : ℝ := Nat.cast (finrank ℚ K)
   let q34 := Cash.Proof.pre q33 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q33) q35
   let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q36 (@Cash.Proof.azl ℝ q3 q37)
   have q40 := fun (q31 : q33 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q38 q31
   let q42 := q33⁻¹
   have q43 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q42 1 Cash.Proof.eps)
   have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q33 _ _ _ 1 q43) (@Eq.refl Bool true)
   have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q33) (@Cash.Proof.normAtom ℝ q3 q42) q44
   have q46 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q33 1 (Cash.Proof.pre q42 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q45 q46) (@Cash.Proof.aj ℝ _ _ _)
   have q49 := fun (q41 : q33 * q42 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q41
   have q50 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 q33))
   have q52 := @Cash.Proof.cLeaf ℝ q3 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q33 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q33) q8 (@Cash.Proof.azr ℝ _ _)) (@d_pos _ _ qi4)
   have q55 := fun (q51 : Cash.Proof.Holds Cash.Proof.Kind.eq q37) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q51 q53 q52)
   have q56 := Or.resolve_left (Or.imp q40 q49 (And.right (And.right q50))) q55
   let q57 := Cash.Proof.pre (Batch.e x) 1 (Cash.Proof.pre U 1 Cash.Proof.eps)
   have q58 := Cash.Proof.preL q42 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q57)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q33 _ _ _ 1 q58) (@Eq.refl Bool true)
   let q60 := Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps
   have q61 := Cash.Proof.preL q42 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q60)
   have q62 := Cash.Proof.preR (Nat.cast n) _ _ _ 1 (Cash.Proof.preR (Band.mu A) _ _ _ 1 q61)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q33 _ _ _ 1 q62) rfl
   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q59 q63 (@Cash.Proof.ajs ℝ _ _ _)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q57) rfl
   let q66 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (Band.mu A) 1 q60)
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q3 q66) (@Eq.refl Bool true)
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q70 := Cash.Proof.mulR _ _ _ _ _ _ q65 q67 (@Cash.Proof.aj ℝ q3 q68 q69)
   let q71 := Cash.Proof.node q68 q69
   let q72 := Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (Band.mu A) 1 (Cash.Proof.pre q42 1 q60))
   let q73 := Cash.Proof.pre q33 1 q72
   let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q73
   let q75 := Cash.Proof.pre q42 1 q57
   let q76 := Cash.Proof.pre q33 1 q75
   let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q76
   let q78 := Cash.Proof.node q74 q77
   have q79 := Cash.Proof.mulL _ _ _ _ _ _ q70 q64 (@Cash.Proof.aj ℝ q3 q71 q78)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q57) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q66) (@Eq.refl Bool true)
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q57
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
   have q84 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ q3 q82 q83)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q73) (@Eq.refl Bool true)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q76) (@Eq.refl Bool true)
   let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q73
   let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
   have q89 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ q3 q87 q88)
   let q90 := Cash.Proof.node q82 q83
   have q91 := @Cash.Proof.aj ℝ q3 q90 (Cash.Proof.node q87 q88)
   have q92 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q56 q79) (Cash.Proof.mulL _ _ _ _ _ _ q84 q89 q91)
   have q93 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre U 1 Cash.Proof.eps)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q42 _ _ _ 1 q93) rfl
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 U) (@Cash.Proof.normAtom ℝ q3 q42) q94
   have q96 := Cash.Proof.preL q42 _ _ _ 1 (Cash.Proof.preR (Batch.e x) _ _ _ 1 q93)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 U q33) q95) (@Cash.Proof.normAtom ℝ q3 (Batch.e x)) q97
   have q99 := @Cash.Proof.cLeaf ℝ q3 q75 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q100 := @Cash.Proof.normNeg ℝ _ (U / d K * Batch.e x) (Cash.Proof.leaf ⟨1, 0, 0⟩ q75) (Cash.Proof.leaf ⟨0, 1, 0⟩ q75) q98 q99
   have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Batch.h x)) q100 (@Cash.Proof.ajs ℝ _ _ _)
   have q102 := @Cash.Proof.preL ℝ _ q33 Cash.Proof.eps q75 q75 1 (@Cash.Proof.epsL ℝ q3 q75)
   have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q102 (@Eq.refl Bool true)
   have q104 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q33 _ _ _ 1 q104) rfl
   let q106 := Cash.Proof.pre q33 1 (Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps)
   let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   have q108 := Cash.Proof.mulR _ _ _ _ _ _ q103 q105 (@Cash.Proof.ajs ℝ q3 q77 q107)
   have q109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q33) q101 q108
   have q110 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q3 (Band.ell A)) q14) q19 q29
   have q111 := @Cash.Proof.cLeaf ℝ q3 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q3 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q114 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
   have q115 := @Cash.Proof.both ℝ _ q28 q26 q113 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q112 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   let q116 := Nat.cast n * Band.ell A * (U - south n A)
   let q117 := Cash.Proof.node q113 q114
   have q118 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.node q107 q77) q117
   have q119 := Cash.Proof.normSub (d K * (Batch.h x - U / d K * Batch.e x)) _ _ _ _ q109 (Cash.Proof.normNeg q116 _ _ q110 q115) q118
   have q120 := @Cash.Rules.div_rule ℝ q3 (Nat.cast n * Band.mu A) q33
   have q121 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (Cash.Proof.preL (Band.mu A) _ _ _ 1 q43)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q121 (@Eq.refl Bool true)
   have q123 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q3 q42) q122
   have q124 := Cash.Proof.preL (Nat.cast n) _ _ _ 1 (Cash.Proof.preL (Band.mu A) _ _ _ 1 q61)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
   have q126 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans q120 q123) (@Cash.Proof.normAtom ℝ q3 (Batch.e x)) q125
   have q127 := @Cash.Proof.cLeaf ℝ q3 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q128 := Nat.cast n * Band.mu A / q33 * Batch.e x
   let q129 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
   have q130 := @Cash.Proof.normNeg ℝ _ q128 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) q129 q126 q127
   have q131 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps)) q129
   have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Batch.h x)) q130 q131
   have q133 := @Cash.Proof.preL ℝ _ q33 Cash.Proof.eps q72 q72 1 (@Cash.Proof.epsL ℝ q3 q72)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q133 (@Eq.refl Bool true)
   have q135 := @Cash.Proof.mulR ℝ _ q129 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q34) q87 q107 (Cash.Proof.node q107 q87) q134 q105 (@Cash.Proof.ajs ℝ q3 q87 q107)
   have q136 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q33) q132 q135
   have q137 := Cash.Proof.preL (Band.mu A) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q60)
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q137) rfl
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Batch.e x) _ _ _ 1 q93) rfl
   have q140 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre (Band.mu A) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre U 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ q60) q69 q68 q71 q138 q139 (@Cash.Proof.ajs ℝ q3 q69 q68)
   have q141 := Cash.Proof.normMul _ _ _ _ _ q19 (@Cash.Proof.normAtom ℝ q3 (Batch.e x)) q140
   have q142 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := @Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @Cash.Proof.both ℝ _ q68 q69 q82 q83 Cash.Proof.z Cash.Proof.z Cash.Proof.z q142 q143 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q145 := @Cash.Proof.normNeg ℝ _ ((U - south n A) * Batch.e x) q71 q90 q141 q144
   have q146 := Cash.Proof.normSub (d K * (Batch.h x - q128)) _ _ _ _ q136 q145 (@Cash.Proof.left0 ℝ _ q107 q87 q90 _ _ (@Cash.Proof.ajs ℝ _ q107 q90) (@Cash.Proof.aj ℝ _ _ q87))
   have q147 := @Cash.Proof.cLeaf ℝ q3 q73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q148 := @Cash.Proof.cLeaf ℝ q3 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q149 := @Cash.Proof.cLeaf ℝ q3 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q150 := @Cash.Proof.both ℝ _ q82 q83 q68 q69 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q149 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q151 := @Cash.Proof.cLeaf ℝ q3 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := @Cash.Proof.both ℝ _ q90 q107 q71 (Cash.Proof.leaf ⟨0, 1, 0⟩ q106) Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q151 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q147 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q71 _ q107 _ q71 q151 (@Cash.Proof.azr ℝ _ q71)) (@Cash.Proof.ajs ℝ q3 q77 q74) (@Cash.Proof.aj ℝ q3 q71 q78)
   have q155 := @Cash.Proof.aj ℝ q3 q117 (Cash.Proof.node q71 q78)
   have q156 := Cash.Proof.normSub (d K * point (U / d K) x - q116) _ _ _ _ q119 (Cash.Proof.normNeg q2 _ _ q146 q153) (Cash.Proof.left1 _ _ _ _ _ q154 q155)
   have q158 := @Cash.Proof.cLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q159 := @Cash.Proof.both ℝ _ q87 q88 q74 q77 Cash.Proof.z Cash.Proof.z Cash.Proof.z q147 q158 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q160 := @Cash.Proof.both ℝ _ q90 (Cash.Proof.node q87 q88) q71 q78 Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q159 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q161 := Cash.Proof.right1 _ _ _ _ _ q160 (@Cash.Proof.azr ℝ q3 q117)
   have q163 := fun (q1 : ¬d K * point (U / d K) x - debited A n U ≤ q2) => have q157 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q156 (@Cash.Proof.negLE ℝ _ _ q2 q1) :);
     have q162 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 (Cash.Proof.hadd _ _ _ _ _ q92 q157 q161) q115 :); (Cash.Proof.hfalse q162 :)
   exact Classical.byContradiction q163)

variable {C D M w : ℝ} {m : ℝ → ℕ} {t : Finset ℝ} {a : ℝ → ℝ}

set_option maxHeartbeats 4000000 in
lemma high_price (hc : 0 ≤ C)
    {i : ℝ} {A : Band} {x : Batch P K} (z : Batch P K)
    (hi : 1 ≤ i) (hm : 0 < m i)
    (item : CoarseItem ι C w i (m i) A x) (hs : Shelf D A)
    (U : ℝ) (lo : south (m i) (shift A i) ≤ U) (hi' : U ≤ D*M) :
    d K * (point (U/d K) x + U/d K * paid K w i) - debited (shift A i) (m i) U ≤
      south (m i) (shift A i) * z.e + guardFee K C D M * dev w z * (amp m i ^ 2 * i) := by
  let s := south (m i) (shift A i)
  let T := dev w z * (amp m i ^ 2 * i)
  have dpos := d_pos K
  have sn : 0 ≤ s := south_nn ..
  have dge := dev_ge w z
  have tp : amp m i ^ 2 * i ≤ T := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 qi3 qi4
                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                       have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (dev w z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (dev w z)) q4 q5
                                       have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 dge
                                       have q8 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (amp m i))
                                       have q9 := Cash.Proof.preB (amp m i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                       have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                       have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps)
                                       have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (amp m i) _ _ _ 2 q11) rfl
                                       have q13 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q8 q10) (@Cash.Proof.normAtom ℝ q2 i) q12
                                       have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps))
                                       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (dev w z) _ _ _ 1 q14) rfl
                                       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (dev w z)) q13 q15
                                       have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (dev w z) 1 (Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q18 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q16 q17) (@Cash.Proof.aj ℝ _ _ _)
                                       have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ i _ _ _ _ (@Cash.Proof.normAtom ℝ q2 i) q4 (@Cash.Proof.ajs ℝ _ _ _)) hi
                                       have q22 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q21 (Cash.Proof.right0 _ _ _ _ _ q3 q20)
                                       have q23 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hsq _ _ q10) q22 q12
                                       have q24 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ _ _ rfl) q7 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q3
                                         (@Cash.Proof.azl ℝ _ _))) q23 q15
                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q14 rfl
                                       have q27 := Cash.Proof.mulL _ _ _ _ _ _ q26 q15 (@Cash.Proof.aj ℝ _ _ _)
                                       have q30 := fun (q1 : ¬amp m i ^ 2 * i ≤ T) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 (Cash.Proof.negLE _ _ _ q1) :);
                                         have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q19 q24 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                                         have q28 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q7 q25 q27 :); have q29 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q28 q19 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q17 (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q29 :)
                                       exact Classical.byContradiction q30)
  have hdist : baseW K (w+i) - z.e ≤
      (1 + d K + d K * |rdLog K|) * (dev w z * i) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := rdLog K
     let q3 := |q2|
     let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q6 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q5 q6
     have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 dpos
     have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q4 q2))
     let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q11 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q10)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
     have q13 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q13
     let q15 := |Batch.e z - d K * w|
     have q16 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 q15) (@Cash.Proof.aj ℝ _ _ _)
     let q17 := Cash.Proof.pre q15 1 Cash.Proof.eps
     have q18 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
     have q19 := Cash.Proof.normSub _ _ _ _ _ q16 q14 (Cash.Proof.left0 _ _ _ _ _ q13 q18)
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 dge
     let q21 := Cash.Proof.pre i 1 Cash.Proof.eps
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     have q23 := Cash.Proof.right0 _ _ _ _ _ q13 (@Cash.Proof.azl ℝ q4 q22)
     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ i _ q22 _ _ (@Cash.Proof.normAtom ℝ _ i) q14 (@Cash.Proof.ajs ℝ _ q22 _)) hi
     have q25 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q24 q23
     have q26 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q20 q25 q27
     let q29 := Cash.Proof.pre q15 1 q21
     have q30 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q29)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q30) (@Eq.refl Bool true)
     have q32 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q9 q12) q28 q31
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q34 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q33
     have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q37 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q36
     let q38 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
     have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q37 q39
     have q41 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q42 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 2) q40) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w i _ q22 _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normAtom ℝ _ i) (@Cash.Proof.ajs ℝ _ _ q22)) q42 (@Cash.Proof.ajs ℝ _ _ _)
     have q44 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q46 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q46) rfl
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj ℝ _ _ _)
     have q49 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q38)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q49 rfl
     let q51 := Cash.Proof.pre (d K) 1 q38
     let q52 := Cash.Proof.leaf ⟨0, 1, 1⟩ q51
     let q53 := Cash.Proof.pre (d K) 1 q21
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
     let q55 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
     let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q57 := @Cash.Proof.ajs ℝ q4 q52 (Cash.Proof.node q54 q56)
     have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) q43 (Cash.Proof.mulR _ _ _ _ _ _ q50 q48 q57)
     let q59 := Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps
     have q60 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) q60
     have q62 := Cash.Proof.normSub _ _ _ _ _ q58 q61 (@Cash.Proof.left1 ℝ _ _ q52 _ _ _ (@Cash.Proof.aj ℝ _ q52 _) (@Cash.Proof.aj ℝ _ _ _))
     have q63 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q21)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q63) (@Eq.refl Bool true)
     let q65 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre q3 1 q29)
     let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
     let q67 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre q3 1 q21)
     let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
     have q69 := Cash.Proof.mulR _ _ _ _ _ _ q31 q64 (@Cash.Proof.aj ℝ q4 q66 q68)
     have q70 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q29)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
     let q72 := Cash.Proof.pre (d K) 1 q29
     let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
     have q74 := Cash.Proof.mulR _ _ _ _ _ _ q71 q45 (@Cash.Proof.aj ℝ q4 q73 q54)
     let q75 := Cash.Proof.node q66 q68
     let q76 := Cash.Proof.node q73 q54
     have q77 := Cash.Proof.mulL _ _ _ _ _ _ q69 q74 (@Cash.Proof.aj ℝ q4 q75 q76)
     have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q29) rfl
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q21) rfl
     let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
     have q81 := Cash.Proof.mulR _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ q4 q80 q22)
     let q82 := Cash.Proof.node q80 q22
     have q83 := @Cash.Proof.ajs ℝ q4 q82 (Cash.Proof.node q75 q76)
     have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K))
       (@Cash.Proof.normAtom ℝ _ q3) q12) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q85 := Cash.Proof.normMul _ _ _ _ _ q16 (@Cash.Proof.normAtom ℝ q4 i) (@Cash.Proof.mulL ℝ _ _ _ q22 q22 q80 q82 q79 q27 (@Cash.Proof.ajs ℝ _ q22 q80))
     have q86 := Cash.Proof.normMul _ (dev w z * i) _ _ _ q84 q85 (Cash.Proof.mulL _ _ _ _ _ _ q81 q77 q83)
     have q87 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
     let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
     have q91 := @Cash.Proof.both ℝ _ q66 q68 q89 q90 Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q88 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q92 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q93 := @Cash.Proof.cLeaf ℝ q4 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q94 := Cash.Proof.leaf ⟨0, 1, 0⟩ q72
     let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
     have q96 := @Cash.Proof.both ℝ _ q73 q54 q94 q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q92 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q97 := Cash.Proof.both _ _ _ _ _ _ _ q91 q96 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q98 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
     let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q102 := @Cash.Proof.both ℝ _ q80 q22 q100 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q97 q102 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q104 := @Cash.Proof.left0 ℝ _ q54 q56 q95 Cash.Proof.z q56 q93 (@Cash.Proof.azl ℝ q4 q56)
     let q105 := Cash.Proof.node q94 q56
     have q106 := @Cash.Proof.right1 ℝ _ q94 q95 (Cash.Proof.node q54 q56) q56 q105 q104 (@Cash.Proof.aj ℝ q4 q94 q56)
     let q107 := Cash.Proof.node q89 q90
     have q108 := Cash.Proof.right1 _ _ _ _ _ q106 (@Cash.Proof.aj ℝ q4 q107 q105)
     have q109 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q100
     let q110 := Cash.Proof.node q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
     have q111 := Cash.Proof.right0 _ _ _ _ _ q109 (@Cash.Proof.aj ℝ q4 q110 q101)
     let q112 := Cash.Proof.node q110 q101
     have q113 := Cash.Proof.left1 _ _ _ _ _ q111 (@Cash.Proof.aj ℝ q4 q52 q112)
     have q114 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q107 q105) (Cash.Proof.node q52 q112)
     have q115 := Cash.Proof.normSub (baseW K (w + i) - Batch.e z) _ _ _ _ q62 (Cash.Proof.normNeg _ _ _ q86 q103) (Cash.Proof.both _ _ _ _ _ _ _ q108 q113 q114)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) (@Eq.refl Bool true)
     have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q67) (@Eq.refl Bool true)
     let q119 := Cash.Proof.leaf ⟨0, 2, 0⟩ q65
     let q120 := Cash.Proof.leaf ⟨0, 2, 0⟩ q67
     have q121 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ q4 q119 q120)
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q72) (@Eq.refl Bool true)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q55) rfl
     let q124 := Cash.Proof.leaf ⟨0, 2, 0⟩ q72
     let q125 := Cash.Proof.leaf ⟨2, 0, 0⟩ q55
     have q126 := Cash.Proof.mulL _ _ _ _ _ _ q122 q123 (@Cash.Proof.aj ℝ q4 q124 q125)
     let q127 := Cash.Proof.node q124 q125
     have q128 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q119 q120) q127
     have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q51) (@Eq.refl Bool true)
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
     have q131 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) (@Eq.refl Bool true)
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
     let q133 := Cash.Proof.leaf ⟨0, 2, 0⟩ q29
     let q134 := Cash.Proof.leaf ⟨0, 2, 0⟩ q59
     have q135 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ q4 q133 q134)
     let q136 := Cash.Proof.node q133 q134
     let q137 := Cash.Proof.leaf ⟨0, 2, 0⟩ q21
     have q138 := Cash.Proof.mulL _ _ _ _ _ _ q135 q130 (@Cash.Proof.aj ℝ q4 q136 q137)
     let q139 := Cash.Proof.leaf ⟨0, 1, 0⟩ q51
     let q140 := Cash.Proof.node q136 q137
     have q141 := Cash.Proof.mulL _ _ _ _ _ _ q129 q138 (@Cash.Proof.aj ℝ q4 q139 q140)
     have q142 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q121 q126 q128) q141 (@Cash.Proof.aj ℝ _ _ _)
     have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q119
     let q145 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q119
     have q146 := Cash.Proof.right0 _ _ _ _ _ q144 (@Cash.Proof.aj ℝ q4 q145 q120)
     let q147 := Cash.Proof.node q145 q120
     have q148 := Cash.Proof.right0 _ _ _ _ _ q146 (@Cash.Proof.aj ℝ q4 q147 q127)
     have q149 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q147 q127) (Cash.Proof.node q139 q140)
     have q151 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q152 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q153 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q152
     have q154 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q38)
     have q155 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q153 q151) q154
     have q156 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
     have q157 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q155 (And.left q156)
     have q158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     let q159 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     let q160 := Cash.Proof.pre (d K) 1 q10
     let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q160
     have q162 := Cash.Proof.mulR _ _ _ _ _ _ q158 q12 (@Cash.Proof.aj ℝ q4 q159 q161)
     have q163 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (d K)) (@Cash.Proof.normAtom ℝ q4 w) q47
     have q164 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q165 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55)
     have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Batch.e z)) (Cash.Proof.normNeg _ _ _ q163 q164) q165
     have q167 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q168 := Cash.Proof.both _ _ _ _ _ _ _ q167 q60 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q169 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q170 := Cash.Proof.both _ _ _ _ _ _ _ q164 q169 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q171 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q166 q168) q170
     have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q15) q171 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q173 := And.right (@Cash.Rules.abs_rule ℝ q4 (Batch.e z - d K * w))
     have q174 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q172 (And.left (And.right q173))
     have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q59) rfl
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) (@Eq.refl Bool true)
     have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q55) rfl
     let q178 := Cash.Proof.leaf ⟨2, 0, 0⟩ q17
     let q179 := Cash.Proof.leaf ⟨0, 2, 0⟩ q55
     have q180 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj ℝ q4 q178 q179)
     let q181 := Cash.Proof.leaf ⟨2, 0, 0⟩ q59
     have q182 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q178 q179) q181
     have q183 := Cash.Proof.hmul _ _ _ _ _ q174 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q180 q175 q182)
     have q184 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q157 q162) q183 (@Cash.Proof.right1 ℝ _ _ q181 _ _ _ (@Cash.Proof.aj ℝ _ _ q181) (@Cash.Proof.aj ℝ _ _ _))
     have q185 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q186 := @Cash.Proof.right0 ℝ _ q159 q161 q139 Cash.Proof.z q161 q185 (@Cash.Proof.azl ℝ q4 q161)
     have q187 := @Cash.Proof.cLeaf ℝ q4 q59 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q188 := @Cash.Proof.left1 ℝ _ q133 q134 q181 Cash.Proof.z q133 q187 (@Cash.Proof.azr ℝ q4 q133)
     let q189 := Cash.Proof.node q133 q137
     have q190 := @Cash.Proof.left0 ℝ _ q136 q137 q181 q133 q189 q188 (@Cash.Proof.aj ℝ q4 q133 q137)
     have q191 := Cash.Proof.both _ _ _ _ _ _ _ q186 q190 (@Cash.Proof.aj ℝ q4 q161 q189)
     have q192 := @Cash.Proof.cLeaf ℝ q4 q55 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q193 := @Cash.Proof.left1 ℝ _ q124 q125 q179 Cash.Proof.z q124 q192 (@Cash.Proof.azr ℝ q4 q124)
     let q194 := Cash.Proof.node q120 q178
     have q195 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q120 q178) (@Cash.Proof.aj ℝ q4 q145 q194)
     let q196 := Cash.Proof.node q145 q194
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 q193 (@Cash.Proof.aj ℝ q4 q196 q124)
     let q198 := Cash.Proof.node q196 q124
     let q199 := Cash.Proof.node q161 q189
     have q200 := Cash.Proof.both _ _ _ _ _ _ _ q197 q191 (@Cash.Proof.aj ℝ q4 q198 q199)
     have q202 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q9 q12) (@Cash.Proof.hmul ℝ _ _ _ _ q22 q82 (@Cash.Proof.hadd ℝ _ _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q20
       (@Cash.Proof.aj ℝ _ _ _)) q25 (@Cash.Proof.mulL ℝ _ _ _ q22 q22 q80 q82 q79 q27 (@Cash.Proof.ajs ℝ _ q22 q80))) q69
     have q203 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q8 q28 q71
     have q204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q72) rfl
     let q205 := Cash.Proof.leaf ⟨2, 0, 0⟩ q72
     have q206 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q73 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q205 q203 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q204
     have q207 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q202 q206 (@Cash.Proof.aj ℝ q4 q75 q205)
     have q208 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q20 (@Cash.Proof.aj ℝ _ _ _)
     have q209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
     let q211 := Cash.Proof.leaf ⟨0, 1, 0⟩ q17
     have q212 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q211
     have q213 := Cash.Proof.mulL _ _ _ _ _ _ q79 q27 (@Cash.Proof.ajs ℝ q4 q22 q80)
     have q214 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q211) q82
     have q215 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q209 q210 q212) q213 q214
     have q216 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q208 q24 q215
     have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
     have q218 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q17) rfl
     let q219 := Cash.Proof.leaf ⟨0, 2, 0⟩ q17
     have q220 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q219
     have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) rfl
     have q222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q21) rfl
     let q223 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
     let q224 := Cash.Proof.leaf ⟨2, 0, 0⟩ q21
     have q225 := Cash.Proof.mulL _ _ _ _ _ _ q221 q222 (@Cash.Proof.aj ℝ q4 q223 q224)
     let q226 := Cash.Proof.node q223 q224
     have q227 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q219) q226
     have q228 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q217 q218 q220) q225 q227
     have q229 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q216 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q228
     have q230 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q160) (@Eq.refl Bool true)
     let q231 := Cash.Proof.leaf ⟨0, 1, 0⟩ q160
     have q232 := Cash.Proof.mulR _ _ _ _ _ _ q230 q64 (@Cash.Proof.ajs ℝ q4 q231 q68)
     have q233 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q9 q12) q24 q232
     have q234 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q229 q233 (@Cash.Proof.both ℝ _ _ q226 q68 q231 _ _ _ (@Cash.Proof.left1 ℝ _ _ q219 q68 _ _ (@Cash.Proof.ajs ℝ _ q219 q68) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.ajs ℝ _ q226 q231) (@Cash.Proof.aj ℝ _ _ _))
     have q235 := @Cash.Proof.ajs ℝ q4 q66 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
     have q236 := @Cash.Proof.aLeaf ℝ q4 q67 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     let q237 := Cash.Proof.leaf ⟨2, 0, 0⟩ q67
     have q238 := Cash.Proof.right0 _ _ _ _ _ q236 (@Cash.Proof.aj ℝ q4 q237 q219)
     let q239 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q66
     let q240 := Cash.Proof.node q237 q219
     have q241 := Cash.Proof.both _ _ _ _ _ _ _ q235 q238 (@Cash.Proof.aj ℝ q4 q239 q240)
     let q242 := Cash.Proof.node q239 q240
     have q243 := Cash.Proof.left0 _ _ _ _ _ q241 (@Cash.Proof.aj ℝ q4 q242 q205)
     let q244 := Cash.Proof.node q242 q205
     let q245 := Cash.Proof.node q231 q226
     have q246 := Cash.Proof.right0 _ _ _ _ _ q243 (@Cash.Proof.aj ℝ q4 q244 q245)
     have q247 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q207 q234 q246
     have q248 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q249 := @Cash.Proof.aLeaf ℝ q4 q65 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q250 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q119 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q66 Cash.Proof.z q89 q89 q248 q249 (@Cash.Proof.azl ℝ q4 q89)
     have q251 := @Cash.Proof.cLeaf ℝ q4 q67 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q252 := @Cash.Proof.cLeaf ℝ q4 q17 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q253 := @Cash.Proof.both ℝ _ q120 q178 q237 q219 Cash.Proof.z Cash.Proof.z Cash.Proof.z q251 q252 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q254 := @Cash.Proof.both ℝ _ q145 q194 q239 q240 q89 Cash.Proof.z q89 q250 q253 (@Cash.Proof.azr ℝ q4 q89)
     have q255 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q256 := @Cash.Proof.both ℝ _ q196 q124 q242 q205 q89 Cash.Proof.z q89 q254 q255 (@Cash.Proof.azr ℝ q4 q89)
     have q257 := @Cash.Proof.cLeaf ℝ q4 q160 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q258 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q259 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q260 := @Cash.Proof.both ℝ _ q133 q137 q223 q224 Cash.Proof.z Cash.Proof.z Cash.Proof.z q258 q259 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q261 := @Cash.Proof.both ℝ _ q161 q189 q231 q226 Cash.Proof.z Cash.Proof.z Cash.Proof.z q257 q260 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q262 := @Cash.Proof.both ℝ _ q198 q199 q244 q245 q89 Cash.Proof.z q89 q256 q261 (@Cash.Proof.azr ℝ q4 q89)
     have q265 := fun (q1 : ¬baseW K (w + i) - Batch.e z ≤ (1 + d K + d K * q3) * (dev w z * i)) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q115 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q143 := (Cash.Proof.hmul _ _ _ _ _ q116 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q142 :); have q150 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q34 q143 (Cash.Proof.right0 _ _ _ _ _ q148 q149) :);
       have q201 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q150 q184 q200 :); have q263 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q201 q247 q262 :);
       have q264 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q32 q263 q87 :); (Cash.Proof.hfalse q264 :)
     exact Classical.byContradiction q265)
  have h₁ : s * baseW K (w+i) ≤
      s * z.e + D * (1 + d K + d K * |rdLog K|) * T := by
    rw [← sub_le_iff_le_add', ← mul_sub]
    refine (mul_le_mul_of_nonneg_left hdist sn).trans ?_
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := |rdLog K|
     let q3 := 1 + d K + d K * q2
     let q4 := dev w z
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q6 := amp m i
     have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q6)
     have q8 := Cash.Proof.preB q6 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q6 2 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q10) rfl
     have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (Cash.Proof.powDouble _ _ _ _ q7 q9) q11
     have q13 := @Cash.Proof.normAtom ℝ q5 (south (m i) (shift A i))
     let q14 := Cash.Proof.pre (south (m i) (shift A i)) 1 Cash.Proof.eps
     have q15 := @Cash.Proof.cLeaf ℝ q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q16 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 (Cash.Proof.pre q6 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
     have q17 := Cash.Proof.normSub _ _ _ _ _ q12 (Cash.Proof.normNeg _ _ _ q13 q15) q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (Shelf.south_sq hs m i)
     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     let q20 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have q21 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (d K)) q19 q21
     have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q22 dpos
     have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q5 (rdLog K)))
     let q25 := Cash.Proof.pre q2 1 Cash.Proof.eps
     have q26 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q25)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
     have q28 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q23 q24 q27) q23 (@Cash.Proof.aj ℝ _ _ _)
     have q29 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q28 (@Cash.Proof.aj ℝ _ _ _)
     have q30 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q30
     have q32 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q31 q32
     have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 dge
     have q35 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
     have q36 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q34 (Cash.Proof.right0 _ _ _ _ _ q30 q35)
     let q37 := Cash.Proof.pre i 1 Cash.Proof.eps
     have q38 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37)
     have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ i _ _ _ _ (@Cash.Proof.normAtom ℝ _ i) q31 (@Cash.Proof.ajs ℝ _ _ _)) hi
     have q40 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) q39 (Cash.Proof.right0 _ _ _ _ _ q30 q38)
     have q41 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q37)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
     have q43 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q36 q40 q42
     let q44 := Cash.Proof.pre q4 1 q37
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q44) rfl
     have q46 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q44)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q46) (@Eq.refl Bool true)
     have q48 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q44)
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
     have q50 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 (Cash.Proof.pre q2 1 q44))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (d K) 1 q44))
     have q51 := Cash.Proof.mulL _ _ _ _ _ _ q45 (Cash.Proof.mulL _ _ _ _ _ _ q47 q49 q50) (@Cash.Proof.aj ℝ _ _ _)
     have q52 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q29 q43 q51
     have q53 := Cash.Proof.preL q6 _ _ _ 2 (@Cash.Proof.epsL ℝ q5 q37)
     have q54 := Cash.Proof.preL D _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q53)
     have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 (@Eq.refl Bool true)
     have q56 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q53)
     have q57 := Cash.Proof.preL D _ _ _ 1 (Cash.Proof.preR (d K) _ _ _ 1 q56)
     have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 (@Eq.refl Bool true)
     have q59 := Cash.Proof.preR (d K) _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q53)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q59) (@Eq.refl Bool true)
     let q61 := Cash.Proof.pre q4 1 (Cash.Proof.pre q6 2 q37)
     let q62 := Cash.Proof.pre q2 1 q61
     let q63 := Cash.Proof.pre D 1 (Cash.Proof.pre (d K) 1 q62)
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     let q65 := Cash.Proof.pre (d K) 1 q61
     let q66 := Cash.Proof.pre D 1 q65
     let q67 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q68 := Cash.Proof.mulR _ _ _ _ _ _ q58 q60 (@Cash.Proof.aj ℝ q5 q64 q67)
     have q69 := Cash.Proof.mulR _ _ _ _ _ _ q55 q68 (@Cash.Proof.ajs ℝ _ _ _)
     have q70 := Cash.Proof.preR i _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q70) (@Eq.refl Bool true)
     have q72 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q70)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (d K) _ _ _ 1 q72) (@Eq.refl Bool true)
     have q74 := Cash.Proof.preR (d K) _ _ _ 1 (Cash.Proof.preR q4 _ _ _ 1 q70)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q74 (@Eq.refl Bool true)
     let q76 := Cash.Proof.pre q4 1 (Cash.Proof.pre i 1 q14)
     let q77 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre q2 1 q76)
     let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ q77
     let q79 := Cash.Proof.pre (d K) 1 q76
     have q80 := @Cash.Proof.ajs ℝ q5 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
     have q81 := Cash.Proof.mulR _ _ _ _ _ _ q71 (Cash.Proof.mulR _ _ _ _ _ _ q73 q75 q80) (@Cash.Proof.aj ℝ _ _ _)
     have q82 := Cash.Proof.mulL _ _ _ _ _ _ q69 q81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q64 q67 _ _ _ (@Cash.Proof.aj ℝ _ q67 _) (@Cash.Proof.aj ℝ _ q64 _)) (@Cash.Proof.right1 ℝ _ _ q78 _ _ _
       (@Cash.Proof.aj ℝ _ _ q78) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q83 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q18 q52 q82
     have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 (d K)) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normMul ℝ _ _ q2 _ _ _
       (@Cash.Proof.normAtom ℝ q5 (d K)) (@Cash.Proof.normAtom ℝ _ q2) q27) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normMul ℝ _ q4 i _ _ _ (@Cash.Proof.normAtom ℝ q5 q4)
       (@Cash.Proof.normAtom ℝ _ i) q42) q51
     have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q70) rfl
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (d K) _ _ _ 1 q72) rfl
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
     let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q77
     let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
     have q90 := Cash.Proof.mulR _ _ _ _ _ _ q86 q87 (@Cash.Proof.ajs ℝ q5 q88 q89)
     let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
     have q92 := @Cash.Proof.aj ℝ q5 q91 (Cash.Proof.node q89 q88)
     have q93 := Cash.Proof.normMul _ _ _ _ _ q13 q84 (Cash.Proof.mulR _ _ _ _ _ _ q85 q90 q92)
     have q94 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre D 1 Cash.Proof.eps)
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
     have q96 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q20)
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
     let q98 := Cash.Proof.pre (d K) 1 q25
     have q99 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q98)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 q98)
     let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 q20)
     have q103 := Cash.Proof.mulR _ _ _ _ _ _ q100 q97 (@Cash.Proof.aj ℝ q5 q101 q102)
     have q104 := Cash.Proof.mulR _ _ _ _ _ _ q95 q103 (@Cash.Proof.ajs ℝ _ _ _)
     have q105 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 D) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 (d K)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normMul ℝ _ _ q2 _ _ _ (@Cash.Proof.normAtom ℝ q5 (d K)) (@Cash.Proof.normAtom ℝ _ q2) q27) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))) q104
     have q106 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q6 2 q37))
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
     have q109 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q9) (@Cash.Proof.normAtom ℝ q5 i) q108
     have q110 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q109 q107
     have q111 := @Cash.Proof.preL ℝ _ q2 Cash.Proof.eps q61 q61 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q112 := @Cash.Proof.preL ℝ _ D q98 q61 (Cash.Proof.pre (d K) 1 q62) 1 (@Cash.Proof.preL ℝ _ (d K) q25 q61 q62 1 q111)
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
     have q114 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ D q20 q61 q65 1 q114) (@Eq.refl Bool true)
     let q116 := Cash.Proof.node q64 q67
     have q117 := @Cash.Proof.mulL ℝ _ q101 q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) q64 q67 q116 q113 q115 (@Cash.Proof.aj ℝ q5 q64 q67)
     have q118 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q61)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     let q120 := Cash.Proof.pre D 1 q61
     let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
     have q122 := Cash.Proof.mulL _ _ _ _ _ _ q117 q119 (@Cash.Proof.aj ℝ q5 q116 q121)
     have q123 := @Cash.Proof.cLeaf ℝ q5 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q124 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q125 := @Cash.Proof.cLeaf ℝ q5 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     have q127 := @Cash.Proof.both ℝ _ q64 q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q126 Cash.Proof.z Cash.Proof.z Cash.Proof.z q124 q125 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q123 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q129 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normMul _ _ _ _ _ q105 q110 q122) q128
     have q130 := Cash.Proof.normSub _ _ _ _ _ q93 q129 (@Cash.Proof.both ℝ _ q91 _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q126 q91 _ _ (@Cash.Proof.ajs ℝ _ q91 q126) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left1 ℝ _ q89 q88 _ _ _
       (@Cash.Proof.ajs ℝ _ q88 _) (@Cash.Proof.aj ℝ _ q89 _)) (@Cash.Proof.aj ℝ _ _ _))
     have q132 := @Cash.Proof.cLeaf ℝ q5 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q133 := @Cash.Proof.both ℝ _ q67 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q126 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q132 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q134 := Cash.Proof.both _ _ _ _ _ _ _ q124 q133 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q135 := @Cash.Proof.cLeaf ℝ q5 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q136 := @Cash.Proof.cLeaf ℝ q5 q77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q137 := @Cash.Proof.both ℝ _ q121 q78 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120) q88 Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q136 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q138 := Cash.Proof.both _ _ _ _ _ _ _ q135 q137 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q139 := Cash.Proof.both _ _ _ _ _ _ _ q134 q138 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q141 := fun (q1 : ¬s * (q3 * (q4 * i)) ≤ D * q3 * T) => have q131 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q130 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q83 q131 q139 :);
       (Cash.Proof.hfalse q140 :)
     exact Classical.byContradiction q141)
  have h₂ : (U-s)*exp (-i) + U*(2*d K)*exp (-i) ≤ D*M*(1+2*d K)*T := by
    have e : exp (-i) ≤ T := by
      refine le_trans ?_ tp
      rw [amp_sq]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := rexp (-i)
       let q3 : ℝ := Nat.cast (m i)
       let q4 := q3 ^ 2 * q2 * i
       let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q6 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
       have q7 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q5) (@Cash.Proof.normOne ℝ q5) q6
       have q8 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q9 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q7 q8
       let q10 := Cash.Proof.pre q3 1 Cash.Proof.eps
       have q11 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q9 q11
       have q13 := @Cash.Proof.sendGap ℝ q5 ℕ (Cash.embeddingNat ℝ) 0 (m i) rfl hm
       have q14 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
       have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q12 q13) (Cash.Proof.right0 _ _ _ _ _ q8 q14)
       have q16 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
       have q18 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q15 q15 q17
       have q19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
         (exp_pos (-i))
       have q20 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q2 1 Cash.Proof.eps)
       have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 2 q20) rfl
       have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q18 q19 q21
       have q23 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre i 1 Cash.Proof.eps)
       have q24 := Cash.Proof.preL q3 _ _ _ 2 (Cash.Proof.preL q2 _ _ _ 1 q23)
       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
       let q26 := Cash.Proof.pre q3 2 (Cash.Proof.pre q2 1 Cash.Proof.eps)
       have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q26) (@Eq.refl Bool true)
       let q28 := Cash.Proof.pre q3 2 (Cash.Proof.pre q2 1 (Cash.Proof.pre i 1 Cash.Proof.eps))
       let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
       have q30 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q29
       have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ i _ _ _ _ (@Cash.Proof.normAtom ℝ _ i) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q8) (@Cash.Proof.ajs ℝ _ _ _)) hi
       have q32 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q22 q31 (Cash.Proof.mulR _ _ _ _ _ _ q27 q25 q30)
       have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q10) rfl
       have q34 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 2 Cash.Proof.eps))
       have q35 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q15 (Cash.Proof.certify _ _ _ _ q12 q13) (Cash.Proof.mulR _ _ _ _ _ _ q33 q17 q34)
       have q36 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.certify _ _ _ _ q12 q13) q35 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true))
         (@Cash.Proof.azr ℝ _ _))
       have q37 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q20 rfl
       have q38 := Cash.Proof.mulL _ _ _ _ _ _ q37 q21 (@Cash.Proof.ajs ℝ _ _ _)
       have q39 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q36 q19 q38
       have q40 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q2 _ _ _ (@Cash.Proof.powDouble ℝ _ q3 1 _ _ (@Cash.Proof.normPowOne ℝ _ q3 _ (@Cash.Proof.normAtom ℝ q5 q3)) q17) (@Cash.Proof.normAtom ℝ q5 q2) q21)
         (@Cash.Proof.normAtom ℝ q5 i) q25
       have q41 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q42 := @Cash.Proof.normNeg ℝ _ q4 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) q40 q41
       have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q42 (@Cash.Proof.ajs ℝ _ _ _)
       have q47 := fun (q1 : ¬q2 ≤ q4) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (Cash.Proof.negLE _ _ _ q1) :); have q45 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q39 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
         (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q46 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q32 q45 (@Cash.Proof.both ℝ _ q29 _ _ _ _ _ _ q41
         (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) :); (Cash.Proof.hfalse q46 :)
       exact Classical.byContradiction q47)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre M 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q4) rfl
     have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) (@Cash.Proof.normAtom ℝ q3 M) q5
     let q7 := Cash.Proof.pre U 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 U) q8
     have q10 := Cash.Proof.normSub _ _ _ _ _ q6 q9 (@Cash.Proof.aj ℝ _ _ _)
     have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hi'
     let q12 := south (m i) (shift A i)
     let q13 := Cash.Proof.pre q12 1 Cash.Proof.eps
     have q14 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q12) q14
     have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 U) q15 q16
     have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 lo
     have q19 := Cash.Proof.hadd _ _ _ _ _ q11 q18 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
     have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) sn
     have q21 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q19 q20 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azl ℝ _ _))
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q23 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
     have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23)
     have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (d K)) q22 q24
     have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 dpos
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q23) rfl
     have q28 := Cash.Proof.hmul _ _ _ _ _ q26 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) q27
     have q29 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q23)
     have q30 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) q28 q29
     let q31 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 Cash.Proof.eps)
     have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
     have q33 := Cash.Proof.preL M _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q23)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q33) rfl
     have q35 := Cash.Proof.mulR _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ _ _ _)
     have q36 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q21 q30 q35
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q31) rfl
     let q38 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q23)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q38) (@Eq.refl Bool true)
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
     have q41 := @Cash.Proof.aj ℝ q3 q40 (Cash.Proof.leaf ⟨1, 0, 1⟩ q31)
     have q42 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q36 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q39 q37 q41)
     have q43 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q3 (amp m i))
     have q44 := Cash.Proof.preB (amp m i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
     have q46 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (amp m i) _ _ _ 2 q46) rfl
     have q48 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q43 q45) (@Cash.Proof.normAtom ℝ q3 i) q47
     have q49 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps))
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (dev w z) _ _ _ 1 q49) rfl
     have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (dev w z)) q48 q50
     let q52 := Cash.Proof.pre (rexp (-i)) 1 Cash.Proof.eps
     have q53 := @Cash.Proof.cLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-i))) q53
     let q55 := Cash.Proof.pre (dev w z) 1 (Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps))
     have q56 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52)
     have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q51 q54 q56) e
     have q58 := Cash.Proof.preL (d K) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
     have q59 := Cash.Proof.preL D _ _ _ 1 (Cash.Proof.preL M _ _ _ 1 q58)
     have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q59 rfl
     have q61 := Cash.Proof.preL M _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL D _ _ _ 1 q61) rfl
     let q63 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 (Cash.Proof.pre (d K) 1 q52))
     let q64 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q52)
     have q65 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 1⟩ q64)
     have q66 := @Cash.Proof.preL ℝ _ (d K) Cash.Proof.eps q55 q55 1 (@Cash.Proof.epsL ℝ q3 q55)
     let q67 := Cash.Proof.pre (d K) 1 q55
     have q68 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.preL ℝ _ M q23 q55 q67 1 q66)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q68 rfl
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.preL ℝ _ D _ q55 _ 1 (@Cash.Proof.preL ℝ _ M _ q55 q55 1 (@Cash.Proof.epsL ℝ q3 q55))) rfl
     let q71 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q67)
     let q72 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q55)
     have q73 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q71) (Cash.Proof.leaf ⟨1, 0, 1⟩ q72)
     have q74 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q60 q62 q65) (Cash.Proof.mulL _ _ _ _ _ _ q69 q70 q73) (@Cash.Proof.ajs ℝ _ _ _)
     have q75 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q42 q57 q74
     have q76 := Cash.Proof.preL U _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
     have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
     have q78 := Cash.Proof.preL q12 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q52)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q78 rfl
     let q80 := Cash.Proof.pre q12 1 q52
     let q81 := Cash.Proof.pre U 1 q52
     have q82 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80) (Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
     have q83 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q3 (rexp (-i))) (Cash.Proof.mulL _ _ _ _ _ _ q79 q77 q82)
     have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q23) rfl
     have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 (d K)) q84
     have q86 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q7)
     have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q86 rfl
     have q88 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 U) q85 q87
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q76) rfl
     have q90 := Cash.Proof.normMul _ _ _ _ _ q88 (@Cash.Proof.normAtom ℝ q3 (rexp (-i))) q89
     have q91 := Cash.Proof.normAdd _ _ _ _ _ q83 q90 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q68 rfl
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ D _ q55 _ 1 (@Cash.Proof.preL ℝ _ M _ q55 q55 1 (@Cash.Proof.epsL ℝ q3 q55))) rfl
     let q94 := Cash.Proof.leaf ⟨2, 0, 0⟩ q71
     let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
     have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q3 q94 q95)
     have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ q6 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) q85 q29) q35) q51 q96
     have q98 := @Cash.Proof.cLeaf ℝ q3 q71 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q99 := @Cash.Proof.cLeaf ℝ q3 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @Cash.Proof.both ℝ _ q94 q95 (Cash.Proof.leaf ⟨0, 2, 0⟩ q71) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q98 q99 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q101 := Cash.Proof.normSub _ _ _ _ _ q91 (Cash.Proof.normNeg _ _ _ q97 q100) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q71) (@Eq.refl Bool true)
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q81) rfl
     let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     let q106 := Cash.Proof.leaf ⟨1, 0, 1⟩ q81
     have q107 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ q3 q105 q106)
     have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q72) (@Eq.refl Bool true)
     let q109 := Cash.Proof.pre (d K) 1 q81
     have q110 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q109) (@Eq.refl Bool true)
     let q111 := Cash.Proof.leaf ⟨0, 1, 1⟩ q72
     let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
     have q113 := Cash.Proof.mulL _ _ _ _ _ _ q108 q110 (@Cash.Proof.aj ℝ q3 q111 q112)
     let q114 := Cash.Proof.node q105 q106
     let q115 := Cash.Proof.node q111 q112
     have q116 := Cash.Proof.mulL _ _ _ _ _ _ q107 q113 (@Cash.Proof.aj ℝ q3 q114 q115)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q80) (@Eq.refl Bool true)
     let q118 := Cash.Proof.leaf ⟨0, 1, 1⟩ q80
     have q119 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q114 q115) q118
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q86 rfl
     have q123 := Cash.Proof.mulR _ _ _ _ _ _ q121 q122 (@Cash.Proof.aj ℝ _ _ _)
     let q124 := Cash.Proof.pre (d K) 1 q7
     have q125 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨0, 2, 0⟩ q124))
     have q126 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q11 q30 (Cash.Proof.mulL _ _ _ _ _ _ q35 q123 q125)
     have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q3 q7) rfl
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q124) rfl
     have q129 := Cash.Proof.mulL _ _ _ _ _ _ q127 q128 (@Cash.Proof.aj ℝ _ _ _)
     have q130 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨1, 0, 1⟩ q31)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q124))
     have q131 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q39 q37 q41) q129 q130
     have q132 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q126 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q131
     have q133 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-i))) q22 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-i))
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL D _ _ _ 1 q61) rfl
     let q136 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     let q137 := Cash.Proof.leaf ⟨1, 0, 1⟩ q64
     have q138 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.ajs ℝ q3 q136 q137)
     have q139 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q76 rfl
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q76) rfl
     let q141 := Cash.Proof.leaf ⟨0, 1, 1⟩ q81
     let q142 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
     have q143 := Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@Cash.Proof.aj ℝ q3 q141 q142)
     let q144 := Cash.Proof.node q137 q136
     let q145 := Cash.Proof.node q141 q142
     have q146 := Cash.Proof.mulL _ _ _ _ _ _ q138 q143 (@Cash.Proof.ajs ℝ q3 q144 q145)
     have q147 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q132 q133 q146
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q3 q80) rfl
     have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
     have q150 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) (Cash.Proof.leaf ⟨1, 0, 0⟩ q80) q20 q133 q149
     have q151 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q150 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) q148
     let q152 := Cash.Proof.leaf ⟨1, 0, 1⟩ q80
     let q153 := Cash.Proof.node q152 q137
     have q154 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q137 q152) (@Cash.Proof.aj ℝ q3 q153 q136)
     have q155 := @Cash.Proof.aj ℝ q3 q145 (Cash.Proof.node q153 q136)
     have q156 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q147 q151 (Cash.Proof.left1 _ _ _ _ _ q154 q155)
     have q157 := @Cash.Proof.cLeaf ℝ q3 q80 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q158 := @Cash.Proof.right0 ℝ _ q152 q137 q118 Cash.Proof.z q137 q157 (@Cash.Proof.azl ℝ q3 q137)
     have q159 := @Cash.Proof.right0 ℝ _ q153 q136 q118 q137 q144 q158 (@Cash.Proof.aj ℝ q3 q137 q136)
     have q160 := @Cash.Proof.cLeaf ℝ q3 q81 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q161 := @Cash.Proof.left1 ℝ _ q105 q106 q141 Cash.Proof.z q105 q160 (@Cash.Proof.azr ℝ q3 q105)
     have q162 := @Cash.Proof.cLeaf ℝ q3 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q163 := @Cash.Proof.left1 ℝ _ q111 q112 q142 Cash.Proof.z q111 q162 (@Cash.Proof.azr ℝ q3 q111)
     let q164 := Cash.Proof.node q105 q111
     have q165 := @Cash.Proof.both ℝ _ q114 q115 q141 q142 q105 q111 q164 q161 q163 (@Cash.Proof.aj ℝ q3 q105 q111)
     have q166 := Cash.Proof.both _ _ _ _ _ _ _ q165 q159 (@Cash.Proof.aj ℝ q3 q164 q144)
     have q169 := fun (q1 : ¬(U - s) * rexp (-i) + U * (2 * d K) * rexp (-i) ≤ D * M * (1 + 2 * d K) * T) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q101 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q120 := (Cash.Proof.hmul _ _ _ _ _ q102 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q116 q117 q119) :); have q167 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q120 q156 q166 :);
       have q168 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q75 q167 (@Cash.Proof.both ℝ _ _ _ q164 q144 _ _ _ (@Cash.Proof.both ℝ _ _ _ q105 q111 _ _ _ (@Cash.Proof.cLeaf ℝ _ q71 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.cLeaf ℝ _ q72 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.both ℝ _ _ _ q137 q136 _ _ _ (@Cash.Proof.cLeaf ℝ _ q64 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q63 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q168 :)
     exact Classical.byContradiction q169)
  have e : x.excess (shift A i) (m i) ≤ C*T := by
    refine item.excess.trans ?_
    rw [mul_assoc C, ← amp_sq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q3 q4
     have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hc
     have q7 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q2 (amp m i))
     have q8 := Cash.Proof.preB (amp m i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
     have q10 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (amp m i) _ _ _ 2 q10) rfl
     have q12 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q7 q9) (@Cash.Proof.normAtom ℝ q2 i) q11
     let q13 := Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q14 := Cash.Proof.preL (dev w z) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
     have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
     have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (dev w z)) q12 q15
     have q17 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q18 := Cash.Proof.pre (dev w z) 1 q13
     have q19 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q20 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q12 q17) q19
     have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 tp
     have q22 := @Cash.Proof.preL ℝ _ C Cash.Proof.eps q18 q18 1 (@Cash.Proof.epsL ℝ q2 q18)
     have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 (@Eq.refl Bool true)
     have q24 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q13)
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q24 rfl
     let q26 := Cash.Proof.pre C 1 q18
     let q27 := Cash.Proof.pre C 1 q13
     have q28 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
     have q29 := Cash.Proof.hmul _ _ _ _ _ q6 q21 (Cash.Proof.mulR _ _ _ _ _ _ q23 q25 q28)
     have q30 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (amp m i) 2 Cash.Proof.eps)
     have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q30) rfl
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) (Cash.Proof.powDouble _ _ _ _ q7 q9) q31
     have q33 := Cash.Proof.preL C _ _ _ 1 (Cash.Proof.preL (amp m i) _ _ _ 2 q10)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
     have q35 := @Cash.Proof.normMul ℝ _ (C * amp m i ^ 2) i (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre (amp m i) 2 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf
       ⟨1, 0, 0⟩ q27) q32 (@Cash.Proof.normAtom ℝ q2 i) q34
     have q36 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q16 q23
     have q38 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
     have q39 := Cash.Proof.normSub _ _ _ _ _ q35 (Cash.Proof.normNeg _ _ _ q37 q36) q38
     have q42 := fun (q1 : ¬C * amp m i ^ 2 * i ≤ C * T) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q29 q40
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q36 (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q41 :)
     exact Classical.byContradiction q42)
  have bound := mul_le_mul_of_nonneg_left item.entropy (sub_nonneg.mpr lo)
  have cost : paid K w i = baseW K (w+i) + 2*d K*exp (-i) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := baseW K (w + i) + 2 * d K * rexp (-i)
     let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q6 := @to_charZero _ _ qi2
     let q7 : ℝ := Nat.cast (finrank ℚ K)
     let q8 := rdLog K
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
     have q10 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 2) q9
     let q11 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q11) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) q10 q12
     have q14 := @Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q15 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q8 2) q13) q14
     have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ w i _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normAtom ℝ _ i) (@Cash.Proof.ajs ℝ _ _ _)) q15 (@Cash.Proof.aj ℝ _ _ _)
     have q17 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre i 1 Cash.Proof.eps)
     have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q17) rfl
     have q19 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre w 1 Cash.Proof.eps)
     have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q7 _ _ _ 1 q19) rfl
     let q21 := Cash.Proof.pre q7 1 (Cash.Proof.pre i 1 Cash.Proof.eps)
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q23 := Cash.Proof.pre q7 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
     let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
     have q25 := Cash.Proof.mulR _ _ _ _ _ _ q18 q20 (@Cash.Proof.ajs ℝ q5 q22 q24)
     have q26 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q11)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q26 rfl
     let q28 := Cash.Proof.node q24 q22
     let q29 := Cash.Proof.pre q7 1 q11
     let q30 := Cash.Proof.leaf ⟨0, 1, 1⟩ q29
     have q31 := Cash.Proof.mulR _ _ _ _ _ _ q25 q27 (@Cash.Proof.ajs ℝ q5 q28 q30)
     have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q7) q16 q31
     have q33 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q7 1 Cash.Proof.eps)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q33 rfl
     have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q7) q34
     let q36 := Cash.Proof.pre (rexp (-i)) 1 Cash.Proof.eps
     have q37 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q36)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
     have q39 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q5 (rexp (-i))) q38
     have q40 := Cash.Proof.normAdd (d K * (w + i - q8 / 2)) (2 * d K * rexp (-i)) _ _ _ q32 q39 (@Cash.Proof.left0 ℝ _ q30 q28 _ _ _ (@Cash.Proof.ajs ℝ _ q30 _) (@Cash.Proof.aj ℝ _ _ q28))
     have q41 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ q8 _) (@Cash.Proof.normMul ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q8) (@Cash.Proof.invConst ℝ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q9) q12)) q14
     have q42 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
     have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 w) (@Cash.Proof.normAtom ℝ q5 i) q42
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q36) rfl
     have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 (rexp (-i))) q44
     let q46 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
     let q47 := Cash.Proof.leaf ⟨2, 0, 0⟩ q36
     have q48 := Cash.Proof.normAdd _ _ _ _ _ q43 q45 (@Cash.Proof.aj ℝ q5 q46 q47)
     have q49 := @Cash.Proof.aj ℝ q5 q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ q11)
     have q50 := @Cash.Proof.aj ℝ q5 q46 (Cash.Proof.node q47 (Cash.Proof.leaf ⟨0, 1, 1⟩ q11))
     have q51 := Cash.Proof.normSub _ _ _ _ _ q48 q41 (Cash.Proof.left1 _ _ _ _ _ q49 q50)
     have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q37 rfl
     let q53 := Cash.Proof.pre q7 1 q36
     let q54 := Cash.Proof.leaf ⟨2, 0, 0⟩ q53
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q52 q27 (@Cash.Proof.aj ℝ q5 q54 q30)
     have q56 := @Cash.Proof.ajs ℝ q5 q28 (Cash.Proof.node q54 q30)
     have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q7) q51 (Cash.Proof.mulR _ _ _ _ _ _ q25 q55 q56)
     have q58 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q59 := @Cash.Proof.cLeaf ℝ q5 q29 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q60 := @Cash.Proof.both ℝ _ q54 q30 (Cash.Proof.leaf ⟨0, 2, 0⟩ q53) (Cash.Proof.leaf ⟨1, 0, 1⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q58 q59 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q61 := @Cash.Proof.cLeaf ℝ q5 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q62 := @Cash.Proof.cLeaf ℝ q5 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q63 := @Cash.Proof.both ℝ _ q24 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q21) Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q60 q63 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
     have q65 := Cash.Proof.normSub q3 _ _ _ _ q40 (Cash.Proof.normNeg _ _ _ q57 q64) q64
     have q66 := fun (q4 : Cash.Proof.cmp Cash.Proof.Kind.gt (paid K w i) q3) => Cash.Proof.certify _ _ _ _ q65 q4
     have q69 := fun (q67 : Cash.Proof.cmp Cash.Proof.Kind.gt q3 (paid K w i)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ q57 (@Cash.Proof.normNeg ℝ _ q3 _ _ q40 q64) q64) q67
     have q71 := @Cash.Proof.mzl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
     have q72 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q5) q71
     have q74 := fun (q70 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q73 := (Cash.Proof.hadd _ _ _ _ _ q70 q72 (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :); (Cash.Proof.hfalse q73 :)
     have q77 := fun (q1 : ¬paid K w i = q3) => have q75 := (Or.resolve_left (Or.imp q66 q69 (Cash.Proof.neCases _ _ _ q1)) q74 :); have q76 := (Cash.Proof.hadd _ _ _ _ _ q75 (@Cash.Proof.hz ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z) :);
       (Cash.Proof.hfalse q76 :)
     exact Classical.byContradiction q77)
  rw [cost]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := baseW K (w + i)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := 2 * d K
   let q5 := rexp (-i)
   let q6 := U / d K * (q2 + q4 * q5)
   let q7 := point (U / d K) x + q6
   let q8 := d K * q7
   let q9 := shift A i
   let q10 := south (m i) q9
   let q11 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q12 := @to_charZero _ _ qi4
   let q13 : ℝ := Nat.cast (finrank ℚ K)
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q11) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) q14 (@Cash.Proof.azr ℝ _ _)
   have q16 := @Cash.Proof.certify _ q11 Cash.Proof.Kind.gt _ _ _ q15 dpos
   have q17 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q11 (amp m i))
   have q18 := Cash.Proof.preB (amp m i) _ _ _ 1 1 (@Cash.Proof.epsL ℝ q11 Cash.Proof.eps)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q18 rfl
   have q20 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre i 1 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (amp m i) _ _ _ 2 q20) rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q17 q19) (@Cash.Proof.normAtom ℝ q11 i) q21
   let q23 := Cash.Proof.pre (amp m i) 2 (Cash.Proof.pre i 1 Cash.Proof.eps)
   have q24 := Cash.Proof.preL (dev w z) _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (dev w z)) q22 q25
   let q27 := Cash.Proof.pre (dev w z) 1 q23
   have q28 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q27)
   have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 (@Eq.refl Bool true)
   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 C) q26 q29
   let q31 : ℝ := Nat.cast (m i)
   let q32 := Band.mu q9
   have q33 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre q32 1 Cash.Proof.eps)
   have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q33) rfl
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q31) (@Cash.Proof.normAtom ℝ q11 q32) q34
   let q36 := q13⁻¹
   have q37 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre q36 1 Cash.Proof.eps)
   have q38 := Cash.Proof.preL q31 _ _ _ 1 (Cash.Proof.preL q32 _ _ _ 1 q37)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 (@Eq.refl Bool true)
   have q40 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q11 q36) q39
   have q41 := Eq.trans (@Cash.Rules.div_rule ℝ q11 (q31 * q32) q13) q40
   let q42 := Cash.Proof.pre (Batch.e x) 1 Cash.Proof.eps
   have q43 := Cash.Proof.preL q36 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q42)
   have q44 := Cash.Proof.preL q31 _ _ _ 1 (Cash.Proof.preL q32 _ _ _ 1 q43)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
   have q46 := Cash.Proof.normMul _ _ _ _ _ q41 (@Cash.Proof.normAtom ℝ q11 (Batch.e x)) q45
   let q47 := Cash.Proof.pre q36 1 q42
   let q48 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 q47)
   have q49 := @Cash.Proof.cLeaf ℝ q11 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Batch.h x)) (Cash.Proof.normNeg _ _ _ q46 q49) (@Cash.Proof.aj ℝ _ _ _)
   let q51 := Cash.Proof.pre (Batch.h x) 1 Cash.Proof.eps
   have q52 := @Cash.Proof.cLeaf ℝ q11 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q11 q48 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q51) (Cash.Proof.leaf ⟨0, 1, 0⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) Cash.Proof.z Cash.Proof.z Cash.Proof.z q52 q53
     (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q55 := Cash.Proof.normSub _ _ _ _ _ q30 (Cash.Proof.normNeg _ _ _ q50 q54) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 e
   have q57 := @Cash.Proof.preL ℝ _ q13 Cash.Proof.eps q47 q47 1 (@Cash.Proof.epsL ℝ q11 q47)
   let q58 := Cash.Proof.pre q13 1 Cash.Proof.eps
   let q59 := Cash.Proof.pre q13 1 q47
   have q60 := Cash.Proof.preR q31 _ _ _ 1 (@Cash.Proof.preR ℝ _ q32 q58 q47 q59 1 q57)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   let q62 := Cash.Proof.pre C 1 q27
   have q63 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q62)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q63 (@Eq.refl Bool true)
   let q65 := Cash.Proof.pre q13 1 q62
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q67 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 q59)
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q67
   have q69 := Cash.Proof.mulR _ _ _ _ _ _ q64 q61 (@Cash.Proof.aj ℝ q11 q66 q68)
   have q70 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q51)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q70 rfl
   let q72 := Cash.Proof.pre q13 1 q51
   have q73 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) (Cash.Proof.node q66 q68)
   have q74 := Cash.Proof.hmul _ _ _ _ _ q16 q56 (Cash.Proof.mulR _ _ _ _ _ _ q71 q69 q73)
   have q77 := fun (q75 : 0 < q36) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q36 _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q36) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q11)
     (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q75
   have q79 := @Cash.Proof.cLeaf ℝ q11 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) q79
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q11) q80 (@Cash.Proof.azl ℝ q11 q81)
   have q84 := fun (q78 : q13 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q82 q78
   have q85 := And.right (And.right (@Cash.Rules.inv_rule ℝ q11 q13))
   have q88 := fun (q86 : Cash.Proof.Holds Cash.Proof.Kind.ge q81) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q81 _ _ q86 q16 (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)))
   have q89 := Or.resolve_right (Or.imp q77 q84 (And.left q85)) q88
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ _ _ 1 q37) rfl
   have q91 := Cash.Proof.preL U _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q42)
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
   have q93 := Cash.Proof.preL q32 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q42)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q93) (@Eq.refl Bool true)
   let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 q42))
   let q96 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre U 1 q42)
   have q97 := Cash.Proof.mulL _ _ _ _ _ _ q94 q92 (@Cash.Proof.aj ℝ q11 q95 q96)
   let q98 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 Cash.Proof.eps)
   have q99 := @Cash.Proof.cLeaf ℝ q11 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre U 1 Cash.Proof.eps)
   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
   have q102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 U) (Cash.Proof.normNeg _ _ _ q35 q99) (@Cash.Proof.ajs ℝ q11 q100 q101)
   have q103 := Cash.Proof.normMul _ _ _ _ _ q102 (@Cash.Proof.normAtom ℝ q11 (Batch.e x)) q97
   let q104 := Band.ell q9
   let q105 := Cash.Proof.pre q104 1 Cash.Proof.eps
   have q106 := Cash.Proof.preL q31 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q105)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 rfl
   have q108 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q31) (@Cash.Proof.normAtom ℝ q11 q104) q107
   let q109 := Cash.Proof.pre q31 1 q105
   have q110 := @Cash.Proof.cLeaf ℝ q11 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) (Cash.Proof.normNeg _ _ _ q108 q110) (@Cash.Proof.ajs ℝ _ _ _)
   let q112 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q113 := @Cash.Proof.cLeaf ℝ q11 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q114 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q11 q5) q113
   let q115 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q115
   have q117 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q109) q116) (Cash.Proof.leaf ⟨0, 1, 0⟩ q112)
   have q118 := Cash.Proof.preL q32 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q115)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q118) (@Eq.refl Bool true)
   have q120 := Cash.Proof.preL q32 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q105)
   have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q31 _ _ _ 1 1 q120) (@Eq.refl Bool true)
   let q122 := Cash.Proof.pre q31 2 (Cash.Proof.pre q32 1 q105)
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   let q124 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 q115)
   let q125 := Cash.Proof.leaf ⟨0, 1, 0⟩ q124
   have q126 := Cash.Proof.mulR _ _ _ _ _ _ q121 q119 (@Cash.Proof.ajs ℝ q11 q123 q125)
   have q127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ q31 _ q105 _ 1 (@Cash.Proof.preL ℝ _ U _ q105 q105 1 (@Cash.Proof.epsL ℝ q11 q105))) rfl
   have q128 := Cash.Proof.preL U _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q115)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   let q130 := Cash.Proof.pre q31 1 (Cash.Proof.pre U 1 q105)
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q130
   let q132 := Cash.Proof.pre U 1 q115
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   have q134 := Cash.Proof.mulR _ _ _ _ _ _ q127 q129 (@Cash.Proof.aj ℝ q11 q131 q133)
   have q135 := Cash.Proof.mulL _ _ _ _ _ _ q126 q134 (@Cash.Proof.ajs ℝ _ _ _)
   have q136 := Cash.Proof.preL q32 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q112)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q136) (@Eq.refl Bool true)
   have q138 := Cash.Proof.preL U _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q112)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q138 rfl
   have q140 := Cash.Proof.mulL _ _ _ _ _ _ q137 q139 (@Cash.Proof.aj ℝ _ _ _)
   have q141 := Cash.Proof.mulR _ _ _ _ _ _ q135 q140 (@Cash.Proof.ajs ℝ _ _ _)
   have q142 := Cash.Proof.normMul _ _ _ _ _ q102 (Cash.Proof.normSub _ _ _ _ _ q111 q114 q117) q141
   let q143 := Cash.Proof.pre U 1 q112
   have q144 := @Cash.Proof.cLeaf ℝ q11 q143 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q145 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 q112)
   have q146 := @Cash.Proof.cLeaf ℝ q11 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q147 := Cash.Proof.both _ _ _ _ _ _ _ q146 q144 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q148 := @Cash.Proof.cLeaf ℝ q11 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q149 := @Cash.Proof.cLeaf ℝ q11 q132 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q130
   let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q132
   have q152 := @Cash.Proof.both ℝ _ q131 q133 q150 q151 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q149 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q153 := @Cash.Proof.cLeaf ℝ q11 q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q154 := @Cash.Proof.cLeaf ℝ q11 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q155 := Cash.Proof.leaf ⟨1, 0, 0⟩ q124
   let q156 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
   have q157 := @Cash.Proof.both ℝ _ q125 q123 q155 q156 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q154 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q158 := Cash.Proof.both _ _ _ _ _ _ _ q152 q157 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q159 := Cash.Proof.both _ _ _ _ _ _ _ q147 q158 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q160 := Cash.Proof.normNeg ((U - q10) * (q2 - q31 * q104 - q5)) _ _ q142 q159
   let q161 := Cash.Proof.node q95 q150
   have q162 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q95 q150) (@Cash.Proof.aj ℝ q11 q161 q151)
   let q163 := Cash.Proof.node q155 q96
   have q164 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q96 q155) (@Cash.Proof.aj ℝ q11 q163 q156)
   let q165 := Cash.Proof.node q161 q151
   let q166 := Cash.Proof.node q163 q156
   have q167 := Cash.Proof.both _ _ _ _ _ _ _ q162 q164 (@Cash.Proof.aj ℝ q11 q165 q166)
   let q168 := Cash.Proof.leaf ⟨0, 1, 0⟩ q145
   let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q143
   let q170 := Cash.Proof.node q168 q169
   have q171 := @Cash.Proof.aj ℝ q11 q170 (Cash.Proof.node q165 q166)
   have q172 := Cash.Proof.normSub ((U - q10) * Batch.e x) _ _ _ _ q103 q160 (Cash.Proof.right1 _ _ _ _ _ q167 q171)
   have q173 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q172 bound
   have q174 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.preL ℝ _ q13 _ q112 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q112 q112 1 (@Cash.Proof.epsL ℝ q11 q112)))
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q31 _ _ _ 1 q174) rfl
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ q143 _ 1 (@Cash.Proof.preR ℝ _ U _ q112 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q112 q112 1 (@Cash.Proof.epsL ℝ q11 q112)))) rfl
   have q177 := Cash.Proof.mulR _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ _ _)
   have q178 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.preL ℝ _ q13 _ q42 q47 1 q43)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q31 _ _ _ 1 q178) (@Eq.refl Bool true)
   have q180 := Cash.Proof.preR q31 _ _ _ 1 (@Cash.Proof.preL ℝ _ q13 _ _ _ 1 (@Cash.Proof.preR ℝ _ U _ q105 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q105 q105 1 (@Cash.Proof.epsL ℝ q11 q105))))
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   have q182 := Cash.Proof.mulR _ _ _ _ _ _ q179 q181 (@Cash.Proof.ajs ℝ _ _ _)
   have q183 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ q132 _ 1 (@Cash.Proof.preR ℝ _ U _ q115 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q115 q115 1 (@Cash.Proof.epsL ℝ q11 q115)))) rfl
   have q184 := Cash.Proof.mulR _ _ _ _ _ _ q182 q183 (@Cash.Proof.ajs ℝ _ _ _)
   have q185 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.preL ℝ _ q13 _ q115 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q115 q115 1 (@Cash.Proof.epsL ℝ q11 q115)))
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q31 _ _ _ 1 q185) rfl
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ _ _ 1 (@Cash.Proof.preR ℝ _ U _ q42 q47 1 q43)) rfl
   let q188 := Cash.Proof.pre q36 1 q115
   let q189 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 (Cash.Proof.pre q13 1 q188))
   let q190 := Cash.Proof.leaf ⟨1, 0, 0⟩ q189
   let q191 := Cash.Proof.pre U 1 q47
   let q192 := Cash.Proof.pre q13 1 q191
   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q192
   have q194 := Cash.Proof.mulR _ _ _ _ _ _ q186 q187 (@Cash.Proof.ajs ℝ q11 q190 q193)
   have q195 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.preL ℝ _ q13 _ q105 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q105 q105 1 (@Cash.Proof.epsL ℝ q11 q105)))
   have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q31 _ _ _ 2 q195) rfl
   have q197 := Cash.Proof.mulR _ _ _ _ _ _ q194 q196 (@Cash.Proof.aj ℝ _ _ _)
   have q198 := Cash.Proof.mulR _ _ _ _ _ _ q184 q197 (@Cash.Proof.ajs ℝ _ _ _)
   have q199 := Cash.Proof.mulR _ _ _ _ _ _ q177 q198 (@Cash.Proof.ajs ℝ _ _ _)
   have q200 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q16 q89 q90) q173 q199
   have q203 := fun (q201 : q13 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q82 q201
   have q205 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) (@Cash.Proof.normAtom ℝ q11 q36) q90
   let q206 := Cash.Proof.pre q13 1 (Cash.Proof.pre q36 1 Cash.Proof.eps)
   have q207 := @Cash.Proof.cLeaf ℝ q11 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q208 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q206)
   have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) (Cash.Proof.normNeg _ _ _ q205 q207) q208
   have q211 := fun (q204 : q13 * q36 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q209 q204
   have q214 := fun (q212 : Cash.Proof.Holds Cash.Proof.Kind.eq q81) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q81 _ _ q212 q16 (@Cash.Proof.cLeaf ℝ _ q58 _ _ (@Eq.refl Bool true)))
   have q215 := Or.resolve_left (Or.imp q203 q211 (And.right (And.right q85))) q214
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preB ℝ _ q13 _ q143 _ 1 1 (@Cash.Proof.preR ℝ _ U _ q112 _ 1 (@Cash.Proof.preL ℝ _ q36 _ q112 q112 1 (@Cash.Proof.epsL ℝ q11 q112)))) rfl
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.preL ℝ _ q13 _ q132 _ 1 (@Cash.Proof.preR ℝ _ U _ q115 q188 1 (@Cash.Proof.preL ℝ _ q36 _ q115 q115 1 (@Cash.Proof.epsL ℝ q11 q115)))) rfl
   have q218 := Cash.Proof.mulR _ _ _ _ _ _ q216 q217 (@Cash.Proof.ajs ℝ _ _ _)
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q11 q132) (@Eq.refl Bool true)
   let q220 := Cash.Proof.pre q13 1 q143
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q220) (@Eq.refl Bool true)
   let q222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q220
   let q223 := Cash.Proof.leaf ⟨1, 0, 1⟩ q132
   have q224 := Cash.Proof.mulR _ _ _ _ _ _ q221 q219 (@Cash.Proof.aj ℝ q11 q222 q223)
   let q225 := Cash.Proof.pre U 1 q188
   let q226 := Cash.Proof.pre q13 1 q225
   let q227 := Cash.Proof.pre q36 1 q112
   let q228 := Cash.Proof.pre U 1 q227
   let q229 := Cash.Proof.pre q13 2 q228
   have q230 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.node q222 q223) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ q226) (Cash.Proof.leaf ⟨0, 1, 0⟩ q229))
   have q231 := Cash.Proof.heqMul _ _ _ q215 (Cash.Proof.mulL _ _ _ _ _ _ q224 q218 q230)
   have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q226) (@Eq.refl Bool true)
   have q233 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q11 q229) (@Eq.refl Bool true)
   let q234 := Cash.Proof.leaf ⟨0, 1, 0⟩ q226
   let q235 := Cash.Proof.leaf ⟨0, 2, 0⟩ q229
   have q236 := Cash.Proof.mulL _ _ _ _ _ _ q232 q233 (@Cash.Proof.aj ℝ q11 q234 q235)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q220) (@Eq.refl Bool true)
   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q132) (@Eq.refl Bool true)
   let q239 := Cash.Proof.leaf ⟨2, 0, 0⟩ q220
   have q240 := Cash.Proof.mulL _ _ _ _ _ _ q237 q238 (@Cash.Proof.aj ℝ q11 q239 q133)
   have q241 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q234 q235) (Cash.Proof.node q239 q133)
   have q242 := Cash.Proof.heqMul _ _ _ q231 (Cash.Proof.mulL _ _ _ _ _ _ q236 q240 q241)
   have q243 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps)
   have q244 := Cash.Proof.preL q31 _ _ _ 1 (Cash.Proof.preL q32 _ _ _ 1 q243)
   have q245 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q244 (@Eq.refl Bool true)
   have q246 := Cash.Proof.normMul _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q11 (Batch.e z)) q245
   let q247 := |rdLog K|
   let q248 := Cash.Proof.pre q247 1 Cash.Proof.eps
   have q249 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q248)
   have q250 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q249 rfl
   have q251 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) (@Cash.Proof.normAtom ℝ q11 q247) q250
   have q252 := Cash.Proof.normAdd _ (d K * q247) _ _ _ (@Cash.Proof.normAdd ℝ _ _ q13 _ _ _ (@Cash.Proof.normOne ℝ q11) (@Cash.Proof.normAtom ℝ q11 q13) (@Cash.Proof.aj ℝ _ _ _)) q251 (@Cash.Proof.left0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q253 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre D 1 Cash.Proof.eps)
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q253 rfl
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preR ℝ _ q13 _ q248 _ 1 (@Cash.Proof.preL ℝ _ D _ q248 q248 1 (@Cash.Proof.epsL ℝ q11 q248))) rfl
   let q256 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)
   let q257 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 (Cash.Proof.pre D 1 q248))
   have q258 := Cash.Proof.mulR _ _ _ _ _ _ q254 q255 (@Cash.Proof.ajs ℝ q11 q256 q257)
   have q259 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q13 _ _ _ 1 q253) rfl
   let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 (Cash.Proof.pre D 1 Cash.Proof.eps))
   have q261 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q257 q256) q260
   have q262 := Cash.Proof.normMul _ (1 + d K + d K * q247) _ _ _ (@Cash.Proof.normAtom ℝ q11 D) q252 (Cash.Proof.mulR _ _ _ _ _ _ q258 q259 q261)
   have q263 := Cash.Proof.preL q247 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q27)
   let q264 := Cash.Proof.pre q247 1 q27
   have q265 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.preL ℝ _ D q248 q27 q264 1 q263)
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 (@Eq.refl Bool true)
   have q267 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q27)
   have q268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q267 rfl
   let q269 := Cash.Proof.pre q13 1 (Cash.Proof.pre D 1 q264)
   let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ q269
   let q271 := Cash.Proof.pre D 1 q27
   let q272 := Cash.Proof.leaf ⟨1, 0, 0⟩ q271
   have q273 := Cash.Proof.mulL _ _ _ _ _ _ q266 q268 (@Cash.Proof.ajs ℝ q11 q270 q272)
   have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q267) rfl
   let q275 := Cash.Proof.node q272 q270
   let q276 := Cash.Proof.pre q13 1 q271
   let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ q276
   have q278 := Cash.Proof.mulL _ _ _ _ _ _ q273 q274 (@Cash.Proof.aj ℝ q11 q275 q277)
   have q279 := Cash.Proof.normAdd (s * Batch.e z) _ _ _ _ q246 (Cash.Proof.normMul _ _ _ _ _ q262 q26 q278) (@Cash.Proof.right1 ℝ _ q275 q277 _ _ _ (@Cash.Proof.aj ℝ _ _ q277) (@Cash.Proof.aj ℝ _ q275 _))
   have q280 := @Cash.Proof.cLeaf ℝ q11 q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q118) rfl
   have q282 := @Cash.Proof.normMul ℝ _ (q31 * q32) q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q98) q116 q155 q35 (@Cash.Proof.normAtom ℝ q11 q2) q281
   let q283 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 (Cash.Proof.pre (Batch.e z) 1 Cash.Proof.eps))
   let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ q283
   let q285 := Cash.Proof.node q125 q277
   have q286 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q277 q125) (@Cash.Proof.aj ℝ q11 q284 q285)
   have q287 := @Cash.Proof.aj ℝ q11 q275 (Cash.Proof.node q284 q285)
   have q288 := Cash.Proof.normSub _ _ _ _ _ q279 (Cash.Proof.normNeg (s * q2) _ _ q282 q280) (Cash.Proof.left1 _ _ _ _ _ q286 q287)
   have q289 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q288 h₁
   let q290 := Cash.Proof.node q235 q270
   have q291 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q235 q270) (@Cash.Proof.aj ℝ q11 q234 q290)
   let q292 := Cash.Proof.node q234 q290
   have q293 := Cash.Proof.right1 _ _ _ _ _ q291 (@Cash.Proof.aj ℝ q11 q272 q292)
   let q294 := Cash.Proof.node q239 q284
   have q295 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q239 q284) (@Cash.Proof.aj ℝ q11 q294 q133)
   let q296 := Cash.Proof.node q294 q133
   have q297 := Cash.Proof.right0 _ _ _ _ _ q295 (@Cash.Proof.aj ℝ q11 q296 q285)
   have q298 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q272 q292) (Cash.Proof.node q296 q285)
   have q299 := Cash.Proof.hadd _ _ _ _ _ q242 q289 (Cash.Proof.both _ _ _ _ _ _ _ q293 q297 q298)
   have q300 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ U _ _ _ 1 q37) rfl
   have q301 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 U) (@Cash.Proof.normAtom ℝ q11 q36) q300
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ U _ q42 q47 1 q43) rfl
   have q303 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q11 U q13) q301) (@Cash.Proof.normAtom ℝ q11 (Batch.e x)) q302
   have q304 := @Cash.Proof.cLeaf ℝ q11 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q305 := @Cash.Proof.normNeg ℝ _ (U / d K * Batch.e x) (Cash.Proof.leaf ⟨1, 0, 0⟩ q191) (Cash.Proof.leaf ⟨0, 1, 0⟩ q191) q303 q304
   have q306 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 (Batch.h x)) q305 (@Cash.Proof.aj ℝ _ _ _)
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q58) rfl
   have q308 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q11 2) (@Cash.Proof.normAtom ℝ q11 q13) q307
   have q309 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q112)
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q309 rfl
   have q311 := Cash.Proof.normMul _ _ _ _ _ q308 (@Cash.Proof.normAtom ℝ q11 q5) q310
   have q312 := Cash.Proof.normAdd _ (q4 * q5) _ _ _ (@Cash.Proof.normAtom ℝ q11 q2) q311 (@Cash.Proof.ajs ℝ _ q116 _)
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preR ℝ _ q13 _ q112 q228 1 (@Cash.Proof.preL ℝ _ U _ q112 q227 1 (@Cash.Proof.preL ℝ _ q36 _ q112 q112 1 (@Cash.Proof.epsL ℝ q11 q112)))) rfl
   have q314 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ U _ q115 q188 1 (@Cash.Proof.preL ℝ _ q36 _ q115 q115 1 (@Cash.Proof.epsL ℝ q11 q115))) rfl
   let q315 := Cash.Proof.pre q13 1 q228
   have q316 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ q315) (Cash.Proof.leaf ⟨1, 0, 0⟩ q225)
   have q317 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q11 U q13) q301) q312 (Cash.Proof.mulR _ _ _ _ _ _ q313 q314 q316)
   have q318 := Cash.Proof.normAdd _ q6 _ _ _ q306 q317 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q320 := @Cash.Proof.preL ℝ _ q13 Cash.Proof.eps q191 q191 1 (@Cash.Proof.epsL ℝ q11 q191)
   have q321 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q320 (@Eq.refl Bool true)
   have q322 := @Cash.Proof.preL ℝ _ q13 Cash.Proof.eps q225 q225 1 (@Cash.Proof.epsL ℝ q11 q225)
   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q322 (@Eq.refl Bool true)
   have q324 := @Cash.Proof.preB ℝ _ q13 Cash.Proof.eps q228 q228 1 1 (@Cash.Proof.epsL ℝ q11 q228)
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q324 (@Eq.refl Bool true)
   let q326 := Cash.Proof.leaf ⟨1, 0, 0⟩ q226
   let q327 := Cash.Proof.leaf ⟨2, 0, 0⟩ q229
   have q328 := Cash.Proof.mulR _ _ _ _ _ _ q323 q325 (@Cash.Proof.aj ℝ q11 q326 q327)
   let q329 := Cash.Proof.leaf ⟨0, 1, 0⟩ q192
   let q330 := Cash.Proof.node q326 q327
   have q331 := Cash.Proof.mulR _ _ _ _ _ _ q321 q328 (@Cash.Proof.aj ℝ q11 q329 q330)
   let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
   have q333 := @Cash.Proof.ajs ℝ q11 q332 (Cash.Proof.node q329 q330)
   have q334 := Cash.Proof.normMul _ q7 _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) q318 (Cash.Proof.mulR _ _ _ _ _ _ q319 q331 q333)
   have q335 := Cash.Proof.preR q32 _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q105)
   have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB q31 _ _ _ 1 1 q335) (@Eq.refl Bool true)
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q31 q105 _ _ 1 (@Cash.Proof.preR ℝ _ U q105 _ q105 1 (@Cash.Proof.epsR ℝ q11 q105))) rfl
   let q338 := Cash.Proof.node q150 q156
   have q339 := @Cash.Proof.mulR ℝ _ q101 q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ q109) q156 q150 q338 q336 q337 (@Cash.Proof.ajs ℝ q11 q156 q150)
   have q340 := @Cash.Proof.cLeaf ℝ q11 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q341 := @Cash.Proof.cLeaf ℝ q11 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q342 := @Cash.Proof.both ℝ _ q150 q156 q131 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q340 q341 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q343 := @Cash.Proof.normNeg ℝ _ (q31 * q104 * (U - q10)) q338 (Cash.Proof.node q131 q123) (Cash.Proof.normMul _ _ _ _ _ q108 q102 q339) q342
   have q344 := Cash.Proof.normSub q8 _ _ _ _ q334 q343 (@Cash.Proof.left1 ℝ _ _ q332 _ _ _ (@Cash.Proof.right0 ℝ _ q131 q123 q332 _ _ (@Cash.Proof.ajs ℝ _ q332 q131) (@Cash.Proof.aj ℝ _ _ q123)) (@Cash.Proof.aj ℝ _ _ _))
   have q345 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre C 1 Cash.Proof.eps)
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q345) rfl
   have q347 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 q13) (@Cash.Proof.normAtom ℝ q11 C) q346
   have q348 := Cash.Proof.normAdd (d K * C) _ _ _ _ q347 q262 (@Cash.Proof.right0 ℝ _ _ q260 _ _ _ (@Cash.Proof.right1 ℝ _ q257 q256 _ _ _ (@Cash.Proof.ajs ℝ _ _ q256) (@Cash.Proof.aj ℝ _ q257 _)) (@Cash.Proof.aj ℝ _ _ q260))
   have q349 := @Cash.Proof.epsL ℝ q11 (Cash.Proof.pre M 1 Cash.Proof.eps)
   have q350 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q349) rfl
   have q351 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 D) (@Cash.Proof.normAtom ℝ q11 M) q350
   let q352 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 Cash.Proof.eps)
   have q353 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q352) rfl
   have q354 := Cash.Proof.preR q13 _ _ _ 1 (@Cash.Proof.epsR ℝ q11 q352)
   have q355 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q354 rfl
   let q356 := Cash.Proof.leaf ⟨1, 0, 0⟩ q352
   let q357 := Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q13 1 q352)
   have q358 := Cash.Proof.mulR _ _ _ _ _ _ q353 q355 (@Cash.Proof.ajs ℝ q11 q356 q357)
   have q359 := Cash.Proof.normMul _ (1 + q4) _ _ _ q351 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q11) q308 (@Cash.Proof.aj ℝ _ _ _)) q358
   let q360 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 (Cash.Proof.pre C 1 Cash.Proof.eps))
   let q361 := Cash.Proof.node q357 q360
   have q362 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q360 q357) (@Cash.Proof.aj ℝ q11 q256 q361)
   let q363 := Cash.Proof.node q256 q361
   have q364 := Cash.Proof.left1 _ _ _ _ _ q362 (@Cash.Proof.aj ℝ q11 q257 q363)
   have q365 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q257 q363) (Cash.Proof.node q260 q356)
   have q366 := Cash.Proof.both _ _ _ _ _ _ _ q364 (@Cash.Proof.aj ℝ q11 q260 q356) q365
   let q367 := Cash.Proof.pre (dev w z) 1 Cash.Proof.eps
   have q368 := Cash.Proof.preL q247 _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q367)
   have q369 := Cash.Proof.preL q13 _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q368)
   have q370 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q369 rfl
   have q371 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q367)
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q371 rfl
   have q373 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ q13 q352 q367 _ 1 (@Cash.Proof.preL ℝ _ D _ q367 _ 1 (@Cash.Proof.preL ℝ _ M _ q367 q367 1 (@Cash.Proof.epsL ℝ q11 q367)))) rfl
   have q374 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q367)
   have q375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q374) rfl
   let q376 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q367)
   have q377 := @Cash.Proof.aj ℝ q11 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q13 1 q376)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 (Cash.Proof.pre C 1 q367)))
   have q378 := Cash.Proof.mulL _ _ _ _ _ _ q372 (Cash.Proof.mulL _ _ _ _ _ _ q373 q375 q377) (@Cash.Proof.ajs ℝ _ _ _)
   have q379 := Cash.Proof.mulL _ _ _ _ _ _ q370 q378 (@Cash.Proof.aj ℝ _ _ _)
   have q380 := Cash.Proof.preL M _ _ _ 1 (@Cash.Proof.epsL ℝ q11 q367)
   have q381 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q380) rfl
   have q382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q371) rfl
   have q383 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 (Cash.Proof.pre D 1 q367))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q376)
   have q384 := Cash.Proof.mulL _ _ _ _ _ _ q379 (Cash.Proof.mulL _ _ _ _ _ _ q382 q381 q383) (@Cash.Proof.ajs ℝ _ _ _)
   have q385 := Cash.Proof.normMul _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q348 q359 q366) (@Cash.Proof.normAtom ℝ q11 (dev w z)) q384
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ D _ q23 _ 1 (@Cash.Proof.preL ℝ _ M q367 q23 q27 1 q24)) rfl
   have q387 := Cash.Proof.preL q13 _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q24)
   have q388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q387 rfl
   let q389 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 q27)
   let q390 := Cash.Proof.leaf ⟨1, 0, 0⟩ q389
   have q391 := Cash.Proof.mulL _ _ _ _ _ _ q386 q388 (@Cash.Proof.aj ℝ q11 q390 q277)
   have q392 := @Cash.Proof.preL ℝ _ D (Cash.Proof.pre q247 1 q367) q23 q264 1 (Cash.Proof.preL q247 _ _ _ 1 q24)
   have q393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q392) (@Eq.refl Bool true)
   have q394 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.preL ℝ _ D _ q23 _ 1 (@Cash.Proof.preL ℝ _ M q367 q23 q27 1 q24))
   have q395 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q394 rfl
   have q396 := Cash.Proof.preL q13 _ _ _ 1 (Cash.Proof.preL C _ _ _ 1 q24)
   have q397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q396 rfl
   let q398 := Cash.Proof.pre q13 1 q389
   let q399 := Cash.Proof.leaf ⟨2, 0, 0⟩ q398
   have q400 := Cash.Proof.mulL _ _ _ _ _ _ q395 q397 (@Cash.Proof.ajs ℝ q11 q399 q66)
   have q401 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q24) rfl
   have q402 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q66 q399) q272
   have q403 := Cash.Proof.mulL _ _ _ _ _ _ q393 (Cash.Proof.mulL _ _ _ _ _ _ q400 q401 q402) (@Cash.Proof.ajs ℝ _ q270 _)
   have q404 := Cash.Proof.mulL _ _ _ _ _ _ q391 q403 (@Cash.Proof.ajs ℝ _ _ _)
   have q405 := Cash.Proof.normMul (guardFee K C D M * dev w z) _ _ _ _ q385 q22 q404
   have q406 := Cash.Proof.normAdd (q10 * Batch.e z) _ _ _ _ q246 q405 (@Cash.Proof.right1 ℝ _ _ _ q284 _ _ (@Cash.Proof.right0 ℝ _ q390 q277 q284 _ _ (@Cash.Proof.ajs ℝ _ q284 q390) (@Cash.Proof.aj ℝ _ _ q277)) (@Cash.Proof.aj ℝ _ _ _))
   have q407 := @Cash.Proof.cLeaf ℝ q11 q269 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q408 := @Cash.Proof.cLeaf ℝ q11 q271 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q409 := @Cash.Proof.cLeaf ℝ q11 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q410 := @Cash.Proof.cLeaf ℝ q11 q398 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   let q411 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   let q412 := Cash.Proof.leaf ⟨0, 2, 0⟩ q398
   have q413 := @Cash.Proof.both ℝ _ q66 q399 q411 q412 Cash.Proof.z Cash.Proof.z Cash.Proof.z q409 q410 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q414 := Cash.Proof.both _ _ _ _ _ _ _ q413 q408 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q415 := Cash.Proof.both _ _ _ _ _ _ _ q414 q407 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q416 := @Cash.Proof.cLeaf ℝ q11 q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q417 := @Cash.Proof.cLeaf ℝ q11 q389 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q418 := @Cash.Proof.cLeaf ℝ q11 q283 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q419 := Cash.Proof.leaf ⟨0, 1, 0⟩ q389
   let q420 := Cash.Proof.leaf ⟨0, 1, 0⟩ q283
   have q421 := @Cash.Proof.both ℝ _ q390 q284 q419 q420 Cash.Proof.z Cash.Proof.z Cash.Proof.z q417 q418 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q422 := Cash.Proof.both _ _ _ _ _ _ _ q421 q416 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q423 := Cash.Proof.both _ _ _ _ _ _ _ q415 q422 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   let q424 := Cash.Proof.node q329 q412
   have q425 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q329 q412) (@Cash.Proof.aj ℝ q11 q411 q424)
   let q426 := Cash.Proof.node q411 q424
   let q427 := Cash.Proof.leaf ⟨0, 1, 0⟩ q271
   have q428 := Cash.Proof.right0 _ _ _ _ _ q425 (@Cash.Proof.aj ℝ q11 q426 q427)
   let q429 := Cash.Proof.leaf ⟨0, 1, 0⟩ q269
   let q430 := Cash.Proof.node q327 q429
   have q431 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q327 q429) (@Cash.Proof.aj ℝ q11 q326 q430)
   let q432 := Cash.Proof.node q426 q427
   let q433 := Cash.Proof.node q326 q430
   have q434 := Cash.Proof.both _ _ _ _ _ _ _ q428 q431 (@Cash.Proof.aj ℝ q11 q432 q433)
   let q435 := Cash.Proof.node q419 q420
   let q436 := Cash.Proof.node q131 q435
   have q437 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q131 q435) (@Cash.Proof.aj ℝ q11 q436 q332)
   let q438 := Cash.Proof.leaf ⟨0, 1, 0⟩ q276
   let q439 := Cash.Proof.node q436 q332
   let q440 := Cash.Proof.node q438 q123
   have q441 := Cash.Proof.both _ _ _ _ _ _ _ q437 (@Cash.Proof.ajs ℝ q11 q123 q438) (@Cash.Proof.aj ℝ q11 q439 q440)
   have q442 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q432 q433) (Cash.Proof.node q439 q440)
   have q443 := Cash.Proof.normSub _ _ _ _ _ q344 (Cash.Proof.normNeg _ _ _ q406 q423) (Cash.Proof.both _ _ _ _ _ _ _ q434 q441 q442)
   have q445 := @Cash.Proof.right1 ℝ _ q426 q427 q272 Cash.Proof.z q426 q408 (@Cash.Proof.azr ℝ q11 q426)
   have q446 := @Cash.Proof.cLeaf ℝ q11 q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q447 := @Cash.Proof.cLeaf ℝ q11 q229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q448 := @Cash.Proof.both ℝ _ q235 q270 q327 q429 Cash.Proof.z Cash.Proof.z Cash.Proof.z q447 q407 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q449 := @Cash.Proof.both ℝ _ q234 q290 q326 q430 Cash.Proof.z Cash.Proof.z Cash.Proof.z q446 q448 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q450 := @Cash.Proof.both ℝ _ q272 q292 q432 q433 q426 Cash.Proof.z q426 q445 q449 (@Cash.Proof.azr ℝ q11 q426)
   have q451 := @Cash.Proof.right1 ℝ _ q419 q420 q284 Cash.Proof.z q419 q418 (@Cash.Proof.azr ℝ q11 q419)
   let q452 := Cash.Proof.node q239 q131
   have q453 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q239 q131) q451 (@Cash.Proof.aj ℝ q11 q452 q419)
   let q454 := Cash.Proof.node q452 q419
   let q455 := Cash.Proof.node q332 q133
   have q456 := Cash.Proof.both _ _ _ _ _ _ _ q453 (@Cash.Proof.ajs ℝ q11 q133 q332) (@Cash.Proof.aj ℝ q11 q454 q455)
   have q457 := @Cash.Proof.left1 ℝ _ q125 q277 q438 Cash.Proof.z q125 q416 (@Cash.Proof.azr ℝ q11 q125)
   let q458 := Cash.Proof.node q125 q123
   have q459 := @Cash.Proof.right0 ℝ _ q438 q123 q285 q125 q458 q457 (@Cash.Proof.aj ℝ q11 q125 q123)
   have q460 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q454 q455) q458
   have q461 := Cash.Proof.both _ _ _ _ _ _ _ q450 (Cash.Proof.both _ _ _ _ _ _ _ q456 q459 q460) (@Cash.Proof.aj ℝ _ q426 _)
   have q463 := Cash.Proof.preL q13 _ _ _ 1 (@Cash.Proof.preL ℝ _ D _ q27 _ 1 (@Cash.Proof.preL ℝ _ M _ q27 q27 1 (@Cash.Proof.epsL ℝ q11 q27)))
   have q464 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q463 rfl
   have q465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ D _ q27 _ 1 (@Cash.Proof.preL ℝ _ M _ q27 q27 1 (@Cash.Proof.epsL ℝ q11 q27))) rfl
   have q466 := @Cash.Proof.mulL ℝ _ q357 q356 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) q399 q390 (Cash.Proof.node q399 q390) q464 q465 (@Cash.Proof.aj ℝ q11 q399 q390)
   have q467 := @Cash.Proof.epsR ℝ q11 (Cash.Proof.pre U 1 Cash.Proof.eps)
   have q468 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q13 _ _ _ 1 q467) rfl
   have q469 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q11 U) q308 q468
   have q470 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q13 _ _ _ 1 q138) rfl
   have q471 := Cash.Proof.normMul (U * q4) _ _ _ _ q469 (@Cash.Proof.normAtom ℝ q11 q5) q470
   have q472 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q31 _ _ _ 1 q136) rfl
   have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 rfl
   have q474 := @Cash.Proof.mulL ℝ _ q101 q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ q112) q168 q169 q170 q472 q473 (@Cash.Proof.aj ℝ q11 q168 q169)
   have q475 := Cash.Proof.normMul _ _ _ _ _ q102 (@Cash.Proof.normAtom ℝ q11 q5) q474
   have q476 := Cash.Proof.normAdd ((U - s) * q5) _ _ _ _ q475 q471 (@Cash.Proof.aj ℝ q11 q170 q239)
   have q477 := @Cash.Proof.cLeaf ℝ q11 q220 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q478 := @Cash.Proof.cLeaf ℝ q11 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q479 := @Cash.Proof.cLeaf ℝ q11 q143 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q480 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
   let q481 := Cash.Proof.leaf ⟨0, 1, 0⟩ q143
   have q482 := @Cash.Proof.both ℝ _ q168 q169 q480 q481 Cash.Proof.z Cash.Proof.z Cash.Proof.z q478 q479 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q483 := Cash.Proof.both _ _ _ _ _ _ _ q482 q477 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q484 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q359 q26 q466) (Cash.Proof.normNeg _ _ _ q476 q483) (@Cash.Proof.both ℝ _ q399 q390 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q480 q481 q399 _ _
     (@Cash.Proof.ajs ℝ _ q399 q480) (@Cash.Proof.aj ℝ _ _ q481)) (@Cash.Proof.ajs ℝ _ q390 _) (@Cash.Proof.aj ℝ _ _ _))
   have q485 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q484 h₂
   have q486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 q124) (@Eq.refl Bool true)
   have q487 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q122) (@Eq.refl Bool true)
   have q488 := @Cash.Proof.mulR ℝ _ q125 q123 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q125 q123 q458 q486 q487 (@Cash.Proof.aj ℝ q11 q125 q123)
   have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 q130) (@Eq.refl Bool true)
   have q490 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q132) rfl
   let q491 := Cash.Proof.node q131 q133
   have q492 := @Cash.Proof.mulR ℝ _ q131 q133 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q131 q133 q491 q489 q490 (@Cash.Proof.aj ℝ q11 q131 q133)
   have q493 := Cash.Proof.mulR _ _ _ _ _ _ q492 q488 (@Cash.Proof.aj ℝ q11 q491 q458)
   have q494 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q11 q145) (@Eq.refl Bool true)
   have q495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q11 q143) rfl
   let q496 := Cash.Proof.node q480 q481
   have q497 := @Cash.Proof.mulR ℝ _ q480 q481 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q480 q481 q496 q494 q495 (@Cash.Proof.aj ℝ q11 q480 q481)
   have q498 := @Cash.Proof.aj ℝ q11 q496 (Cash.Proof.node q491 q458)
   have q499 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ q143 q228 1 (@Cash.Proof.preR ℝ _ U _ q112 q227 1 (@Cash.Proof.preL ℝ _ q36 _ q112 q112 1 (@Cash.Proof.epsL ℝ q11 q112)))) rfl
   have q500 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q31 _ _ _ 1 q174) rfl
   let q501 := Cash.Proof.pre q31 1 (Cash.Proof.pre q32 1 (Cash.Proof.pre q13 1 q227))
   let q502 := Cash.Proof.leaf ⟨0, 1, 0⟩ q501
   let q503 := Cash.Proof.leaf ⟨1, 0, 0⟩ q315
   have q504 := Cash.Proof.mulR _ _ _ _ _ _ q500 q499 (@Cash.Proof.aj ℝ q11 q502 q503)
   have q505 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preL ℝ _ q13 _ q132 q225 1 (@Cash.Proof.preR ℝ _ U _ q115 q188 1 (@Cash.Proof.preL ℝ _ q36 _ q115 q115 1 (@Cash.Proof.epsL ℝ q11 q115)))) rfl
   have q506 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   let q507 := Cash.Proof.pre q36 1 q105
   let q508 := Cash.Proof.pre q31 1 (Cash.Proof.pre q13 1 (Cash.Proof.pre U 1 q507))
   let q509 := Cash.Proof.leaf ⟨1, 0, 0⟩ q508
   have q510 := Cash.Proof.mulR _ _ _ _ _ _ q506 q505 (@Cash.Proof.ajs ℝ q11 q509 q234)
   have q511 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q31 _ _ _ 1 q185) rfl
   have q512 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR q31 _ _ _ 2 q195) rfl
   let q513 := Cash.Proof.pre q31 2 (Cash.Proof.pre q32 1 (Cash.Proof.pre q13 1 q507))
   let q514 := Cash.Proof.leaf ⟨0, 1, 0⟩ q513
   have q515 := Cash.Proof.mulR _ _ _ _ _ _ q511 q512 (@Cash.Proof.aj ℝ q11 q190 q514)
   have q516 := @Cash.Proof.ajs ℝ q11 (Cash.Proof.node q234 q509) (Cash.Proof.node q190 q514)
   have q517 := Cash.Proof.mulR _ _ _ _ _ _ q504 (Cash.Proof.mulR _ _ _ _ _ _ q510 q515 q516) (@Cash.Proof.ajs ℝ _ _ _)
   let q518 := Cash.Proof.node q480 q190
   have q519 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q480 q190) (@Cash.Proof.aj ℝ q11 q518 q514)
   let q520 := Cash.Proof.node q234 q481
   have q521 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q481 q234) (@Cash.Proof.aj ℝ q11 q520 q509)
   let q522 := Cash.Proof.node q518 q514
   let q523 := Cash.Proof.node q520 q509
   have q524 := Cash.Proof.both _ _ _ _ _ _ _ q519 q521 (@Cash.Proof.aj ℝ q11 q522 q523)
   let q525 := Cash.Proof.node q502 q133
   have q526 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q11 q133 q502) (@Cash.Proof.aj ℝ q11 q131 q525)
   let q527 := Cash.Proof.node q123 q503
   have q528 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q123 q503) (@Cash.Proof.aj ℝ q11 q125 q527)
   let q529 := Cash.Proof.node q131 q525
   let q530 := Cash.Proof.node q125 q527
   have q531 := Cash.Proof.both _ _ _ _ _ _ _ q526 q528 (@Cash.Proof.aj ℝ q11 q529 q530)
   have q532 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q522 q523) (Cash.Proof.node q529 q530)
   have q533 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q497 q493 q498) q517 (Cash.Proof.both _ _ _ _ _ _ _ q524 q531 q532)
   have q534 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q513) (@Eq.refl Bool true)
   have q535 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q145) (@Eq.refl Bool true)
   have q536 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q189) (@Eq.refl Bool true)
   let q537 := Cash.Proof.leaf ⟨0, 1, 0⟩ q189
   have q538 := Cash.Proof.mulL _ _ _ _ _ _ q535 q536 (@Cash.Proof.aj ℝ q11 q168 q537)
   let q539 := Cash.Proof.leaf ⟨1, 0, 0⟩ q513
   have q540 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q168 q537) q539
   have q541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q508) (@Eq.refl Bool true)
   have q542 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q226) rfl
   have q543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q143) rfl
   let q544 := Cash.Proof.node q326 q169
   have q545 := @Cash.Proof.mulL ℝ _ q234 q481 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q326 q169 q544 q542 q543 (@Cash.Proof.aj ℝ q11 q326 q169)
   let q546 := Cash.Proof.leaf ⟨0, 1, 0⟩ q508
   have q547 := Cash.Proof.mulL _ _ _ _ _ _ q545 q541 (@Cash.Proof.aj ℝ q11 q544 q546)
   have q548 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q538 q534 q540) q547 (@Cash.Proof.aj ℝ _ _ _)
   have q549 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q130) (@Eq.refl Bool true)
   have q550 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q501) (@Eq.refl Bool true)
   have q551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q132) rfl
   let q552 := Cash.Proof.leaf ⟨1, 0, 0⟩ q501
   have q553 := Cash.Proof.mulL _ _ _ _ _ _ q550 q551 (@Cash.Proof.aj ℝ q11 q552 q151)
   let q554 := Cash.Proof.node q552 q151
   have q555 := Cash.Proof.mulL _ _ _ _ _ _ q549 q553 (@Cash.Proof.aj ℝ q11 q150 q554)
   have q556 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q11 q124) (@Eq.refl Bool true)
   have q557 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q122) (@Eq.refl Bool true)
   have q558 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q11 q315) (@Eq.refl Bool true)
   let q559 := Cash.Proof.leaf ⟨0, 1, 0⟩ q315
   have q560 := Cash.Proof.mulL _ _ _ _ _ _ q557 q558 (@Cash.Proof.aj ℝ q11 q156 q559)
   let q561 := Cash.Proof.node q156 q559
   have q562 := Cash.Proof.mulL _ _ _ _ _ _ q556 q560 (@Cash.Proof.aj ℝ q11 q155 q561)
   have q563 := Cash.Proof.mulL _ _ _ _ _ _ q555 q562 (@Cash.Proof.aj ℝ _ _ _)
   have q564 := Cash.Proof.mulL _ _ _ _ _ _ q548 q563 (@Cash.Proof.aj ℝ _ _ _)
   have q565 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q215 q533) q564
   have q566 := @Cash.Proof.left0 ℝ _ q480 q399 q168 Cash.Proof.z q399 q146 (@Cash.Proof.azl ℝ q11 q399)
   let q567 := Cash.Proof.node q399 q537
   have q568 := @Cash.Proof.right0 ℝ _ q168 q537 (Cash.Proof.node q480 q399) q399 q567 q566 (@Cash.Proof.aj ℝ q11 q399 q537)
   have q569 := Cash.Proof.right0 _ _ _ _ _ q568 (@Cash.Proof.aj ℝ q11 q567 q539)
   have q570 := @Cash.Proof.right1 ℝ _ q326 q169 q481 Cash.Proof.z q326 q144 (@Cash.Proof.azr ℝ q11 q326)
   let q571 := Cash.Proof.node q326 q546
   have q572 := @Cash.Proof.right0 ℝ _ q544 q546 q481 q326 q571 q570 (@Cash.Proof.aj ℝ q11 q326 q546)
   have q573 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q567 q539) q571
   let q574 := Cash.Proof.leaf ⟨0, 2, 0⟩ q220
   let q575 := Cash.Proof.node q574 q150
   have q576 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q574 q150) (@Cash.Proof.aj ℝ q11 q575 q390)
   let q577 := Cash.Proof.node q575 q390
   have q578 := Cash.Proof.right0 _ _ _ _ _ q576 (@Cash.Proof.aj ℝ q11 q577 q554)
   have q579 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q577 q554) (Cash.Proof.node q155 q561)
   have q580 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q569 q572 q573) (Cash.Proof.right0 _ _ _ _ _ q578 q579) (@Cash.Proof.aj ℝ _ _ _)
   have q581 := @Cash.Proof.cLeaf ℝ q11 q398 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q582 := @Cash.Proof.left1 ℝ _ q329 q412 q399 Cash.Proof.z q329 q581 (@Cash.Proof.azr ℝ q11 q329)
   let q583 := Cash.Proof.node q411 q329
   have q584 := @Cash.Proof.left1 ℝ _ q411 q424 q399 q329 q583 q582 (@Cash.Proof.aj ℝ q11 q411 q329)
   have q585 := Cash.Proof.right0 _ _ _ _ _ q584 (@Cash.Proof.aj ℝ q11 q583 q537)
   let q586 := Cash.Proof.node q583 q537
   have q587 := Cash.Proof.right0 _ _ _ _ _ q585 (@Cash.Proof.aj ℝ q11 q586 q539)
   have q588 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q586 q539) q571
   have q589 := @Cash.Proof.right0 ℝ _ q156 q559 q123 Cash.Proof.z q559 q154 (@Cash.Proof.azl ℝ q11 q559)
   have q590 := @Cash.Proof.both ℝ _ q125 q123 q155 q561 Cash.Proof.z q559 q559 q153 q589 (@Cash.Proof.azl ℝ q11 q559)
   have q591 := Cash.Proof.both _ _ _ _ _ _ _ q477 q148 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   have q592 := @Cash.Proof.cLeaf ℝ q11 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q593 := @Cash.Proof.both ℝ _ q452 q419 q575 q390 Cash.Proof.z Cash.Proof.z Cash.Proof.z q591 q592 (@Cash.Proof.azl ℝ q11 Cash.Proof.z)
   let q594 := Cash.Proof.node q332 q552
   have q595 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q11 q332 q552) q149 (@Cash.Proof.azr ℝ q11 q594)
   have q596 := Cash.Proof.both _ _ _ _ _ _ _ q593 q595 (@Cash.Proof.azl ℝ q11 q594)
   have q597 := Cash.Proof.both _ _ _ _ _ _ _ q596 q590 (@Cash.Proof.aj ℝ q11 q594 q559)
   have q598 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q587 q588) q597 (@Cash.Proof.aj ℝ _ _ _)
   have q600 := @Cash.Proof.cLeaf ℝ q11 q192 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q601 := @Cash.Proof.right1 ℝ _ q411 q329 q193 Cash.Proof.z q411 q600 (@Cash.Proof.azr ℝ q11 q411)
   have q602 := @Cash.Proof.cLeaf ℝ q11 q189 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q603 := @Cash.Proof.both ℝ _ q193 q190 q583 q537 q411 Cash.Proof.z q411 q601 q602 (@Cash.Proof.azr ℝ q11 q411)
   have q604 := @Cash.Proof.cLeaf ℝ q11 q513 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q605 := @Cash.Proof.both ℝ _ (Cash.Proof.node q193 q190) q514 q586 q539 q411 Cash.Proof.z q411 q603 q604 (@Cash.Proof.azr ℝ q11 q411)
   have q606 := @Cash.Proof.cLeaf ℝ q11 q508 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q607 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
   have q608 := Cash.Proof.left0 _ _ _ _ _ q606 (@Cash.Proof.azl ℝ q11 q607)
   have q609 := Cash.Proof.both _ _ _ _ _ _ _ q446 q608 (@Cash.Proof.azl ℝ q11 q607)
   have q610 := Cash.Proof.both _ _ _ _ _ _ _ q605 q609 (@Cash.Proof.aj ℝ q11 q411 q607)
   have q611 := @Cash.Proof.cLeaf ℝ q11 q501 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q612 := @Cash.Proof.right1 ℝ _ q332 q552 q502 Cash.Proof.z q332 q611 (@Cash.Proof.azr ℝ q11 q332)
   have q613 := @Cash.Proof.cLeaf ℝ q11 q315 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q614 := @Cash.Proof.both ℝ _ q502 q503 q594 q559 q332 Cash.Proof.z q332 q612 q613 (@Cash.Proof.azr ℝ q11 q332)
   have q615 := @Cash.Proof.aj ℝ q11 (Cash.Proof.node q411 q607) q332
   have q618 := fun (q1 : ¬q8 - debited q9 (m i) U ≤ q10 * Batch.e z + guardFee K C D M * dev w z * (amp m i ^ 2 * i)) => have q444 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q443 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q462 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q299 q444 q461 :); have q599 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q462 (Cash.Proof.hadd _ _ _ _ _ q485 q565 q580) q598 :);
     have q616 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q200 q599 (Cash.Proof.both _ _ _ _ _ _ _ q610 q614 q615) :); have q617 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q74 q616
     (@Cash.Proof.both ℝ _ _ _ _ q332 _ _ _ (@Cash.Proof.both ℝ _ q66 q68 q411 q607 _ _ _ q409 (@Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ q72 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q11 Cash.Proof.z)) :); (Cash.Proof.hfalse q617 :)
   exact Classical.byContradiction q618)

lemma span_one (b : ℝ → Band) (m : ℝ → ℕ) {i : ℝ} (hi : i ∈ insert 0 t) :
    south (m i) (b i) ≤ spanU b m t :=
  Finset.single_le_sum (fun _ _ => south_nn ..) hi

lemma tray_price {b : ℝ → Band} {x : ℝ → Batch P K}
    (hc : 0 ≤ C) (g : Gaps 1 t) (stock : Stock M t m)
    (sh : Shapes D t b)
    (item : ∀ i ∈ t, CoarseItem ι C w i (m i) (b i) (x i)) :
    d K * tray (rate K (shifted b) m t) w x t -
        ∑ i ∈ insert 0 t, debited (shifted b i) (m i) (spanU (shifted b) m t) ≤
      d K * (x 0).excess (b 0) (m 0) +
        guardFee K C D M * dev w (x 0) * energyFee t (amp m) := by
  rw [tray, Finset.sum_insert g.no, mul_add, add_sub_add_comm]
  have lo := low_price (x 0) _ _ _ (span_one (shifted b) m (Finset.mem_insert_self 0 t))
  refine (add_le_add_left lo _).trans ?_
  have eq : spanU (shifted b) m t - south (m 0) (shifted b 0) =
      ∑ i ∈ t, south (m i) (shifted b i) := by
    rw [spanU, Finset.sum_insert g.no, add_sub_cancel_left]
  rw [eq, show shifted b 0 = b 0 from shift_zero _, sub_add_eq_add_sub,
      add_sub_assoc, add_le_add_iff_left, sub_le_iff_le_add', energyFee]
  (suffices q0 : ∀ (i : ℝ), (i ∈ t) → @LE.le ℝ instPreorder.toLE (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ instField.toDivisionRing.toAddGroupWithOne.toAddGroup.toSub) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ
     (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (d K) (point (rate K (shifted b) m t) (x i) + rate K (shifted b) m t * paid K w i)) (debited (shifted b i) (m i) (spanU (shifted b) m t))) (@HAdd.hAdd ℝ ℝ ℝ
     (@instHAdd ℝ (@Distrib.toAdd ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring)))
     (south (m i) (shifted b i)) (Batch.e (x 0))) (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ (@Distrib.toMul ℝ (@instDistribOfSemiring ℝ Field.toSemifield.toDivisionSemiring.toSemiring))) (guardFee K C D M * dev w (x 0)) (amp m i ^ 2 * i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      exact @Sums.along _ _ _ _ _ LE.le false (sumLe t) _ _ _ _ (@Sums.sub ℝ _ ℝ _ _ _ _ _ _ (@Sums.mul_left ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) (@Sums.self ℝ _ ℝ _ _ _ True.intro)) (@Sums.add ℝ _ ℝ _ _ _ _ _ _
        (@Sums.mul_right ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro)) (@Sums.mul_left ℝ _ ℝ _ _ _ _ _ (@Sums.self ℝ _ ℝ _ _ _ True.intro))) True.intro q0))
  intro i hi
  have hi' := Finset.mem_insert_of_mem (b := (0:ℝ)) hi
  exact high_price hc (x 0) (g.le hi) (stock.high _ hi).pos (item i hi) (sh.shelf _ hi') _
    (span_one (shifted b) m hi') (sh.span_le g stock)

def payPairs (t : Finset ℝ) (f : ℝ → ℝ) (r : ℝ → ℝ → ℝ) :=
  ∑ p ∈ pairs (insert 0 t), f p.1 * f p.2 * r p.1 p.2

def preScaled (K : Type) [Field K] [NumberField K]
    (b : ℝ → Band) (a : ℝ → ℝ) (i j : ℝ) :=
  exp (i/2) * exp (j/2) *
    pre K (cut j) (a i * a j) (shifted b i) (shifted b j)

variable [IsGalois ℚ K] [Laws P] [Rebates P] [Harvest P] [Spectrum.WAPI]

theorem master (coarse : Coarse P ι) (D M : ℝ) (hd : 10 ≤ D) (hm : 0 ≤ M) :
    ∃ C L : ℝ, 0 ≤ C ∧ 1 ≤ L ∧
    ∀ {t m}, Gaps L t → Stock M t m →
    ∀ᶠ w in atTop,
      ∀ A, Shelf D A →
      ∀ z : Batch P K, z.Cube w → z.Tagged ι A (m 0) →
      ∃ b, b 0 = A ∧ Shapes D t b ∧
      ∀ a, (∀ i ∈ insert 0 t, Hue K (a i)) →
      0 ≤
        d K * z.excess A (m 0) + C * dev w z * energyFee t (amp m) +
        payPairs t (amp m) (preScaled K b a) := by
  obtain ⟨C,T,hc,ht,item⟩ := items coarse
  obtain ⟨R,gear⟩ := gearing K D M hd
  refine ⟨guardFee K C D M,max T R,by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 _ _ _ _ _
                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       have q3 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                       have q4 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q3
                                       have q5 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q5
                                       let q7 := Cash.Proof.pre D 1 Cash.Proof.eps
                                       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                       have q9 := @Cash.Proof.ajs ℝ q2 q8 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q6 q9
                                       have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hd
                                       have q12 := Cash.Proof.right0 _ _ _ _ _ q5 (@Cash.Proof.azl ℝ q2 q8)
                                       have q13 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q4 q11 q12
                                       have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       let q15 := Cash.Proof.pre (d K) 1 Cash.Proof.eps
                                       have q16 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                       have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) q14 q16
                                       have q18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q17 (@d_pos _ _ qi2)
                                       have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                         (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q2 (rdLog K)))
                                       have q20 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre |rdLog K| 1 Cash.Proof.eps)
                                       have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q20) rfl
                                       have q22 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.hmul _ _ _ _ _ q18 q19 q21) (@Cash.Proof.aj ℝ _ _ _)
                                       have q23 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q22 q18 (@Cash.Proof.aj ℝ _ _ _)
                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q7) rfl
                                       have q25 := Cash.Proof.preR (d K) _ _ _ 1 (Cash.Proof.preL D _ _ _ 1 q20)
                                       have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
                                       let q27 := Cash.Proof.pre (d K) 1 (Cash.Proof.pre D 1 (Cash.Proof.pre |rdLog K| 1 Cash.Proof.eps))
                                       have q28 := @Cash.Proof.aj ℝ q2 q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                       have q29 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q7)
                                       have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                                       have q31 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q24 q26 q28) q30 (@Cash.Proof.aj ℝ _ _ _)
                                       have q32 := Cash.Proof.hmul Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q13 q23 q31
                                       have q33 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre M 1 Cash.Proof.eps))
                                       have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 M) q14 q33
                                       have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 hm
                                       have q36 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre M 1 Cash.Proof.eps)
                                       have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q36) rfl
                                       have q38 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q13 q35 q37
                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q15) rfl
                                       have q40 := Cash.Proof.hmul _ _ _ _ _ q18 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q39
                                       have q41 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q15)
                                       have q42 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q40 q41
                                       let q43 := Cash.Proof.pre D 1 (Cash.Proof.pre M 1 Cash.Proof.eps)
                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q43) rfl
                                       have q45 := Cash.Proof.preR (d K) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q43)
                                       have q46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q45 rfl
                                       have q47 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (d K) 1 q43))
                                       have q48 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q38 q42 (Cash.Proof.mulR _ _ _ _ _ _ q44 q46 q47)
                                       have q49 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 Cash.Proof.eps))
                                       have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q14 q49
                                       have q51 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q50 hc
                                       have q52 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre C 1 Cash.Proof.eps)
                                       have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (d K) _ _ _ 1 q52) rfl
                                       have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ q2 (d K))
                                         (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ _ _) q21) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                         (@Cash.Proof.aj ℝ _ _ _))) q31
                                       have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ C _ _ _ (@Cash.Proof.normAtom ℝ q2 (d K)) (@Cash.Proof.normAtom ℝ q2 C) q53) q54 (@Cash.Proof.right1 ℝ _ _ _ _ _ _
                                         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                       have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q15) rfl
                                       have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 2) (@Cash.Proof.normAtom ℝ q2 (d K)) q56
                                       have q58 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q57 q41
                                       have q59 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ D M q8 _ _ (@Cash.Proof.normAtom ℝ q2 D) (@Cash.Proof.normAtom ℝ q2 M) q37) q58 (Cash.Proof.mulR _ _ _ _ _ _ q44 q46 q47)
                                       have q60 := Cash.Proof.normAdd _ _ _ _ _ q55 q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q8 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q8 _))
                                         (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                       have q61 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q62 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q63 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 q43) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q65 := Cash.Proof.both _ _ _ _ _ _ _ q61 q64 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q66 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 (Cash.Proof.pre C 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q67 := @Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q68 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (d K) 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q70 := Cash.Proof.both _ _ _ _ _ _ _ q66 q69 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q71 := Cash.Proof.both _ _ _ _ _ _ _ q65 q70 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                       have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q60 q71) (@Cash.Proof.azl ℝ _ _)
                                       let q75 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
                                       have q76 := Cash.Proof.right1 _ _ _ _ _ q63 (@Cash.Proof.azr ℝ q2 q75)
                                       have q77 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q75
                                       let q78 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (d K) 1 q7)
                                       have q79 := Cash.Proof.right0 _ _ _ _ _ q67 (@Cash.Proof.azl ℝ q2 q78)
                                       have q80 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q75) q78
                                       have q81 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q76 q77) q79 q80
                                       have q84 := fun (q1 : ¬0 ≤ guardFee K C D M) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (Cash.Proof.negLE _ _ _ q1) :); have q74 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _
                                         (Cash.Proof.hmul _ _ _ _ _ q18 q51 q53) q73 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q66 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                         have q82 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q48 q74 q81 :); have q83 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q32 q82
                                         (@Cash.Proof.both ℝ _ _ _ _ q78 _ _ _ (@Cash.Proof.both ℝ _ q8 _ _ q75 _ _ _ q61 q62 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q68 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q83 :)
                                       exact Classical.byContradiction q84), by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                 have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max T R) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max T R)) q3
                                                                                 have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps))
                                                                                 have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                                                                 have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                 have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q8
                                                                                 have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                                                                 have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q9 q10
                                                                                 have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 ht
                                                                                 have q13 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
                                                                                 have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q12 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                                                                                 have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q16
                                                                                 have q18 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                   (Cash.Proof.pre T 1 Cash.Proof.eps))
                                                                                 have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max T R)) q17 q18
                                                                                 have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.left (@Cash.Rules.max_rule ℝ q2 T R))
                                                                                 have q21 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q20 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q16 (@Cash.Proof.azr ℝ _ _))
                                                                                   (@Cash.Proof.aj ℝ _ _ _))
                                                                                 have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                 have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max T R) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                 have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                 have q26 := fun (q1 : ¬1 ≤ max T R) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                   have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q21 q24 :); (Cash.Proof.hfalse q25 :)
                                                                                 exact Classical.byContradiction q26),?_⟩
  intro t m g stock
  have all : ∀ᶠ w in atTop, ∀ i ∈ t, ∃ A, ∃ x : Batch P K, CoarseItem ι C w i (m i) A x :=
    (eventually_all_finset t).mpr fun i hi =>
      item i ((le_max_left ..).trans (g.le hi)) _ (stock.high i hi)
  filter_upwards [all, gear (g.mono (le_max_right ..)) stock] with w all gear A shelf z cube tag
  have sel (i) : ∃ B, ∃ x : Batch P K,
      (i = 0 → B = A ∧ x = z) ∧ (i ∈ t → CoarseItem ι C w i (m i) B x) := by
    by_cases hi : i ∈ t
    · obtain ⟨B,x,h⟩ := all i hi
      exact ⟨B,x,fun e => ((g.pos i hi).ne' e).elim, fun _ => h⟩
    · exact ⟨A,z,fun _ => ⟨rfl,rfl⟩, fun h => (hi h).elim⟩
  choose b x low high using sel
  obtain ⟨rfl,rfl⟩ := low 0 rfl
  have sh : Shapes D t b :=
    ⟨fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ shelf)
      (fun hi => (high i hi).close.shelf (by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q4
                                              have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps))
                                              have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) q5 q6
                                              have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                              have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 2) q9
                                              have q11 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                              have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 T) q10 q11
                                              have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 ht
                                              have q14 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 T) q14
                                              have q16 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
                                              have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (max T R)) q15 q16
                                              have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.left (@Cash.Rules.max_rule ℝ q3 T R))
                                              have q19 := Cash.Proof.hadd _ _ _ _ _ q13 q18 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q14 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                              have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (max T R) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (max T R)) q20
                                              have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre i 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps))
                                              have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 i) q21 q22
                                              have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (Gaps.le g hi)
                                              have q25 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q19 q24 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q20 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                              have q26 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre i 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q27 := Cash.Proof.both _ _ _ _ _ _ _ q9 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                              have q29 := fun (q1 : ¬2 ≤ i) => have q8 := (@Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :);
                                                have q28 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q8 q25 q27 :); (Cash.Proof.hfalse q28 :)
                                              exact Classical.byContradiction q29)) hd),
      fun i hi => (high i hi).close⟩
  have ofr : Offered ι (shifted b) m x cut t (rate K (shifted b) m t) w := by
    refine ⟨g.pos,(gear b sh).1,(gear b sh).2,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa using cube
      exact (high i hi).cube
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [shifted, shift_zero]
      exact (high i hi).tag
  refine ⟨b,rfl,sh,fun a ha => (ofr.profile a ha).trans (add_le_add
    (tray_price hc (g.mono (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max T R) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (max T R)) q3
                                have q5 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps))
                                have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q4 q5
                                have q8 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 2) q8
                                have q10 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps)
                                have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q9 q10
                                have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 ht
                                have q13 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
                                have q15 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q12 (Cash.Proof.right0 _ _ _ _ _ q13 q14)
                                have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre T 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 T) q16
                                have q18 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max T R) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre T 1 Cash.Proof.eps))
                                have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (max T R)) q17 q18
                                have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 (And.left (@Cash.Rules.max_rule ℝ q2 T R))
                                have q21 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q15 q20 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q16 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                have q22 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (max T R) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q26 := fun (q1 : ¬1 ≤ max T R) => have q7 := (@Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q6 (Cash.Proof.negLE _ _ _ q1) :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q21 q24 :);
                                  (Cash.Proof.hfalse q25 :)
                                exact Classical.byContradiction q26))) stock sh high) ?_)⟩
  unfold payPairs
  (suffices q0 : ∀ (i : ℝ × ℝ), @LE.le ℝ instPreorder.toLE (Nat.cast (m i.1) * Nat.cast (m i.2) * pre K (cut i.2) (a i.1 * a i.2) (shifted b i.1) (shifted b i.2)) (amp m i.1 * amp m i.2 * preScaled K b a i.1 i.2) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _ _ _ _ _ _ _
      exact @Sums.pointwise _ _ _ _ _ _ false (sumLe (pairs (insert 0 t))) _ _ _ _ (@Sums.self ℝ _ _ _ _ _ True.intro) (@Sums.self ℝ _ _ _ _ _ True.intro) True.intro q0))
  rintro ⟨i,j⟩
  unfold preScaled amp
  apply le_of_eq
  field_simp

end OAI.NumberTheory.RankCircuits.DES
