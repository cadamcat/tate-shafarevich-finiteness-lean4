-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Analytic.ExpAvg
public import OAI.NumberTheory.RankCircuits.Analytic.Factor
public import OAI.NumberTheory.RankCircuits.Analytic.Marker

/-! Per-band calibration identities in the Gaussian certifier. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.GScan

open Real


/-- Per band per embedding data. -/
structure Scan where
  b : Band
  w : ℝ
  g : ℝ
  hg : 10 ≤ g

namespace Scan

variable (s : Scan)

def u := s.b.a⁻¹
def v := s.b.b⁻¹

lemma hu : 0 < s.u := inv_pos.mpr s.b.pos
lemma hv : 0 < s.v := inv_pos.mpr s.b.pos'
lemma huv : s.v < s.u := sub_pos.mp s.b.mu_pos

/-- Scale down by exp(−r). -/
def r := s.w - log (s.b.mu / s.u) / 2

def theta := s.b.mu / 2 + 3 * s.u * exp (-s.g)

def lhs (x : ℝ) :=
  s.r * x + s.u * gauge (2*s.g) (x/s.u) + x * exp (-s.g)

def rhs (x : ℝ) :=
  -s.r * x - s.u * gauge s.g (x/s.u) + s.u * (2*exp (-s.g))

def fee := s.b.feeG s.w + 100 / s.b.a * exp (-s.g)

open scoped NNReal

private lemma lip (c : ℝ) : LipschitzWith ‖c‖₊ (fun x ↦ c * x) :=
  lipschitzWith_smul (β := ℝ) c

lemma gauge_lhs : Config.Gauge s.lhs := by
  unfold lhs
  simp_rw [div_eq_inv_mul, mul_comm _ (exp _)]
  exact gauge_lipschitzWith (((lip s.r).add ((lip s.u).comp
    ((gauge_lipschitz (show 0 ≤ 2*s.g by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q4 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                          have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q3 10) q4
                                          let q6 := Cash.Proof.pre s.g 1 Cash.Proof.eps
                                          have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.g) q5 q7
                                          have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 (hg s)
                                          have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                          have q11 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl) q10
                                          have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q6) rfl
                                          have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 s.g) q12
                                          have q14 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                          have q15 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 2, 0⟩ q6)
                                          have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q13 q14) q15
                                          have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q6) rfl
                                          have q20 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                          have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                          have q23 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q26 := fun (q1 : ¬0 ≤ 2 * s.g) => have q17 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (Cash.Proof.negLE _ _ _ q1) :); have q19 := (Cash.Proof.hmul _ _ _ _ _ q17 (@Cash.Proof.hpos ℝ q3
                                            (⟨1, 0, 1⟩) rfl) q18 :); have q21 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q11 q19 q20 :); have q25 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q21 q24 :);
                                            (Cash.Proof.hfalse q25 :)
                                          exact Classical.byContradiction q26))).comp (lip s.u⁻¹)))).add
    (lip (exp (-s.g))))

lemma gauge_rhs : Config.Gauge s.rhs := by
  unfold rhs
  simp_rw [div_eq_inv_mul]
  exact gauge_lipschitzWith (((lip (-s.r)).sub ((lip s.u).comp
    ((gauge_lipschitz (show 0 ≤ s.g by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                        have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q3
                                        have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                        have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.g) q4 q5
                                        have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (hg s)
                                        have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                        have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q8
                                        have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s.g) q10
                                        have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps))
                                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q11 q12
                                        have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps))
                                        have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                        have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                        have q20 := fun (q1 : ¬0 ≤ s.g) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); have q16 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 q15 :);
                                          have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :); (Cash.Proof.hfalse q19 :)
                                        exact Classical.byContradiction q20))).comp (lip s.u⁻¹)))).add
    (LipschitzWith.const _))

def rate := s.b.mu * (s.w - 1/2) + s.b.edge

lemma free_eq {x : ℝ} (hx : 0 < x) :
    s.r * (s.u * x - s.v * x) + s.u * (free x - free (s.v*x/s.u)) =
      s.rate * x + s.b.mu/2 * (x * log x) := by
  have hu := s.hu.ne'
  unfold r free
  rw [log_div s.b.mu_pos.ne' hu, log_div (mul_ne_zero s.hv.ne' hx.ne') hu,
    log_mul s.hv.ne' hx.ne']
  field_simp
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Band.mu s.b
   let q4 := (s.w * 2 - (log q3 - log (u s))) * (u s - v s)
   let q5 := log (v s) + log x - log (u s)
   let q6 := v s * (q5 - 1)
   let q7 := q4 + (u s * (log x - 1) - q6)
   let q8 := 2 * rate s + log x * q3
   let q10 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q10 2) q11
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q10 Cash.Proof.eps) rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q10) q12 q13
   have q15 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q10 1 2) q14) q15
   have q17 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s.w) q16 q17
   let q19 := s.b.b⁻¹
   let q20 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q21 := Cash.Proof.preR s.w _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q20)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q21 rfl
   let q23 := s.b.a⁻¹
   let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
   have q25 := Cash.Proof.preR s.w _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q24)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
   let q27 := Cash.Proof.pre s.w 1 q20
   let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q27
   let q29 := Cash.Proof.pre s.w 1 q24
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   have q31 := Cash.Proof.mulL _ _ _ _ _ _ q22 q26 (@Cash.Proof.aj ℝ q10 q28 q30)
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q10 q20) rfl
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q24) rfl
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q32 q33 (@Cash.Proof.aj ℝ _ _ _)
   let q35 := Cash.Proof.leaf ⟨1, 0, 1⟩ q20
   let q36 := Cash.Proof.leaf ⟨0, 1, 1⟩ q24
   let q37 := Cash.Proof.node q28 q30
   have q38 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.node q35 q36) q37
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q18
     (Cash.Proof.mulR _ _ _ _ _ _ q34 q31 q38)
   have q40 := @Cash.Proof.epsL ℝ q10 (Cash.Proof.pre (log q19) 1 Cash.Proof.eps)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q19 _ _ _ 1 q40) rfl
   have q42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q19) (@Cash.Proof.normAtom ℝ q10 (log q19)) q41
   let q43 := Cash.Proof.pre q19 1 (Cash.Proof.pre (log q19) 1 Cash.Proof.eps)
   have q44 := @Cash.Proof.cLeaf ℝ q10 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q45 := log q23
   have q46 := Cash.Proof.preR q45 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q24)
   have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q23) (@Cash.Proof.normAtom ℝ q10 q45) q47
   let q49 := Cash.Proof.pre q45 1 q24
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q52 := Cash.Proof.normSub _ _ _ _ _ q48 (Cash.Proof.normNeg _ _ _ q42 q44) (@Cash.Proof.ajs ℝ q10 q50 q51)
   have q53 := @Cash.Proof.cLeaf ℝ q10 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q19) q53
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
   let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
   have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q23) q54 (@Cash.Proof.ajs ℝ q10 q55 q56)
   let q58 := log (q23 - q19)
   have q59 := Cash.Proof.preR q58 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q20)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q59 (@Eq.refl Bool true)
   have q61 := Cash.Proof.preR q58 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q24)
   have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 (@Eq.refl Bool true)
   let q63 := Cash.Proof.pre q58 1 q20
   let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
   let q65 := Cash.Proof.pre q58 1 q24
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q60 q62 (@Cash.Proof.aj ℝ q10 q64 q66)
   have q68 := Cash.Proof.normMul _ _ _ _ _ q57 (@Cash.Proof.normAtom ℝ q10 q58) q67
   have q69 := @Cash.Proof.cLeaf ℝ q10 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q70 := @Cash.Proof.cLeaf ℝ q10 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
   have q73 := @Cash.Proof.both ℝ _ q64 q66 q71 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q69 q70 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q74 := Cash.Proof.normSub _ _ _ _ _ q52 (Cash.Proof.normNeg (q3 * log q3) _ _ q68 q73) (@Cash.Proof.left1 ℝ _ q51 q50 _ _ _ (@Cash.Proof.ajs ℝ _ q50 _) (@Cash.Proof.aj ℝ _ q51 _))
   have q75 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q10 2) q11
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q43) (@Eq.refl Bool true)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q10 q49) (@Eq.refl Bool true)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q10 q63) (@Eq.refl Bool true)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q10 q65) (@Eq.refl Bool true)
   let q80 := Cash.Proof.leaf ⟨1, 0, 1⟩ q63
   let q81 := Cash.Proof.leaf ⟨0, 1, 1⟩ q65
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ q10 q80 q81)
   let q83 := Cash.Proof.node q80 q81
   let q84 := Cash.Proof.leaf ⟨1, 0, 1⟩ q49
   have q85 := Cash.Proof.mulL _ _ _ _ _ _ q82 q77 (@Cash.Proof.aj ℝ q10 q83 q84)
   let q86 := Cash.Proof.leaf ⟨0, 1, 1⟩ q43
   have q87 := @Cash.Proof.aj ℝ q10 q86 (Cash.Proof.node q83 q84)
   have q88 := Cash.Proof.normMul _ _ _ _ _ q74 q75 (Cash.Proof.mulL _ _ _ _ _ _ q76 q85 q87)
   let q89 := Cash.Proof.node q84 q35
   have q90 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q35 q84) (@Cash.Proof.aj ℝ q10 q89 q36)
   let q91 := Cash.Proof.node q89 q36
   have q92 := Cash.Proof.right1 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q10 q83 q91)
   have q93 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q86 q37) (Cash.Proof.node q83 q91)
   have q94 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q37 q86) q92 q93
   let q95 := q3 * (s.w - 1 / 2)
   have q96 := Cash.Proof.normAdd q95 _ _ _ _ q39 (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q88) q94
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q43) (@Eq.refl Bool true)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q10 q27) (@Eq.refl Bool true)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q29) (@Eq.refl Bool true)
   let q100 := Cash.Proof.leaf ⟨0, 2, 0⟩ q27
   let q101 := Cash.Proof.leaf ⟨2, 0, 0⟩ q29
   have q102 := Cash.Proof.mulR _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj ℝ q10 q100 q101)
   let q103 := Cash.Proof.node q100 q101
   have q104 := Cash.Proof.mulR _ _ _ _ _ _ q97 q102 (@Cash.Proof.aj ℝ q10 q51 q103)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q24) rfl
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q49) (@Eq.refl Bool true)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q20) rfl
   let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
   have q109 := Cash.Proof.mulR _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ q10 q50 q108)
   let q110 := Cash.Proof.node q50 q108
   let q111 := Cash.Proof.leaf ⟨0, 1, 0⟩ q24
   have q112 := Cash.Proof.mulR _ _ _ _ _ _ q109 q105 (@Cash.Proof.aj ℝ q10 q110 q111)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q10 q63) (@Eq.refl Bool true)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q10 q65) (@Eq.refl Bool true)
   let q115 := Cash.Proof.node q71 q72
   have q116 := @Cash.Proof.mulR ℝ _ q80 q81 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q71 q72 q115 q113 q114 (@Cash.Proof.aj ℝ q10 q71 q72)
   let q117 := Cash.Proof.node q110 q111
   have q118 := Cash.Proof.mulR _ _ _ _ _ _ q116 q112 (@Cash.Proof.aj ℝ q10 q115 q117)
   have q119 := Cash.Proof.mulR _ _ _ _ _ _ q104 q118 (@Cash.Proof.aj ℝ _ _ _)
   have q120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q10 2) q96 q119
   let q121 := Cash.Proof.pre (log x) 1 Cash.Proof.eps
   have q122 := Cash.Proof.preR q19 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q121)
   have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 rfl
   have q124 := Cash.Proof.preR q23 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q121)
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
   let q126 := Cash.Proof.pre q19 1 q121
   let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q126
   let q128 := Cash.Proof.pre q23 1 q121
   let q129 := Cash.Proof.leaf ⟨1, 0, 0⟩ q128
   have q130 := Cash.Proof.mulR _ _ _ _ _ _ q123 q125 (@Cash.Proof.aj ℝ q10 q127 q129)
   have q131 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (log x)) q57 q130
   let q132 := Cash.Proof.node q51 q127
   have q133 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q10 q51 q127) (@Cash.Proof.aj ℝ q10 q132 q129)
   let q134 := Cash.Proof.node q132 q129
   have q135 := Cash.Proof.left0 _ _ _ _ _ q133 (@Cash.Proof.aj ℝ q10 q134 q103)
   have q136 := @Cash.Proof.aj ℝ q10 (Cash.Proof.node q134 q103) (Cash.Proof.node q115 q117)
   have q137 := Cash.Proof.normAdd (2 * (q95 + Band.edge s.b)) _ _ _ _ q120 q131 (Cash.Proof.left0 _ _ _ _ _ q135 q136)
   have q138 := @Cash.Proof.epsR ℝ q10 (Cash.Proof.pre s.w 1 Cash.Proof.eps)
   have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q138 rfl
   have q140 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 s.w) (@Cash.Proof.normNat ℝ q10 2) q139
   let q141 := Cash.Proof.pre q45 1 Cash.Proof.eps
   have q142 := @Cash.Proof.cLeaf ℝ q10 q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q143 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q10 q45) q142
   let q144 := Cash.Proof.pre q58 1 Cash.Proof.eps
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q144
   let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q141
   have q147 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q58) q143 (@Cash.Proof.ajs ℝ q10 q145 q146)
   have q148 := @Cash.Proof.cLeaf ℝ q10 q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q149 := @Cash.Proof.cLeaf ℝ q10 q144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q150 := Cash.Proof.leaf ⟨0, 1, 0⟩ q144
   have q151 := @Cash.Proof.both ℝ _ q146 q145 (Cash.Proof.leaf ⟨1, 0, 0⟩ q141) q150 Cash.Proof.z Cash.Proof.z Cash.Proof.z q148 q149 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q152 := Cash.Proof.normNeg (log q3 - log (u s)) _ _ q147 q151
   have q153 := Cash.Proof.normSub _ _ _ _ _ q140 q152 (@Cash.Proof.ajs ℝ _ _ _)
   have q154 := Cash.Proof.preL q58 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q20)
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q154 (@Eq.refl Bool true)
   have q156 := Cash.Proof.preL q58 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q24)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q156 (@Eq.refl Bool true)
   have q158 := @Cash.Proof.mulR ℝ _ q56 q55 q150 q71 q72 q115 q155 q157 (@Cash.Proof.aj ℝ q10 q71 q72)
   have q159 := Cash.Proof.preL q45 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q24)
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q159 rfl
   have q161 := Cash.Proof.preL q45 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q20)
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q161 rfl
   let q163 := Cash.Proof.pre q45 1 q20
   let q164 := Cash.Proof.leaf ⟨0, 1, 0⟩ q163
   have q165 := Cash.Proof.mulR _ _ _ _ _ _ q162 q160 (@Cash.Proof.ajs ℝ q10 q164 q50)
   let q166 := Cash.Proof.node q50 q164
   have q167 := Cash.Proof.mulL _ _ _ _ _ _ q165 q158 (@Cash.Proof.ajs ℝ q10 q166 q115)
   have q168 := Cash.Proof.preL s.w _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q20)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q168 rfl
   have q170 := Cash.Proof.preL s.w _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q24)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q170 rfl
   have q172 := @Cash.Proof.mulR ℝ _ q56 q55 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps)) q100 q101 q103 q169 q171 (@Cash.Proof.aj ℝ q10 q100 q101)
   have q173 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.node q115 q166) q103
   have q174 := Cash.Proof.normMul _ (u s - q19) _ _ _ q153 q57 (Cash.Proof.mulL _ _ _ _ _ _ q167 q172 q173)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q24) rfl
   have q176 := Cash.Proof.preL q23 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q121)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
   have q178 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q121) q55 q111 q129 (Cash.Proof.node q129 q111) q175 q177 (@Cash.Proof.ajs ℝ q10 q111 q129)
   have q179 := @Cash.Proof.cLeaf ℝ q10 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q10) q179
   have q181 := @Cash.Proof.ajs ℝ q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q121) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q182 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (log x)) q180 q181
   have q183 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q23) q182 q178
   have q184 := Cash.Proof.normSub q5 _ _ _ _ (@Cash.Proof.normSub ℝ _ _ q45 _ q146 _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 (log q19)) (@Cash.Proof.normAtom ℝ q10 (log x)) (@Cash.Proof.ajs ℝ _ _ _)) q143
     (@Cash.Proof.ajs ℝ _ _ q146)) q180 (@Cash.Proof.left0 ℝ _ q146 _ _ _ _ (@Cash.Proof.ajs ℝ _ q146 _) (@Cash.Proof.aj ℝ _ _ _))
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q10 q20) rfl
   have q186 := Cash.Proof.preR q45 _ _ _ 1 (@Cash.Proof.epsR ℝ q10 q20)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q186 rfl
   let q188 := Cash.Proof.node q56 q164
   have q189 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q146 q108 q56 q164 q188 q185 q187 (@Cash.Proof.aj ℝ q10 q56 q164)
   have q190 := Cash.Proof.preL q19 _ _ _ 1 (@Cash.Proof.epsL ℝ q10 q121)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q190 rfl
   let q192 := Cash.Proof.leaf ⟨1, 0, 0⟩ q126
   let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   have q194 := Cash.Proof.mulR _ _ _ _ _ _ q191 q41 (@Cash.Proof.ajs ℝ q10 q192 q193)
   let q195 := Cash.Proof.node q193 q192
   have q196 := Cash.Proof.mulR _ _ _ _ _ _ q189 q194 (@Cash.Proof.ajs ℝ q10 q188 q195)
   have q197 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q10 q19) q184 q196
   have q198 := @Cash.Proof.cLeaf ℝ q10 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q199 := @Cash.Proof.both ℝ _ q193 q192 q51 q127 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q198 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q200 := @Cash.Proof.cLeaf ℝ q10 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q201 := @Cash.Proof.cLeaf ℝ q10 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q202 := @Cash.Proof.both ℝ _ q56 q164 q108 (Cash.Proof.leaf ⟨1, 0, 0⟩ q163) Cash.Proof.z Cash.Proof.z Cash.Proof.z q200 q201 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q203 := Cash.Proof.both _ _ _ _ _ _ _ q199 q202 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q204 := Cash.Proof.normSub (u s * (log x - 1)) _ _ _ _ q183 (Cash.Proof.normNeg q6 _ _ q197 q203) (@Cash.Proof.both ℝ _ q129 q111 q132 _ q134 _ _ (@Cash.Proof.ajs ℝ _ q129 q132) (@Cash.Proof.right1 ℝ _ q108 _ q111 _ _
     (@Cash.Proof.aj ℝ _ q111 _) (@Cash.Proof.aj ℝ _ q108 _)) (@Cash.Proof.aj ℝ _ q134 _))
   have q205 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.both ℝ _ q50 q164 q108 _ q110 q111 q117 (@Cash.Proof.aj ℝ q10 q50 q108) (@Cash.Proof.right1 ℝ _ q111 _ q164 _ q111 q201 (@Cash.Proof.azr ℝ _ q111)) (@Cash.Proof.aj ℝ q10 q110 q111))
     (@Cash.Proof.aj ℝ q10 q115 q117)
   have q206 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q10 q103 q134) q205 q136
   have q207 := @Cash.Proof.cLeaf ℝ q10 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q208 := @Cash.Proof.cLeaf ℝ q10 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q209 := @Cash.Proof.both ℝ _ q51 q127 q193 q192 Cash.Proof.z Cash.Proof.z Cash.Proof.z q207 q208 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q210 := @Cash.Proof.cLeaf ℝ q10 q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q211 := @Cash.Proof.both ℝ _ q132 q129 q195 (Cash.Proof.leaf ⟨0, 1, 0⟩ q128) Cash.Proof.z Cash.Proof.z Cash.Proof.z q209 q210 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q212 := @Cash.Proof.cLeaf ℝ q10 q27 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q213 := @Cash.Proof.cLeaf ℝ q10 q29 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q214 := @Cash.Proof.both ℝ _ q100 q101 (Cash.Proof.leaf ⟨2, 0, 0⟩ q27) (Cash.Proof.leaf ⟨0, 2, 0⟩ q29) Cash.Proof.z Cash.Proof.z Cash.Proof.z q212 q213 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q215 := Cash.Proof.both _ _ _ _ _ _ _ q211 q214 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q216 := @Cash.Proof.cLeaf ℝ q10 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := @Cash.Proof.cLeaf ℝ q10 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.both ℝ _ q71 q72 q64 q66 Cash.Proof.z Cash.Proof.z Cash.Proof.z q216 q217 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q219 := @Cash.Proof.cLeaf ℝ q10 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.cLeaf ℝ q10 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q221 := @Cash.Proof.both ℝ _ q50 q108 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q220 q53 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q222 := Cash.Proof.both _ _ _ _ _ _ _ q221 q219 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q218 q222 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q224 := Cash.Proof.both _ _ _ _ _ _ _ q215 q223 (@Cash.Proof.azl ℝ q10 Cash.Proof.z)
   have q225 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd q4 _ _ _ _ q174 q204 q206) q224
   have q227 := fun (q9 : Cash.Proof.cmp Cash.Proof.Kind.gt q7 q8) => Cash.Proof.certify _ _ _ _ (Cash.Proof.normSub q8 _ _ _ _ q137 q225 q224) q9
   have q230 := fun (q228 : Cash.Proof.cmp Cash.Proof.Kind.gt q8 q7) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ q7 q8 _ _ _ (Cash.Proof.normAdd q4 _ _ _ _ q174 q204 q206) (@Cash.Proof.normNeg ℝ _ q8 _ _ q137 q224) q224) q228
   have q232 := @Cash.Proof.mzl ℝ q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q233 := Cash.Proof.heqMul _ _ _ (@Cash.Proof.hz ℝ q10) q232
   have q235 := fun (q231 : Cash.Proof.Holds (K := ℝ) Cash.Proof.Kind.gt Cash.Proof.z) => have q234 := (Cash.Proof.hadd _ _ _ _ _ q231 q233 (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :); (Cash.Proof.hfalse q234 :)
   have q238 := fun (q1 : ¬q7 = q8) => have q236 := (Or.resolve_left (Or.imp q227 q230 (Cash.Proof.neCases _ _ _ q1)) q235 :); have q237 := (Cash.Proof.hadd _ _ _ _ _ q236 (@Cash.Proof.hz ℝ q10) (@Cash.Proof.azl ℝ q10 Cash.Proof.z) :);
     (Cash.Proof.hfalse q237 :)
   exact Classical.byContradiction q238)

set_option maxHeartbeats 4000000 in
lemma point_bound {x : ℝ} (hx : 0 < x) :
    s.lhs (s.u*x) + s.rhs (s.v*x) ≤
      3*s.u*exp (-s.g) + (s.rate + s.u*exp (-s.g))*x +
        s.u*exp (-s.g)*x^2 + s.b.mu/2*(x*log x) := by
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := @EuclideanDomain.toMulDivCancelClass ℝ Field.toEuclideanDomain
   have q2 := @mul_div_cancel_left₀ _ _ _ q1 x _ (LT.lt.ne' (hu s))
   let q3 := u s * x
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := 2 * s.g
   let q6 := rexp (-s.g)
   let q7 := v s * x
   let q8 := q7 / u s
   let q9 := gauge s.g q8
   let q10 := u s * q9
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q12 := Band.mu s.b
   let q13 := 3 * u s * q6 + (rate s + u s * q6) * x + u s * q6 * x ^ 2 + q12 / 2 * (x * log x)
   have q14 := @congrArg _ Prop _ _ (fun _a => r s * q3 + u s * gauge q5 _a + q3 * q6 + (-r s * q7 - q10 + u s * (2 * q6)) ≤ q13) q2
   let q16 := gauge q5 x
   let q17 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q17) (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   let q19 := Cash.Proof.pre (u s) 1 Cash.Proof.eps
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) q18 (@Cash.Proof.azr ℝ q17 q20)
   have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (hu s)
   have q24 := @Cash.Proof.cLeaf ℝ q17 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q17 10) q24
   let q26 := Cash.Proof.pre s.g 1 Cash.Proof.eps
   have q27 := @Cash.Proof.ajs ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q28 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 s.g) q25 q27
   have q29 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q28 (hg s)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 Cash.Proof.eps) rfl
   have q31 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q17 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q17 (⟨10, 0, 0⟩) rfl) q30
   have q32 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 q26) rfl
   have q33 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q17 2) (@Cash.Proof.normAtom ℝ q17 s.g) q32
   have q34 := @Cash.Proof.cLeaf ℝ q17 q26 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q35 := @Cash.Proof.azl ℝ q17 (Cash.Proof.leaf ⟨0, 2, 0⟩ q26)
   have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q17) (Cash.Proof.normNeg _ _ _ q33 q34) q35
   have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q17 q26) rfl
   have q40 := @Cash.Proof.aj ℝ q17 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q42 := @Cash.Proof.cLeaf ℝ q17 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf ℝ q17 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q46 := fun (q23 : ¬0 ≤ q5) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q23) :); have q39 := (Cash.Proof.hmul _ _ _ _ _ q37 (@Cash.Proof.hpos ℝ q17 (⟨1, 0, 1⟩) rfl) q38 :);
     have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q31 q39 q40 :); have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q41 q44 :); (Cash.Proof.hfalse q45 :)
   let q47 := Cash.Proof.pre q16 1 Cash.Proof.eps
   have q48 := @Cash.Proof.cLeaf ℝ q17 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 q16) q48
   let q50 := Cash.Proof.pre (free x) 1 Cash.Proof.eps
   have q51 := @Cash.Proof.aj ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (free x)) q49 q51
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 (gauge_le_free (Classical.byContradiction q46) hx)
   have q54 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q50)
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
   have q56 := @Cash.Proof.preL ℝ _ (u s) Cash.Proof.eps q47 q47 1 (@Cash.Proof.epsL ℝ q17 q47)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q56 (@Eq.refl Bool true)
   let q58 := Cash.Proof.pre (u s) 1 q50
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
   let q60 := Cash.Proof.pre (u s) 1 q47
   have q61 := @Cash.Proof.aj ℝ q17 q59 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
   have q62 := Cash.Proof.hmul _ _ _ _ _ q22 q53 (Cash.Proof.mulR _ _ _ _ _ _ q55 q57 q61)
   let q63 := Cash.Proof.pre x 1 Cash.Proof.eps
   have q64 := Cash.Proof.preL (rate s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q63)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (rate s)) (@Cash.Proof.normAtom ℝ q17 x) q65
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 Cash.Proof.eps) rfl
   have q68 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q17 2) q67
   have q69 := @Cash.Proof.epsR ℝ q17 (Cash.Proof.pre q12 1 Cash.Proof.eps)
   have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q69 rfl
   have q71 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 q12) q68 q70
   have q72 := @Cash.Proof.epsL ℝ q17 (Cash.Proof.pre (log x) 1 Cash.Proof.eps)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL x _ _ _ 1 q72) rfl
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 x) (@Cash.Proof.normAtom ℝ q17 (log x)) q73
   have q75 := Cash.Proof.preR x _ _ _ 1 (Cash.Proof.preL q12 _ _ _ 1 q72)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q75 (@Eq.refl Bool true)
   have q77 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q17 q12 2) q71) q74 q76
   have q78 := Cash.Proof.normAdd _ _ _ _ _ q66 q77 (@Cash.Proof.ajs ℝ _ _ _)
   let q79 := Cash.Proof.pre (v s) 1 Cash.Proof.eps
   have q80 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q17 q79)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 rfl
   have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (v s)) (@Cash.Proof.normAtom ℝ q17 x) q81
   let q83 := Cash.Proof.pre x 1 q79
   have q84 := @Cash.Proof.cLeaf ℝ q17 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q63)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
   have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 x) q86
   have q88 := @Cash.Proof.ajs ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u s) 1 q63)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q83)
   have q89 := Cash.Proof.normSub _ _ _ _ _ q87 (Cash.Proof.normNeg _ _ _ q82 q84) q88
   have q90 := Cash.Proof.preL (r s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q79)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR x _ _ _ 1 q90) rfl
   let q92 := Cash.Proof.pre (r s) 1 Cash.Proof.eps
   have q93 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q17 q92)
   have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (u s) _ _ _ 1 q93) rfl
   have q95 := Cash.Proof.mulR _ _ _ _ _ _ q91 q94 (@Cash.Proof.ajs ℝ _ _ _)
   have q96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (r s)) q89 q95
   let q97 := free q8
   let q98 := Cash.Proof.pre q97 1 Cash.Proof.eps
   have q99 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q98)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q99 (@Eq.refl Bool true)
   let q101 := Cash.Proof.pre (u s) 1 q98
   let q102 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
   have q103 := Cash.Proof.mulR _ _ _ _ _ _ q100 q55 (@Cash.Proof.ajs ℝ q17 q102 q59)
   have q104 := @Cash.Proof.cLeaf ℝ q17 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q105 := Cash.Proof.leaf ⟨0, 1, 0⟩ q98
   have q106 := @Cash.Proof.normNeg ℝ _ q97 (Cash.Proof.leaf ⟨1, 0, 0⟩ q98) q105 (@Cash.Proof.normAtom ℝ q17 q97) q104
   have q107 := @Cash.Proof.ajs ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q105
   have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (free x)) q106 q107
   have q109 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) q108 q103
   have q110 := Cash.Proof.normAdd _ _ _ _ _ q96 q109 (@Cash.Proof.right1 ℝ _ q59 q102 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q102 _ _ (@Cash.Proof.aj ℝ _ _ q102) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q59 _))
   have q111 := @Cash.Proof.cLeaf ℝ q17 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q17 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q113 := Cash.Proof.pre (u s) 1 (Cash.Proof.pre x 1 q92)
   have q114 := @Cash.Proof.cLeaf ℝ q17 q113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q112 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   let q116 := Cash.Proof.pre x 1 (Cash.Proof.pre (r s) 1 q79)
   have q117 := @Cash.Proof.cLeaf ℝ q17 q116 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := Cash.Proof.both _ _ _ _ _ _ _ q115 q117 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q119 := Cash.Proof.both _ _ _ _ _ _ _ q111 q118 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q120 := Cash.Proof.normSub _ _ _ _ _ q78 (Cash.Proof.normNeg _ _ _ q110 q119) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q121 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q120 (free_eq s hx)
   have q122 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q17 x)
   have q123 := Cash.Proof.preB x _ _ _ 1 1 (@Cash.Proof.epsL ℝ q17 Cash.Proof.eps)
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q123 rfl
   have q125 := @Cash.Proof.aj ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps))
   have q126 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q17) (Cash.Proof.powDouble _ _ _ _ q122 q124) q125
   let q127 := Cash.Proof.pre q6 1 Cash.Proof.eps
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q17 q127) rfl
   have q129 := @Cash.Proof.epsL ℝ q17 (Cash.Proof.pre x 2 Cash.Proof.eps)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q6 _ _ _ 1 q129) rfl
   let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ q127
   let q132 := Cash.Proof.pre q6 1 (Cash.Proof.pre x 2 Cash.Proof.eps)
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q132
   have q134 := Cash.Proof.mulR _ _ _ _ _ _ q128 q130 (@Cash.Proof.ajs ℝ q17 q131 q133)
   have q135 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 q6) q126 q134
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q17 q132) (@Eq.refl Bool true)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q17 q127) rfl
   let q138 := Cash.Proof.leaf ⟨1, 0, 1⟩ q132
   let q139 := Cash.Proof.leaf ⟨1, 0, 1⟩ q127
   have q140 := Cash.Proof.mulL _ _ _ _ _ _ q136 q137 (@Cash.Proof.aj ℝ q17 q138 q139)
   have q141 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q135 q68 q140)
   let q142 := Cash.Proof.pre q9 1 Cash.Proof.eps
   let q143 := Cash.Proof.leaf ⟨1, 0, 0⟩ q142
   have q144 := @Cash.Proof.aj ℝ q17 q138 (Cash.Proof.node q143 q139)
   have q145 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q143 q139) q144
   have q146 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 q9) q141 q145
   have q147 := Cash.Proof.normSub _ _ _ _ _ q146 q106 (@Cash.Proof.left1 ℝ _ q138 _ q105 _ _ (@Cash.Proof.left1 ℝ _ q143 q139 q105 _ _ (@Cash.Proof.aj ℝ _ q139 q105) (@Cash.Proof.aj ℝ _ q143 _)) (@Cash.Proof.aj ℝ _ q138 _))
   have q149 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 s.g) q43
   have q150 := @Cash.Proof.azl ℝ q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q151 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q17) q149 q150
   have q155 := fun (q148 : ¬0 ≤ s.g) => have q152 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q151 (Cash.Proof.negLE _ _ _ q148) :); have q153 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q31 q152 q40 :);
     have q154 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q29 q153 q44 :); (Cash.Proof.hfalse q154 :)
   let q157 := Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps
   have q158 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q157)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (v s) _ _ _ 1 q158) rfl
   have q160 := Cash.Proof.preL (v s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q63)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   have q162 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (v s)) (@Cash.Proof.normAtom ℝ q17 x) q161
   have q163 := Cash.Proof.normMul _ _ _ _ _ q162 (@Cash.Proof.normAtom ℝ q17 ((u s)⁻¹)) q159
   have q164 := Eq.trans (@Cash.Rules.div_rule ℝ q17 q7 (u s)) q163
   have q165 := @Cash.Proof.cLeaf ℝ q17 (Cash.Proof.pre (v s) 1 (Cash.Proof.pre x 1 q157)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q17) (Cash.Proof.normNeg _ _ _ q164 q165) (@Cash.Proof.azl ℝ _ _)
   have q168 := @Cash.Proof.azr ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)
   have q169 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (v s)) q18 q168
   have q170 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q169 (hv s)
   have q171 := @Cash.Proof.azr ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63)
   have q172 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 x) q18 q171
   have q173 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q172 hx
   have q176 := fun (q174 : 0 < (u s)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 ((u s)⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q17)
     (@Cash.Proof.azl ℝ q17 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q174
   have q178 := @Cash.Proof.cLeaf ℝ q17 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q179 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) q178
   let q180 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q181 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q17) q179 (@Cash.Proof.azl ℝ q17 q180)
   have q183 := fun (q177 : u s ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q181 q177
   have q184 := And.right (And.right (@Cash.Rules.inv_rule ℝ q17 (u s)))
   have q186 := @Cash.Proof.cLeaf ℝ q17 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q188 := fun (q185 : Cash.Proof.Holds Cash.Proof.Kind.ge q180) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q185 q22 q186)
   have q189 := Or.resolve_right (Or.imp q176 q183 (And.left q184)) q188
   have q190 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q170 q173 q161) q189 q159
   have q192 := fun (q156 : ¬0 < q8) => have q167 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q166 (Cash.Proof.negLT _ _ _ q156) :); have q191 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q167 q190 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q191 :)
   have q193 := free_le_gauge (Classical.byContradiction q155) (Classical.byContradiction q192)
   have q194 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q195 := @IsStrictOrderedRing.toMulPosStrictMono _ _ _ instIsStrictOrderedRing
   have q196 := @MulPosReflectLE.toMulPosReflectLT _ _ _ (@MulPosStrictMono.toMulPosReflectLE _ _ _ _ q195)
   have q197 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q198 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
   have q202 := fun (q200 : u s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q181 q200
   have q204 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q157)
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 rfl
   have q206 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 ((u s)⁻¹)) q205
   let q207 := Cash.Proof.pre (u s) 1 q157
   have q208 := @Cash.Proof.cLeaf ℝ q17 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q17) (Cash.Proof.normNeg _ _ _ q206 q208) (@Cash.Proof.aj ℝ _ _ _)
   have q211 := fun (q203 : u s * (u s)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q209 q203
   have q214 := fun (q212 : Cash.Proof.Holds Cash.Proof.Kind.eq q180) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q212 q22 q186)
   have q215 := Or.resolve_left (Or.imp q202 q211 (And.right (And.right q184))) q214
   have q216 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 q83) rfl
   have q217 := @Cash.Proof.preR ℝ _ (v s) q207 Cash.Proof.eps q207 1 (@Cash.Proof.epsR ℝ q17 q207)
   let q218 := Cash.Proof.pre (v s) 1 q207
   have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.preR ℝ _ x q207 q79 q218 1 q217) (@Eq.refl Bool true)
   have q220 := Cash.Proof.mulL _ _ _ _ _ _ q216 q219 (@Cash.Proof.ajs ℝ _ _ _)
   have q221 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ x q79 q157 _ 1 (@Cash.Proof.preL ℝ _ _ _ q157 q157 1 (@Cash.Proof.epsL ℝ q17 q157))) rfl
   have q222 := Cash.Proof.normMul _ _ _ _ _ q82 (@Cash.Proof.normAtom ℝ q17 ((u s)⁻¹)) q221
   have q223 := Eq.trans (@Cash.Rules.div_rule ℝ q17 q7 (u s)) q222
   have q224 := @Cash.Proof.cLeaf ℝ q17 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q225 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 x) q224
   have q226 := Cash.Proof.normSub _ _ _ _ _ q223 q225 (@Cash.Proof.aj ℝ _ _ _)
   have q228 := Cash.Proof.preR x _ _ _ 1 (@Cash.Proof.epsR ℝ q17 q19)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q228 rfl
   have q230 := @Cash.Proof.preR ℝ _ x q19 (Cash.Proof.pre (v s) 1 q157) q218 1 (Cash.Proof.preR (v s) _ _ _ 1 q204)
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q230 (@Eq.refl Bool true)
   have q232 := @Cash.Proof.aj ℝ q17 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 1 q218)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre x 1 q19))
   have q234 := @Cash.Proof.cLeaf ℝ q17 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 (v s)) q234
   have q236 := @Cash.Proof.aj ℝ q17 q20 (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
   have q237 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) q235 q236
   have q238 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q237 (huv s)
   have q239 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q19)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 rfl
   have q241 := Cash.Proof.preL x _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q79)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q241 rfl
   have q243 := Cash.Proof.mulR _ _ _ _ _ _ q240 q242 (@Cash.Proof.ajs ℝ _ _ _)
   have q246 := fun (q199 : ¬q8 ≤ x) => have q227 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q226 (Cash.Proof.negLE _ _ _ q199) :); have q233 := (Cash.Proof.hmul _ _ _ _ _ q22 q227 (Cash.Proof.mulR _ _ _ _ _ _ q231 q229 q232) :);
     have q244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q233 (Cash.Proof.hmul _ _ _ _ _ q173 q238 q243) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q245 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q215 q220) q244 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q84 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)) :); (Cash.Proof.hfalse q245 :)
   have q247 := @pow_le_pow_left₀ _ _ _ _ _ q197 q198 (le_of_lt (Classical.byContradiction q192)) (Classical.byContradiction q246) 2
   have q248 := @add_le_add _ _ _ q194 (@covariant_swap_add_of_covariant_add _ _ _ q194) _ _ _ _ (@le_refl ℝ instPreorder 1) q247
   have q249 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q197 q248 (le_of_lt (exp_pos (-s.g)))
   have q250 := @div_le_div_of_nonneg_right _ _ _ q196 _ _ _ q249 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
   have q251 := @add_le_add ℝ _ _ q194 (@covariant_swap_add_of_covariant_add _ _ _ q194) q9 q9 (q6 * (1 + q8 ^ 2) / 2) (q6 * (1 + x ^ 2) / 2) (@le_refl ℝ instPreorder q9) q250
   have q252 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q147 (LE.le.trans q193 q251)
   have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q17 q132) rfl
   have q254 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q17 q142) (@Eq.refl Bool true)
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q17 q127) rfl
   have q256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q17 q98) (@Eq.refl Bool true)
   let q257 := Cash.Proof.leaf ⟨0, 2, 0⟩ q98
   have q258 := Cash.Proof.mulL _ _ _ _ _ _ q255 q256 (@Cash.Proof.aj ℝ q17 q131 q257)
   let q259 := Cash.Proof.leaf ⟨2, 0, 0⟩ q142
   let q260 := Cash.Proof.node q131 q257
   have q261 := Cash.Proof.mulL _ _ _ _ _ _ q254 q258 (@Cash.Proof.aj ℝ q17 q259 q260)
   have q262 := @Cash.Proof.aj ℝ q17 q133 (Cash.Proof.node q259 q260)
   have q263 := Cash.Proof.hmul _ _ _ _ _ q252 (@Cash.Proof.hpos ℝ q17 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q253 q261 q262)
   have q264 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q99 rfl
   have q265 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q127)
   have q266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q265 rfl
   let q267 := Cash.Proof.pre (u s) 1 q127
   let q268 := Cash.Proof.leaf ⟨1, 0, 0⟩ q267
   let q269 := Cash.Proof.leaf ⟨0, 2, 0⟩ q101
   have q270 := Cash.Proof.mulR _ _ _ _ _ _ q266 q264 (@Cash.Proof.ajs ℝ q17 q268 q269)
   have q271 := @Cash.Proof.preL ℝ _ (u s) Cash.Proof.eps q142 q142 1 (@Cash.Proof.epsL ℝ q17 q142)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q271 (@Eq.refl Bool true)
   let q273 := Cash.Proof.pre (u s) 1 q142
   let q274 := Cash.Proof.leaf ⟨2, 0, 0⟩ q273
   let q275 := Cash.Proof.node q269 q268
   have q276 := Cash.Proof.mulR _ _ _ _ _ _ q272 q270 (@Cash.Proof.aj ℝ q17 q274 q275)
   have q277 := @Cash.Proof.preL ℝ _ (u s) Cash.Proof.eps q132 q132 1 (@Cash.Proof.epsL ℝ q17 q132)
   have q278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q277 (@Eq.refl Bool true)
   let q279 := Cash.Proof.pre (u s) 1 q132
   let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ q279
   have q281 := @Cash.Proof.ajs ℝ q17 q280 (Cash.Proof.node q274 q275)
   have q282 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q22 q263 (Cash.Proof.mulR _ _ _ _ _ _ q278 q276 q281)
   have q283 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q17 q273) (@Eq.refl Bool true)
   have q284 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q17 q101) (@Eq.refl Bool true)
   have q285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q17 q267) (@Eq.refl Bool true)
   let q286 := Cash.Proof.leaf ⟨1, 0, 1⟩ q267
   have q287 := Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@Cash.Proof.aj ℝ q17 q102 q286)
   let q288 := Cash.Proof.leaf ⟨1, 0, 0⟩ q273
   let q289 := Cash.Proof.node q102 q286
   have q290 := Cash.Proof.mulL _ _ _ _ _ _ q283 q287 (@Cash.Proof.aj ℝ q17 q288 q289)
   have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q17 q279) (@Eq.refl Bool true)
   let q292 := Cash.Proof.leaf ⟨1, 0, 1⟩ q279
   have q293 := @Cash.Proof.aj ℝ q17 (Cash.Proof.node q288 q289) q292
   have q294 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q282 (@Cash.Proof.hpos ℝ q17 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q290 q291 q293)
   let q295 := Cash.Proof.leaf ⟨0, 1, 0⟩ q113
   have q296 := @Cash.Proof.cLeaf ℝ q17 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.right0 ℝ _ q102 q286 (Cash.Proof.leaf ⟨1, 0, 0⟩ q101) Cash.Proof.z q286 q296 (@Cash.Proof.azl ℝ q17 q286)
   let q298 := Cash.Proof.node q295 q288
   have q299 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q295 q288) q297 (@Cash.Proof.aj ℝ q17 q298 q286)
   let q300 := Cash.Proof.pre (rate s) 1 q63
   let q301 := Cash.Proof.leaf ⟨1, 0, 0⟩ q300
   let q302 := Cash.Proof.node q301 q292
   let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ q116
   have q304 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q301 q292) (@Cash.Proof.aj ℝ q17 q302 q303)
   let q305 := Cash.Proof.node q298 q286
   let q306 := Cash.Proof.node q302 q303
   have q307 := Cash.Proof.both _ _ _ _ _ _ _ q299 q304 (@Cash.Proof.aj ℝ q17 q305 q306)
   let q308 := Cash.Proof.pre x 1 (Cash.Proof.pre q12 1 (Cash.Proof.pre (log x) 1 Cash.Proof.eps))
   let q309 := Cash.Proof.leaf ⟨1, 0, 1⟩ q308
   let q310 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
   have q311 := @Cash.Proof.aj ℝ q17 (Cash.Proof.node q309 q310) (Cash.Proof.node q305 q306)
   have q312 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q121 q294 (Cash.Proof.left1 _ _ _ _ _ q307 q311)
   have q313 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 q6) q18 (@Cash.Proof.azr ℝ q17 q131)
   have q314 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q313 (exp_pos (-s.g))
   have q315 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q20 q131 q268 q22 q314 q266
   have q316 := Cash.Proof.preL (u s) _ _ _ 1 (Cash.Proof.preL q6 _ _ _ 1 q129)
   have q317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q316 (@Eq.refl Bool true)
   have q318 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.ge q268 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre x 2 Cash.Proof.eps)) q280 q315 (Cash.Proof.hsq _ _ q124) q317
   have q319 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q318 (@Cash.Proof.hpos ℝ q17 (⟨1, 0, 1⟩) rfl) q291
   have q320 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q315 (@Cash.Proof.hpos ℝ q17 (⟨1, 0, 1⟩) rfl) q285
   have q321 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q319 q320 (@Cash.Proof.ajs ℝ q17 q292 q286)
   have q322 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q17 q63)
   have q323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (u s) _ _ _ 1 q322) (@Eq.refl Bool true)
   have q324 := Cash.Proof.normMul _ _ _ _ _ q87 (@Cash.Proof.normAtom ℝ q17 q6) q323
   have q325 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (r s)) q87 q94
   have q326 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
   let q327 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q328 := @Cash.Proof.normMul ℝ _ (u s) q16 q20 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q327 (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 q16) q326
   let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ q113
   have q330 := Cash.Proof.normAdd _ _ _ _ _ q325 q328 (@Cash.Proof.ajs ℝ q17 q329 q327)
   let q331 := Cash.Proof.pre (u s) 1 (Cash.Proof.pre q6 1 q63)
   let q332 := Cash.Proof.leaf ⟨1, 0, 0⟩ q331
   let q333 := Cash.Proof.node q332 q327
   have q334 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q17 q327 q332) (@Cash.Proof.aj ℝ q17 q333 q329)
   have q335 := @Cash.Proof.cLeaf ℝ q17 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q336 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q17 (r s)) q335
   have q337 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR x _ _ _ 1 q90) rfl
   let q338 := Cash.Proof.leaf ⟨0, 1, 0⟩ q116
   have q339 := @Cash.Proof.normMul ℝ _ (-r s) q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92) (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q338 q336 q82 q337
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q271 rfl
   have q341 := @Cash.Proof.normMul ℝ _ (u s) q9 q20 q143 q288 (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 q9) q340
   have q342 := @Cash.Proof.cLeaf ℝ q17 q273 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q343 := Cash.Proof.leaf ⟨0, 1, 0⟩ q273
   have q344 := Cash.Proof.normSub _ _ _ _ _ q339 (@Cash.Proof.normNeg ℝ _ q10 q288 q343 q341 q342) (@Cash.Proof.ajs ℝ q17 q338 q343)
   have q345 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q265 rfl
   have q346 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 q127) rfl
   have q347 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q17 2) (@Cash.Proof.normAtom ℝ q17 q6) q346
   have q348 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) q347 q345
   let q349 := Cash.Proof.leaf ⟨2, 0, 0⟩ q267
   have q350 := @Cash.Proof.aj ℝ q17 (Cash.Proof.node q343 q349) q338
   have q351 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q343 q349) q350
   let q352 := Cash.Proof.node q329 q343
   have q353 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q329 q343) (@Cash.Proof.aj ℝ q17 q352 q349)
   let q354 := Cash.Proof.node q352 q349
   have q355 := Cash.Proof.right0 _ _ _ _ _ q353 (@Cash.Proof.aj ℝ q17 q354 q338)
   have q356 := @Cash.Proof.aj ℝ q17 q333 (Cash.Proof.node q354 q338)
   have q357 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q330 q324 q334) (Cash.Proof.normAdd _ _ _ _ _ q344 q348 q351) (Cash.Proof.left1 _ _ _ _ _ q355 q356)
   have q358 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q17 q63)
   have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (u s) _ _ _ 1 q358) (@Eq.refl Bool true)
   have q360 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rate s) 1 Cash.Proof.eps)) q268 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) q301 q332 (Cash.Proof.node q332 q301) q65 q359 (@Cash.Proof.ajs ℝ q17 q301 q332)
   have q361 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ q268 _ (@Cash.Proof.normAtom ℝ q17 (rate s)) (@Cash.Proof.normMul ℝ _ _ q6 q20 q131 q268 (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 q6) q266)
     (@Cash.Proof.aj ℝ _ _ q268)) (@Cash.Proof.normAtom ℝ q17 x) q360
   have q362 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q17 q19) rfl
   have q363 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q17 3) (@Cash.Proof.normAtom ℝ q17 (u s)) q362
   have q364 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q265 rfl
   let q365 := Cash.Proof.leaf ⟨3, 0, 0⟩ q267
   have q366 := @Cash.Proof.normMul ℝ _ (3 * u s) q6 (Cash.Proof.leaf ⟨3, 0, 0⟩ q19) q131 q365 q363 (@Cash.Proof.normAtom ℝ q17 q6) q364
   have q367 := @Cash.Proof.aj ℝ q17 q332 (Cash.Proof.node q365 q301)
   have q368 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q17 q365 q301) q367
   have q369 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q17 (u s)) (@Cash.Proof.normAtom ℝ q17 q6) q266
   have q370 := Cash.Proof.normMul _ _ _ _ _ q369 (Cash.Proof.powDouble _ _ _ _ q122 q124) q317
   have q371 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q366 q361 q368) q370 (@Cash.Proof.left1 ℝ _ q332 _ q280 _ _ (@Cash.Proof.left1 ℝ _ q365 q301 q280 _ _ (@Cash.Proof.aj ℝ _ q301 q280) (@Cash.Proof.aj ℝ _ q365 _))
     (@Cash.Proof.aj ℝ _ q332 _))
   have q372 := Cash.Proof.normAdd _ _ _ _ _ q371 q77 (@Cash.Proof.left0 ℝ _ q332 _ q309 _ _ (@Cash.Proof.ajs ℝ _ q332 q309) (@Cash.Proof.aj ℝ _ _ _))
   have q373 := @Cash.Proof.cLeaf ℝ q17 q308 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q374 := @Cash.Proof.cLeaf ℝ q17 q331 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q375 := Cash.Proof.leaf ⟨0, 1, 1⟩ q308
   let q376 := Cash.Proof.leaf ⟨0, 1, 0⟩ q331
   have q377 := @Cash.Proof.both ℝ _ q309 q332 q375 q376 Cash.Proof.z Cash.Proof.z Cash.Proof.z q373 q374 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q378 := @Cash.Proof.cLeaf ℝ q17 q267 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q379 := @Cash.Proof.cLeaf ℝ q17 q300 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q380 := @Cash.Proof.cLeaf ℝ q17 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q381 := Cash.Proof.leaf ⟨0, 1, 0⟩ q300
   let q382 := Cash.Proof.leaf ⟨0, 1, 0⟩ q279
   have q383 := @Cash.Proof.both ℝ _ q301 q280 q381 q382 Cash.Proof.z Cash.Proof.z Cash.Proof.z q379 q380 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q384 := Cash.Proof.both _ _ _ _ _ _ _ q378 q383 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q385 := Cash.Proof.both _ _ _ _ _ _ _ q377 q384 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q386 := @Cash.Proof.left0 ℝ _ q332 q327 q376 Cash.Proof.z q327 q374 (@Cash.Proof.azl ℝ q17 q327)
   let q387 := Cash.Proof.node q375 q327
   have q388 := @Cash.Proof.right1 ℝ _ q375 q376 q333 q327 q387 q386 (@Cash.Proof.aj ℝ q17 q375 q327)
   have q389 := @Cash.Proof.aLeaf ℝ q17 q267 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   let q390 := Cash.Proof.leaf ⟨0, 1, 0⟩ q267
   have q391 := Cash.Proof.left1 _ _ _ _ _ q389 (@Cash.Proof.aj ℝ q17 q352 q390)
   let q392 := Cash.Proof.node q381 q382
   let q393 := Cash.Proof.node q352 q390
   let q394 := Cash.Proof.node q392 q338
   have q395 := Cash.Proof.both _ _ _ _ _ _ _ q391 (@Cash.Proof.ajs ℝ q17 q338 q392) (@Cash.Proof.aj ℝ q17 q393 q394)
   have q396 := @Cash.Proof.aj ℝ q17 q387 (Cash.Proof.node q393 q394)
   have q397 := Cash.Proof.normSub _ _ _ _ _ q357 (Cash.Proof.normNeg _ _ _ q372 q385) (Cash.Proof.both _ _ _ _ _ _ _ q388 q395 q396)
   have q399 := @Cash.Proof.aLeaf ℝ q17 q267 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q400 := Cash.Proof.leaf ⟨0, 1, 1⟩ q267
   have q401 := Cash.Proof.right1 _ _ _ _ _ q399 (@Cash.Proof.aj ℝ q17 q352 q400)
   have q402 := @Cash.Proof.aLeaf ℝ q17 q279 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q403 := Cash.Proof.leaf ⟨0, 1, 1⟩ q279
   have q404 := Cash.Proof.right1 _ _ _ _ _ q402 (@Cash.Proof.aj ℝ q17 q381 q403)
   let q405 := Cash.Proof.node q381 q403
   have q406 := Cash.Proof.right0 _ _ _ _ _ q404 (@Cash.Proof.aj ℝ q17 q405 q338)
   let q407 := Cash.Proof.node q352 q400
   let q408 := Cash.Proof.node q405 q338
   have q409 := Cash.Proof.both _ _ _ _ _ _ _ q401 q406 (@Cash.Proof.aj ℝ q17 q407 q408)
   have q410 := @Cash.Proof.aj ℝ q17 q387 (Cash.Proof.node q407 q408)
   have q412 := @Cash.Proof.cLeaf ℝ q17 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q413 := @Cash.Proof.both ℝ _ q295 q288 q329 q343 Cash.Proof.z Cash.Proof.z Cash.Proof.z q412 q342 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q414 := @Cash.Proof.cLeaf ℝ q17 q267 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q415 := @Cash.Proof.both ℝ _ q298 q286 q352 q400 Cash.Proof.z Cash.Proof.z Cash.Proof.z q413 q414 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q416 := @Cash.Proof.cLeaf ℝ q17 q279 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q417 := @Cash.Proof.both ℝ _ q301 q292 q381 q403 Cash.Proof.z Cash.Proof.z Cash.Proof.z q379 q416 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q418 := @Cash.Proof.cLeaf ℝ q17 q116 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q419 := @Cash.Proof.both ℝ _ q302 q303 q405 q338 Cash.Proof.z Cash.Proof.z Cash.Proof.z q417 q418 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q420 := @Cash.Proof.both ℝ _ q305 q306 q407 q408 Cash.Proof.z Cash.Proof.z Cash.Proof.z q415 q419 (@Cash.Proof.azl ℝ q17 Cash.Proof.z)
   have q421 := @Cash.Proof.left0 ℝ _ q309 q310 q375 Cash.Proof.z q310 q373 (@Cash.Proof.azl ℝ q17 q310)
   have q422 := @Cash.Proof.right0 ℝ _ q375 q327 (Cash.Proof.node q309 q310) q310 (Cash.Proof.node q310 q327) q421 (@Cash.Proof.aj ℝ q17 q310 q327)
   have q423 := @Cash.Proof.azr ℝ q17 (Cash.Proof.node q310 q327)
   have q426 := fun (q15 : ¬r s * q3 + u s * q16 + q3 * q6 + (-r s * q7 - q10 + u s * (2 * q6)) ≤ q13) => have q398 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q397 (@Cash.Proof.negLE ℝ _ _ q13 q15) :);
     have q411 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q321 q398 (Cash.Proof.right1 _ _ _ _ _ q409 q410) :); have q424 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q312 q411
     (Cash.Proof.both _ _ _ _ _ _ _ q422 q420 q423) :); have q425 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q62 q424 (@Cash.Proof.both ℝ _ q59 _ q310 q327 _ _ _ q111 (@Cash.Proof.cLeaf ℝ _ q60 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q17 Cash.Proof.z)) :); (Cash.Proof.hfalse q425 :)
   have q427 := @id (r s * q3 + u s * gauge q5 (q3 / u s) + q3 * q6 + rhs s q7 ≤ q13) (Eq.mpr (id q14) (Classical.byContradiction q426))
   exact @id (lhs s q3 + rhs s q7 ≤ q13) q427)

lemma bound :
    s.theta + (Config.expAvg s.b.a s.lhs + Config.expAvg s.b.b s.rhs) ≤ s.fee := by
  have h := ((mean_gauge s.b.pos s.gauge_lhs).add (mean_gauge s.b.pos' s.gauge_rhs)).le
    (mean_moment _ _ _ _) (fun _ hx ↦ s.point_bound hx)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := s.b.a
   let q3 := Config.expAvg q2 (lhs s)
   let q4 := Config.expAvg s.b.b (rhs s)
   let q5 := theta s + (q3 + q4)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q7 := @Cash.Proof.certify _ q6 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (hu s)
   have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (exp_pos
     (-s.g))
   let q9 := rexp (-s.g)
   have q10 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q9 1 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (q2⁻¹) _ _ _ 1 q10) rfl
   have q12 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q12 rfl
   have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _)) q13
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (Cash.Proof.preL (q2⁻¹) _ _ _ 1 q10) rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q6 q9) q15
   let q17 := Band.mu s.b
   have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q19 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q20 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q19
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q22 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q20 q21
   have q23 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q24 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 2) q22) q23
   have q25 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 s.w) q24 q25
   let q27 := Cash.Proof.pre q17 1 Cash.Proof.eps
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
   have q29 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre s.w 1 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q17 _ _ _ 1 q29) rfl
   let q31 := Cash.Proof.leaf ⟨0, 1, 1⟩ q27
   let q32 := Cash.Proof.pre q17 1 (Cash.Proof.pre s.w 1 Cash.Proof.eps)
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q34 := Cash.Proof.mulR _ _ _ _ _ _ q28 q30 (@Cash.Proof.ajs ℝ q6 q31 q33)
   have q35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q26 q34
   have q36 := Cash.Proof.normAdd _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q6 (Band.edge s.b)) (@Cash.Proof.left1 ℝ _ q33 q31 _ _ _ (@Cash.Proof.aj ℝ _ q31 _) (@Cash.Proof.aj ℝ _ q33 _))
   let q37 := u s * q9
   have q38 := Cash.Proof.normAdd _ q37 _ _ _ q36 (@Cash.Proof.normMul ℝ _ _ q9 _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.normAtom ℝ q6 q9) q11) (@Cash.Proof.left0 ℝ _ q33 _ _ _ _ (@Cash.Proof.ajs ℝ _ q33 _) (@Cash.Proof.aj ℝ _ _ _))
   let q39 := Cash.Proof.pre q2⁻¹ 1 (Cash.Proof.pre q9 1 Cash.Proof.eps)
   have q40 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q41 := Cash.Proof.leaf ⟨4, 0, 0⟩ q39
   have q42 := Cash.Proof.right0 _ _ _ _ _ q40 (@Cash.Proof.aj ℝ q6 q41 q33)
   let q43 := Cash.Proof.pre (Band.edge s.b) 1 Cash.Proof.eps
   let q44 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
   let q45 := Cash.Proof.node q31 q44
   have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q41 q33) q45
   have q47 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q48 := 3 * u s * q9
   have q49 := Cash.Proof.normAdd q48 (rate s + q37) _ _ _ q16 q38 (Cash.Proof.right0 _ _ _ _ _ q42 q46)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q39) (@Eq.refl Bool true)
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q6 q9) q11
   have q52 := Cash.Proof.normMul q37 _ _ _ _ q51 (@Cash.Proof.normNat ℝ q6 2) q50
   have q53 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   let q54 := Cash.Proof.leaf ⟨6, 0, 0⟩ q39
   have q55 := Cash.Proof.left0 _ _ _ _ _ q53 (@Cash.Proof.aj ℝ q6 q54 q33)
   let q56 := Cash.Proof.node q54 q33
   have q57 := Cash.Proof.left0 _ _ _ _ _ q55 (@Cash.Proof.aj ℝ q6 q56 q45)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
   have q59 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL q17 _ _ _ 1 q59) rfl
   let q61 := Cash.Proof.leaf ⟨1, 0, 1⟩ q27
   let q62 := Cash.Proof.pre q17 1 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   let q63 := Cash.Proof.leaf ⟨0, 1, 1⟩ q62
   have q64 := Cash.Proof.mulR _ _ _ _ _ _ q58 q60 (@Cash.Proof.ajs ℝ q6 q61 q63)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q27) rfl
   have q66 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q20 q65
   have q67 := @Cash.Proof.normAtom ℝ q6 eulerMascheroniConstant
   have q68 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps))
   have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (Cash.Proof.normNeg _ _ _ q67 q68) q69
   have q71 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q17 2) q66) q70 q64
   have q72 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q73 := @Cash.Proof.left0 ℝ _ q31 q44 q61 Cash.Proof.z q44 q72 (@Cash.Proof.azl ℝ q6 q44)
   let q74 := Cash.Proof.node q63 q44
   have q75 := @Cash.Proof.right1 ℝ _ q63 q61 q45 q44 q74 q73 (@Cash.Proof.aj ℝ q6 q63 q44)
   have q76 := Cash.Proof.left1 _ _ _ _ _ q75 (@Cash.Proof.aj ℝ q6 q56 q74)
   have q77 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q49 q52 q57) q71 q76
   have q78 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.aj ℝ _ _ _)
   let q79 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q80 := @Cash.Proof.cLeaf ℝ q6 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q81 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q82 := @Cash.Proof.cLeaf ℝ q6 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q83 := Cash.Proof.both _ _ _ _ _ _ _ q80 q82 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   let q85 := Cash.Proof.leaf ⟨0, 1, 0⟩ q81
   let q86 := Cash.Proof.node q54 q84
   let q87 := Cash.Proof.node q33 q85
   have q88 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q54 q84) (@Cash.Proof.aj ℝ q6 q33 q85) (@Cash.Proof.aj ℝ q6 q86 q87)
   have q89 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q86 q87) q74
   have q90 := Cash.Proof.normSub _ _ _ _ _ q77 (Cash.Proof.normNeg _ _ _ q78 q83) (Cash.Proof.left0 _ _ _ _ _ q88 q89)
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q90 h
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 90⟩) (⟨6, 0, 90⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) (@Cash.Proof.epsR ℝ q6 q79) (@Eq.refl Bool true)
   let q94 := Cash.Proof.leaf ⟨6, 0, 90⟩ q39
   let q95 := Cash.Proof.leaf ⟨0, 1, 90⟩ q79
   have q96 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q6 q94 q95)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 90⟩) (⟨1, 0, 90⟩) (@Cash.Proof.epsR ℝ q6 q32) (@Eq.refl Bool true)
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) (@Cash.Proof.epsR ℝ q6 q81) (@Eq.refl Bool true)
   let q99 := Cash.Proof.leaf ⟨1, 0, 90⟩ q32
   let q100 := Cash.Proof.leaf ⟨0, 1, 90⟩ q81
   have q101 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ q6 q99 q100)
   let q102 := Cash.Proof.node q94 q95
   let q103 := Cash.Proof.node q99 q100
   have q104 := Cash.Proof.mulL _ _ _ _ _ _ q96 q101 (@Cash.Proof.aj ℝ q6 q102 q103)
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 90⟩) (⟨0, 1, 181⟩) (@Cash.Proof.epsR ℝ q6 q62) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 90⟩) (⟨1, 0, 90⟩) (@Cash.Proof.epsR ℝ q6 q43) rfl
   let q107 := Cash.Proof.leaf ⟨0, 1, 181⟩ q62
   let q108 := Cash.Proof.leaf ⟨1, 0, 90⟩ q43
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q105 q106 (@Cash.Proof.aj ℝ q6 q107 q108)
   have q110 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q102 q103) (Cash.Proof.node q107 q108)
   have q111 := Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 90⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q104 q109 q110)
   have q112 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q48 q61 _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q17 2) q66) q16 (@Cash.Proof.ajs ℝ _ q61 _)) q78 (@Cash.Proof.left0 ℝ _ _ q61 _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _
     (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q61))
   have q113 := @Cash.Rules.div_rule ℝ q6 (1 - eulerMascheroniConstant) 2
   have q114 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 2) q19
   have q115 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q115 rfl
   have q117 := Cash.Proof.mulL _ _ _ _ _ _ q21 q116 (@Cash.Proof.aj ℝ _ _ _)
   have q118 := Eq.trans q113 (Cash.Proof.normMul _ _ _ _ _ q70 q114 q117)
   have q119 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 s.w) q118 (@Cash.Proof.ajs ℝ _ _ _)
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL q17 _ _ _ 1 q59) rfl
   let q121 := Cash.Proof.node q63 q61
   have q122 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre eulerMascheroniConstant 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) q61 q63 q121 q65 q120
     (@Cash.Proof.ajs ℝ q6 q61 q63)
   have q123 := Cash.Proof.mulR _ _ _ _ _ _ q122 q30 (@Cash.Proof.ajs ℝ q6 q121 q33)
   have q124 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q17) q119 q123
   have q125 := Cash.Proof.normAdd _ _ _ _ _ q124 (@Cash.Proof.normAtom ℝ q6 (Band.edge s.b)) (@Cash.Proof.left1 ℝ _ q33 q121 q44 _ _ (@Cash.Proof.left1 ℝ _ q63 q61 q44 _ _ (@Cash.Proof.aj ℝ _ q61 q44) (@Cash.Proof.aj ℝ _ q63 _))
     (@Cash.Proof.aj ℝ _ q33 _))
   have q126 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (Cash.Proof.preL (q2⁻¹) _ _ _ 1 q10) rfl
   have q127 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) q12 rfl
   have q129 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 100) (@Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q128
   have q130 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 100 q2) q129) (@Cash.Proof.normAtom ℝ q6 q9) q126
   have q131 := Cash.Proof.normAdd _ _ _ _ _ q125 q130 (@Cash.Proof.left0 ℝ _ q33 _ _ _ _ (@Cash.Proof.ajs ℝ _ q33 _) (@Cash.Proof.aj ℝ _ _ _))
   have q132 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
   have q133 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q135 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨100, 0, 0⟩ q39) q33 (Cash.Proof.leaf ⟨0, 100, 0⟩ q39) q134 Cash.Proof.z Cash.Proof.z Cash.Proof.z q132 q133 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q136 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q137 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q138 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q137 q138 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q136 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q141 := Cash.Proof.both _ _ _ _ _ _ _ q135 q140 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q142 := Cash.Proof.normNeg (Band.feeG s.b s.w + 100 / q2 * q9) _ _ q131 q141
   have q143 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨3, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 97, 0⟩) rfl
   let q144 := Cash.Proof.leaf ⟨0, 97, 0⟩ q39
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q146 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.aj ℝ q6 q144 q145)
   let q147 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   let q148 := Cash.Proof.node q144 q145
   let q149 := Cash.Proof.node q134 q147
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q146 (@Cash.Proof.ajs ℝ q6 q147 q134) (@Cash.Proof.aj ℝ q6 q148 q149)
   let q151 := Cash.Proof.leaf ⟨0, 1, 0⟩ q43
   have q152 := Cash.Proof.right0 _ _ _ _ _ q137 (@Cash.Proof.azl ℝ q6 q151)
   let q153 := Cash.Proof.leaf ⟨1, 0, 1⟩ q62
   have q154 := Cash.Proof.right1 _ _ _ _ _ q152 (@Cash.Proof.aj ℝ q6 q153 q151)
   have q155 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q148 q149) (Cash.Proof.node q153 q151)
   have q156 := Cash.Proof.normSub q5 _ _ _ _ q112 q142 (Cash.Proof.both _ _ _ _ _ _ _ q150 q154 q155)
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 97, 0⟩) (⟨1, 0, 90⟩) (⟨0, 97, 90⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 90⟩) (⟨1, 0, 90⟩) (@Cash.Proof.epsR ℝ q6 q79) rfl
   let q160 := Cash.Proof.leaf ⟨0, 97, 90⟩ q39
   let q161 := Cash.Proof.leaf ⟨1, 0, 90⟩ q79
   have q162 := Cash.Proof.mulL _ _ _ _ _ _ q158 q159 (@Cash.Proof.aj ℝ q6 q160 q161)
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) (@Cash.Proof.epsR ℝ q6 q32) rfl
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 90⟩) (⟨1, 0, 90⟩) (@Cash.Proof.epsR ℝ q6 q81) rfl
   let q165 := Cash.Proof.leaf ⟨0, 1, 90⟩ q32
   let q166 := Cash.Proof.leaf ⟨1, 0, 90⟩ q81
   have q167 := Cash.Proof.mulL _ _ _ _ _ _ q163 q164 (@Cash.Proof.aj ℝ q6 q165 q166)
   let q168 := Cash.Proof.node q160 q161
   let q169 := Cash.Proof.node q165 q166
   have q170 := Cash.Proof.mulL _ _ _ _ _ _ q162 q167 (@Cash.Proof.aj ℝ q6 q168 q169)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 90⟩) (⟨1, 0, 181⟩) (@Cash.Proof.epsR ℝ q6 q62) rfl
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) (@Cash.Proof.epsR ℝ q6 q43) rfl
   let q173 := Cash.Proof.leaf ⟨1, 0, 181⟩ q62
   let q174 := Cash.Proof.leaf ⟨0, 1, 90⟩ q43
   have q175 := Cash.Proof.mulL _ _ _ _ _ _ q171 q172 (@Cash.Proof.aj ℝ q6 q173 q174)
   have q176 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q168 q169) (Cash.Proof.node q173 q174)
   have q178 := @Cash.Proof.cLeaf ℝ q6 q62 (⟨0, 1, 181⟩) (⟨1, 0, 181⟩) rfl
   have q179 := @Cash.Proof.cLeaf ℝ q6 q43 (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) rfl
   have q180 := @Cash.Proof.both ℝ _ q107 q108 q173 q174 Cash.Proof.z Cash.Proof.z Cash.Proof.z q178 q179 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q181 := @Cash.Proof.cLeaf ℝ q6 q32 (⟨1, 0, 90⟩) (⟨0, 1, 90⟩) rfl
   have q182 := @Cash.Proof.cLeaf ℝ q6 q81 (⟨0, 1, 90⟩) (⟨1, 0, 90⟩) rfl
   have q183 := @Cash.Proof.both ℝ _ q99 q100 q165 q166 Cash.Proof.z Cash.Proof.z Cash.Proof.z q181 q182 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q184 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨6, 0, 90⟩) (⟨0, 97, 90⟩) (⟨0, 1, 0⟩) rfl
   have q185 := @Cash.Proof.cLeaf ℝ q6 q79 (⟨0, 1, 90⟩) (⟨1, 0, 90⟩) rfl
   have q186 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
   have q187 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q184 q185 q186) q183 q186
   have q189 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q191 := fun (q1 : ¬q5 ≤ fee s) => have q157 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q156 (Cash.Proof.negLE _ _ _ q1) :); have q177 := (Cash.Proof.hmul _ _ _ _ _ q157 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 90⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q170 q175 q176) :); have q188 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q111 q177 (Cash.Proof.both _ _ _ _ _ _ _ q187 q180 q186) :);
     have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q8 q11) q188 q189 :); (Cash.Proof.hfalse q190 :)
   exact Classical.byContradiction q191)

/-! ## Factorization on this band -/

def scale (z : ℂ) := (exp (-s.r) : ℂ) * z

lemma wr : s.w ≤ s.r := by
  have : s.b.mu ≤ s.u := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q4 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.b.b⁻¹)) q3 (@Cash.Proof.azr ℝ _ _)
                             have q5 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q4 (hv s)
                             have q6 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.b.b⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.b.b⁻¹)) q6
                             have q8 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.b.a⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.b.b⁻¹ 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.b.a⁻¹)) q7 q8
                             have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.b.a⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (s.b.a⁻¹)) q10
                             have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.b.b⁻¹ 1 Cash.Proof.eps))
                             have q13 := Cash.Proof.normSub _ _ _ _ _ q9 q11 (Cash.Proof.left0 _ _ _ _ _ q10 q12)
                             have q16 := fun (q1 : ¬Band.mu s.b ≤ u s) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q5 q14 q6) :)
                             exact Classical.byContradiction q16)
  have h := log_nonpos (show 0 ≤ s.b.mu / s.u by (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                    (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos s.b)
                                                  have q6 := fun (q4 : 0 < (u s)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                    (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q4
                                                  let q8 := Cash.Proof.pre (u s) 1 Cash.Proof.eps
                                                  have q9 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (u s)) q9
                                                  have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)
                                                  have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                  have q14 := fun (q7 : u s ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 q7
                                                  have q15 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (u s)))
                                                  have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                  have q18 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
                                                  have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u s)) q17 q18
                                                  have q20 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q19 (hu s)
                                                  have q21 := @Cash.Proof.cLeaf ℝ q2 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q23 := fun (q16 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q8)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q16 q20 q21)
                                                  have q24 := Or.resolve_right (Or.imp q6 q14 (And.left q15)) q23
                                                  have q25 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps)
                                                  have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Band.mu s.b) _ _ _ 1 q25) rfl
                                                  have q27 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Band.mu s.b) (u s)) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) q26)
                                                  have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Band.mu s.b) 1 (Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.azl ℝ _ _)
                                                  have q32 := fun (q1 : ¬0 ≤ Band.mu s.b / u s) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :);
                                                    have q31 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q3 q24 q26) q30 q28 :); (Cash.Proof.hfalse q31 :)
                                                  exact Classical.byContradiction q32)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                             let q2 := Band.mu s.b
                                                                                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                             let q4 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                                                             have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q5
                                                                                             let q7 := Cash.Proof.pre (u s) 1 Cash.Proof.eps
                                                                                             have q8 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (u s)) q6 q8
                                                                                             have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 this
                                                                                             have q13 := fun (q11 : 0 < (u s)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                               (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q11
                                                                                             have q15 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (u s)) q15
                                                                                             let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                                             have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q16 (@Cash.Proof.azl ℝ q3 q17)
                                                                                             have q20 := fun (q14 : u s ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 q14
                                                                                             have q21 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (u s)))
                                                                                             have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                             have q24 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                                                                             have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (u s)) q23 q24
                                                                                             have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (hu s)
                                                                                             have q27 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                             have q29 := fun (q22 : Cash.Proof.Holds Cash.Proof.Kind.ge q17) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q22 q26 q27)
                                                                                             have q30 := Or.resolve_right (Or.imp q13 q20 (And.left q21)) q29
                                                                                             let q31 := Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps
                                                                                             have q32 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q31)
                                                                                             have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                                                                                             have q34 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q31)
                                                                                             have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q34 rfl
                                                                                             let q36 := Cash.Proof.pre (u s) 1 q31
                                                                                             let q37 := Cash.Proof.pre q2 1 q31
                                                                                             have q38 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
                                                                                             have q39 := Cash.Proof.hmul _ _ _ _ _ q10 q30 (Cash.Proof.mulL _ _ _ _ _ _ q33 q35 q38)
                                                                                             have q42 := fun (q40 : u s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q18 q40
                                                                                             have q44 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (u s)) (@Cash.Proof.normAtom ℝ q3 ((u s)⁻¹)) q33
                                                                                             have q46 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
                                                                                             have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q45 q44) q46
                                                                                             have q49 := fun (q43 : u s * (u s)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q47 q43
                                                                                             have q52 := fun (q50 : Cash.Proof.Holds Cash.Proof.Kind.eq q17) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q50 q26 q27)
                                                                                             have q53 := Or.resolve_left (Or.imp q42 q49 (And.right (And.right q21))) q52
                                                                                             have q54 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                             have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q54
                                                                                             have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                             let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                                                                             have q58 := @Cash.Proof.normMul ℝ _ q2 ((u s)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (Cash.Proof.leaf ⟨1, 0, 0⟩ q31) q57 (@Cash.Proof.normAtom ℝ q3 q2)
                                                                                               (@Cash.Proof.normAtom ℝ q3 ((u s)⁻¹)) q56
                                                                                             have q59 := Eq.trans (@Cash.Rules.div_rule ℝ q3 q2 (u s)) q58
                                                                                             have q60 := @Cash.Proof.ajs ℝ q3 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                                                             have q64 := fun (q1 : ¬q2 / u s ≤ 1) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q59 q55 q60)
                                                                                               (Cash.Proof.negLE _ _ _ q1) :); have q62 := (Cash.Proof.hadd _ _ _ _ _ q53 q61 (@Cash.Proof.right0 ℝ _ _ q57 _ _ _
                                                                                               (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q54 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ q57)) :);
                                                                                               have q63 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q39 q62 (@Cash.Proof.both ℝ _ _ _ _ q57 _ _ _ q44
                                                                                               (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q63 :)
                                                                                             exact Classical.byContradiction q64))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q3 := @Cash.Proof.normAtom ℝ q2 (log (Band.mu s.b / u s))
   have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (Band.mu s.b / u s)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q5 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (Band.mu s.b / u s)) 1 Cash.Proof.eps))
   have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q3 q4) q5
   have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 h
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := @Cash.Rules.div_rule ℝ q2 (log (Band.mu s.b / u s)) 2
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
   have q11 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q2 2) q10
   have q12 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (log (Band.mu s.b / u s)) 1 Cash.Proof.eps)
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q12 (@Eq.refl Bool true)
   have q14 := Eq.trans q9 (Cash.Proof.normMul _ _ _ _ _ q3 q11 q13)
   have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (Band.mu s.b / u s)) 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.w) (Cash.Proof.normNeg _ _ _ q14 q15) (@Cash.Proof.ajs ℝ _ _ _)
   have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (Band.mu s.b / u s)) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q18 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.w) (Cash.Proof.normNeg _ _ _ q16 q19) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azr ℝ _ _))
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
   have q25 := fun (q1 : ¬s.w ≤ r s) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hmul _ _ _ _ _ q21 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) q22 :);
     have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q23 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q24 :)
   exact Classical.byContradiction q25)

lemma scale_norm (z : ℂ) : ‖s.scale z‖ = exp (-s.r) * ‖z‖ := by
  rw [scale, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]

lemma unscale (z c : ℂ) :
    z = exp s.r * (s.scale (z-c) + s.scale c) := by
  rw [scale, scale, ← mul_add, sub_add_cancel, ← mul_assoc,
    ← Complex.ofReal_mul, exp_pair, Complex.ofReal_one, one_mul]

lemma scale_small {z : ℂ} (hz : ‖z‖ ≤ 2 * exp (s.w+s.g)) :
    ‖s.scale z‖ ≤ 2 * exp s.g := by
  rw [scale_norm]
  refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  gcongr; (set_option backward.isDefEq.respectTransparency false in
           let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
           have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s.w) q3
           have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (r s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps))
           have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (r s)) q4 q5
           have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (wr s)
           have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s.g) q8
           have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (r s) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
           have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (r s)) q10
           have q12 := Cash.Proof.normAdd _ _ _ _ _ q11 (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.w) (@Cash.Proof.normAtom ℝ q2 s.g) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
             (@Cash.Proof.aj ℝ _ _ _))
           have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (r s) 1 Cash.Proof.eps)))
           have q14 := Cash.Proof.normSub _ _ _ _ _ q12 q9 (Cash.Proof.left1 _ _ _ _ _ q8 q13)
           have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
           have q17 := Cash.Proof.both _ _ _ _ _ _ _ q16 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
           have q19 := fun (q1 : ¬-r s + (s.w + s.g) ≤ s.g) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q7 q15 q17) :)
           exact Classical.byContradiction q19)

variable {t : ℝ}

def Core (t : ℝ) (z : ℂ) := core (t*s.u) s.g (s.scale z)
def Left (t : ℝ) (c : ℂ) := left (t*s.u) s.g s.r (s.scale c)
def Right (t : ℝ) (z : ℂ) := right (t*s.u) s.g s.r (s.scale z)

lemma factor_scan (z c : ℂ) (j k : ℕ) :
    (j.choose k : ℂ) * z^(j-k) =
      ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
        s.Core t (z-c) p q * s.Left t c j p * s.Right t (z-c) k q :=
  factor (s.unscale z c) j k

lemma factor_left (ht : 0 < t) {d ε : ℝ} (hε : 0 < ε) {c : ℂ}
    (hc : ‖c‖ ≤ exp (s.w + d*s.b.a - 3*s.g)) {p j : ℕ} (hp : p ≤ j) :
    ‖s.Left t c j p‖ ≤ exp (d*s.b.a*(j-p : ℝ) + t*(s.lhs (j/t) + ε)) := by
  have hv : ‖s.scale c‖ ≤ exp (d*s.b.a - 3*s.g) := by
    rw [scale_norm]
    refine (mul_le_mul_of_nonneg_left hc (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     have q4 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 s.w) q4
     have q6 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (r s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps))
     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (r s)) q5 q6
     have q8 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q7 (wr s)
     have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (r s) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (r s)) q9
     have q11 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre s.b.a 1 Cash.Proof.eps)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q11) rfl
     have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 d) (@Cash.Proof.normAtom ℝ q3 s.b.a) q12
     have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.w) q13 (@Cash.Proof.ajs ℝ _ _ _)
     have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre s.g 1 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) q15 rfl
     have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 3) (@Cash.Proof.normAtom ℝ q3 s.g) q16
     have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.g 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
     have q19 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs ℝ _ _ _)
     have q20 := Cash.Proof.normAdd _ _ _ _ _ q10 q19 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q21 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.ajs ℝ _ _ _)
     have q22 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.g 1 Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre d 1 (Cash.Proof.pre s.b.a 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q25 := @Cash.Proof.azl ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (r s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.w 1 Cash.Proof.eps)))
     have q26 := Cash.Proof.both _ _ _ _ _ _ _ q22 (Cash.Proof.left0 _ _ _ _ _ q23 q25) q25
     have q27 := Cash.Proof.normSub _ _ _ _ _ q20 (Cash.Proof.normNeg _ _ _ q21 q24) q26
     have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.w 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q30 := Cash.Proof.both _ _ _ _ _ _ _ q9 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q32 := fun (q1 : ¬-r s + (s.w + d * s.b.a - 3 * s.g) ≤ d * s.b.a - 3 * s.g) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q8 q28 q30) :)
     exact Classical.byContradiction q32)
  unfold Left
  refine (left_bound (mul_pos ht s.hu) s.hg s.r hv hp).trans ?_
  rw [exp_le_exp, lhs, div_div]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := s.b.a
   let q3 := d * q2 * (Nat.cast j - Nat.cast p)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := rexp (-s.g)
   let q6 := r s * Nat.cast j + G (t * u s) (2 * s.g) j + Nat.cast j * q5
   let q7 := gauge (2 * s.g) (Nat.cast j / (t * u s))
   let q9 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q10 := Cash.Proof.pre t 1 Cash.Proof.eps
   have q11 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 t) q11
   have q13 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q9) q12 q13
   have q16 := fun (q8 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q14 q8
   let q18 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have q19 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t) (@Cash.Proof.normAtom ℝ q9 (t⁻¹)) q20
   have q22 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre t 1 q18) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q9) (Cash.Proof.normNeg _ _ _ q21 q22) (@Cash.Proof.aj ℝ _ _ _)
   have q25 := fun (q17 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q17
   have q26 := And.right (And.right (@Cash.Rules.inv_rule ℝ q9 t))
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q29 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
   have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t) q28 q29
   have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q30 ht
   have q32 := @Cash.Proof.cLeaf ℝ q9 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q34 := fun (q27 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q27 q31 q32)
   have q35 := Or.resolve_left (Or.imp q16 q25 (And.right (And.right q26))) q34
   let q36 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q37 := Cash.Proof.preL (t⁻¹) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q36)
   have q38 := Cash.Proof.preR (Nat.cast j) _ _ _ 1 (Cash.Proof.preL t _ _ _ 1 q37)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q38 rfl
   let q40 := Cash.Proof.pre (Nat.cast j) 1 q36
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q40) (@Eq.refl Bool true)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q43 := Cash.Proof.pre t⁻¹ 1 q36
   let q44 := Cash.Proof.pre t 1 q43
   let q45 := Cash.Proof.pre (Nat.cast j) 1 q44
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
   have q47 := Cash.Proof.mulL _ _ _ _ _ _ q41 q39 (@Cash.Proof.ajs ℝ q9 q42 q46)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q45) (@Eq.refl Bool true)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q40) (@Eq.refl Bool true)
   let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q51 := @Cash.Proof.aj ℝ q9 q50 (Cash.Proof.leaf ⟨0, 1, 0⟩ q40)
   have q52 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q35 q47) (Cash.Proof.mulL _ _ _ _ _ _ q48 q49 q51)
   have q53 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have q54 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 ε) q28 q53
   have q55 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 hε
   have q56 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q56) rfl
   have q58 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q58) rfl
   have q60 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 d) (@Cash.Proof.normAtom ℝ q9 q2) q59
   let q61 : ℝ := Cash.Proof.pre (Nat.cast j) 1 Cash.Proof.eps
   have q62 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q61)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q62) (@Eq.refl Bool true)
   let q64 : ℝ := Cash.Proof.pre (Nat.cast p) 1 Cash.Proof.eps
   have q65 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q64)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL d _ _ _ 1 q65) (@Eq.refl Bool true)
   have q67 := Cash.Proof.mulR _ _ _ _ _ _ q63 q66 (@Cash.Proof.ajs ℝ _ _ _)
   have q68 := @Cash.Proof.cLeaf ℝ q9 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast p)) q68
   have q70 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) (Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
   have q71 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast j)) q69 q70
   have q72 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (r s) 1 Cash.Proof.eps)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast j) _ _ _ 1 q72) rfl
   have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (r s)) (@Cash.Proof.normAtom ℝ q9 (Nat.cast j)) q73
   have q75 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (u s) 1 Cash.Proof.eps)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q75) rfl
   have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t) (@Cash.Proof.normAtom ℝ q9 (u s)) q76
   let q78 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q79 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q78)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q79) (@Eq.refl Bool true)
   have q81 := Cash.Proof.normMul _ _ _ _ _ q77 (@Cash.Proof.normAtom ℝ q9 q7) q80
   have q82 := Cash.Proof.normAdd _ _ _ _ _ q74 q81 (@Cash.Proof.aj ℝ _ _ _)
   have q83 := Cash.Proof.preL (Nat.cast j) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q36)
   have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q83 rfl
   have q85 := @Cash.Proof.normMul ℝ _ (Nat.cast j) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) q42 (@Cash.Proof.normAtom ℝ q9 (Nat.cast j)) (@Cash.Proof.normAtom ℝ q9 q5) q84
   let q86 := Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre (r s) 1 Cash.Proof.eps)
   let q87 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   let q88 := Cash.Proof.node q87 q42
   let q89 := Cash.Proof.pre (u s) 1 q78
   let q90 := Cash.Proof.pre t 1 q89
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q90
   have q92 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q87 q42) (@Cash.Proof.aj ℝ q9 q88 q91)
   have q93 := Cash.Proof.normAdd _ q6 _ _ _ (Cash.Proof.normMul _ _ _ _ _ q60 q71 q67) (Cash.Proof.normAdd _ _ _ _ _ q82 q85 q92) (@Cash.Proof.both ℝ _ _ _ q88 q91 _ _ _ (@Cash.Proof.aj ℝ _ _ q88) (@Cash.Proof.aj ℝ _ _ q91)
     (@Cash.Proof.aj ℝ _ _ _))
   have q94 := Cash.Proof.preL (Nat.cast j) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
   have q96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast j)) (@Cash.Proof.normAtom ℝ q9 (t⁻¹)) q95
   have q97 := Eq.trans (@Cash.Rules.div_rule ℝ q9 (Nat.cast j) t) q96
   have q98 := Cash.Proof.preL (r s) _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q18)
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast j) _ _ _ 1 q98) rfl
   have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (r s)) q97 q99
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q103 := @Cash.Proof.normMul ℝ _ (u s) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q78) q102 (@Cash.Proof.normAtom ℝ q9 (u s)) (@Cash.Proof.normAtom ℝ q9 q7) q101
   let q104 := Cash.Proof.pre (r s) 1 q18
   let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 q104)
   have q106 := Cash.Proof.normAdd _ _ _ _ _ q100 q103 (@Cash.Proof.ajs ℝ q9 q105 q102)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast j) _ _ _ 1 q37) (@Eq.refl Bool true)
   have q108 := Cash.Proof.normMul _ _ _ _ _ q97 (@Cash.Proof.normAtom ℝ q9 q5) q107
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast j) 1 q43)
   have q110 := @Cash.Proof.aj ℝ q9 q102 (Cash.Proof.node q105 q109)
   have q111 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q105 q109) q110
   have q112 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q106 q108 q111) (@Cash.Proof.normAtom ℝ q9 ε) (@Cash.Proof.left1 ℝ _ q102 _ _ _ _ (@Cash.Proof.left0 ℝ _ q105 q109 _ _ _ (@Cash.Proof.aj ℝ _ q105 _)
     (@Cash.Proof.aj ℝ _ _ q109)) (@Cash.Proof.aj ℝ _ q102 _))
   have q113 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q89 q89 1 (@Cash.Proof.epsL ℝ q9 q89)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q113 (@Eq.refl Bool true)
   have q115 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q104)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR (Nat.cast j) _ _ _ 1 q115) (@Eq.refl Bool true)
   have q117 := Cash.Proof.mulR _ _ _ _ _ _ q116 q57 (@Cash.Proof.ajs ℝ _ _ _)
   have q118 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps q43 q43 1 (@Cash.Proof.epsL ℝ q9 q43)
   have q119 := @Cash.Proof.preR ℝ _ (Nat.cast j) q10 q43 q44 1 q118
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 (@Eq.refl Bool true)
   have q121 := Cash.Proof.mulR _ _ _ _ _ _ q117 q120 (@Cash.Proof.aj ℝ _ _ q50)
   let q122 := Cash.Proof.pre t 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   let q123 := Cash.Proof.pre (Nat.cast j) 1 (Cash.Proof.pre t 1 q104)
   let q124 := Cash.Proof.leaf ⟨1, 0, 0⟩ q123
   have q125 := @Cash.Proof.ajs ℝ q9 q91 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q124) q50)
   have q126 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 t) q112 (Cash.Proof.mulR _ _ _ _ _ _ q114 q121 q125)
   have q127 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q60 q71 q67) q126 (@Cash.Proof.both ℝ _ _ _ _ q91 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q91) (@Cash.Proof.aj ℝ _ _ _))
   have q128 := @Cash.Proof.cLeaf ℝ q9 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q129 := @Cash.Proof.cLeaf ℝ q9 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q130 := @Cash.Proof.cLeaf ℝ q9 q123 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q131 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
   let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q123
   have q133 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q122) q124 q131 q132 Cash.Proof.z Cash.Proof.z Cash.Proof.z q129 q130 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q133 q128 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q135 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre d 1 (Cash.Proof.pre q2 1 q64)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := Cash.Proof.both _ _ _ _ _ _ _ q134 q135 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q137 := @Cash.Proof.cLeaf ℝ q9 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre d 1 (Cash.Proof.pre q2 1 q61)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q138 q137 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q136 q139 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
   let q141 := Cash.Proof.node (Cash.Proof.node q131 q132) q46
   have q142 := Cash.Proof.right1 _ _ _ _ _ q135 (@Cash.Proof.azr ℝ q9 q141)
   have q143 := Cash.Proof.left0 _ _ _ _ _ q142 (@Cash.Proof.aj ℝ q9 q141 q88)
   have q144 := Cash.Proof.both _ _ _ _ _ _ _ q143 q139 (@Cash.Proof.azr ℝ q9 (Cash.Proof.node q141 q88))
   have q145 := Cash.Proof.normSub _ _ _ _ _ q93 (Cash.Proof.normNeg _ _ _ q127 q140) q144
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q86) rfl
   have q148 := Cash.Proof.preR (r s) _ _ _ 1 (@Cash.Proof.epsR ℝ q9 q18)
   have q149 := Cash.Proof.preR (Nat.cast j) _ _ _ 1 (Cash.Proof.preL t _ _ _ 1 q148)
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q149 rfl
   have q151 := Cash.Proof.mulL _ _ _ _ _ _ q147 q150 (@Cash.Proof.ajs ℝ q9 q87 q132)
   have q152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q123) (@Eq.refl Bool true)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q86) rfl
   let q154 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   have q155 := Cash.Proof.mulL _ _ _ _ _ _ q152 q153 (@Cash.Proof.aj ℝ q9 q124 q154)
   have q156 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q35 q151) q155
   have q157 := @Cash.Proof.cLeaf ℝ q9 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q158 := @Cash.Proof.left0 ℝ _ q87 q42 q154 Cash.Proof.z q42 q157 (@Cash.Proof.azl ℝ q9 q42)
   have q159 := @Cash.Proof.cLeaf ℝ q9 q123 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q160 := @Cash.Proof.left1 ℝ _ q131 q132 q124 Cash.Proof.z q131 q159 (@Cash.Proof.azr ℝ q9 q131)
   have q161 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q131 q132) q46 q124 q131 (Cash.Proof.node q131 q46) q160 (@Cash.Proof.aj ℝ q9 q131 q46)
   have q162 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q131 q46) q42
   have q166 := fun (q1 : ¬q3 + q6 ≤ q3 + t * (r s * (Nat.cast j / t) + u s * q7 + Nat.cast j / t * q5 + ε)) => have q146 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q145 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q163 := (Cash.Proof.hadd _ _ _ _ _ q146 q156 (Cash.Proof.both _ _ _ _ _ _ _ q161 q158 q162) :); have q164 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q31 q55 q57) q163
     (@Cash.Proof.right0 ℝ _ _ q42 _ q46 _ (@Cash.Proof.right0 ℝ _ q131 q46 _ _ q46 q129 (@Cash.Proof.azl ℝ _ q46)) (@Cash.Proof.aj ℝ _ q46 q42)) :); have q165 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q52 q164
     (@Cash.Proof.both ℝ _ q50 _ q46 q42 _ _ _ q128 (@Cash.Proof.cLeaf ℝ _ q40 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q165 :)
   exact Classical.byContradiction q166)

lemma factor_right (ht : 0 < t) {ε reach : ℝ} (hε : 0 < ε) (hr : 3*s.g ≤ reach)
    {z : ℂ} (hz : ‖z‖ ≤ 2 * exp (s.w+s.g)) {q k : ℕ} (hq : q ≤ k) :
    ‖s.Right t z k q‖ ≤ exp (reach*(k-q : ℝ) + t*(s.rhs (k/t) + ε)) := by
  unfold Right
  refine (right_bound (mul_pos ht s.hu) s.hg s.r (s.scale_small hz) hq).trans ?_
  rw [exp_le_exp, rhs, div_div]
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq4 := rexp (-s.g)
   let qq5 := 2 * qq4
   let qq6 := -r s * Nat.cast k - G (t * u s) s.g k + t * u s * qq5
   let qq7 := gauge s.g (Nat.cast k / (t * u s))
   let qq8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq8) (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   let qq10 := Cash.Proof.pre t 1 Cash.Proof.eps
   have qq11 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
   have qq12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 t) qq9 qq11
   have qq13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq12 ht
   have qq14 := @Cash.Proof.azr ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
   have qq15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 ε) qq9 qq14
   have qq16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq15 hε
   have qq17 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have qq18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq17) rfl
   have qq20 := @Cash.Proof.cLeaf ℝ qq8 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 t) qq20
   have qq22 := @Cash.Proof.azl ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)
   have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq8) qq21 qq22
   have qq25 := fun (qq19 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq23 qq19
   let qq27 := Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps
   have qq28 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq27)
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
   have qq30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 t) (@Cash.Proof.normAtom ℝ qq8 (t⁻¹)) qq29
   have qq31 := @Cash.Proof.cLeaf ℝ qq8 (Cash.Proof.pre t 1 qq27) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq8) (Cash.Proof.normNeg _ _ _ qq30 qq31) (@Cash.Proof.aj ℝ _ _ _)
   have qq34 := fun (qq26 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq32 qq26
   have qq35 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq8 t))
   have qq37 := @Cash.Proof.cLeaf ℝ qq8 qq10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq39 := fun (qq36 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq36 qq13 qq37)
   have qq40 := Or.resolve_left (Or.imp qq25 qq34 (And.right (And.right qq35))) qq39
   let qq41 := Cash.Proof.pre (r s) 1 Cash.Proof.eps
   have qq42 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre (Nat.cast k) 1 qq41)
   have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq42 rfl
   have qq44 := Cash.Proof.preR (r s) _ _ _ 1 (@Cash.Proof.epsR ℝ qq8 qq27)
   have qq45 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (Cash.Proof.preL t _ _ _ 1 qq44)
   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq45 rfl
   have qq47 := Cash.Proof.mulL _ _ _ _ _ _ qq43 qq46 (@Cash.Proof.ajs ℝ _ _ _)
   let qq48 := Cash.Proof.pre s.g 1 Cash.Proof.eps
   have qq49 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 qq48) rfl
   have qq50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq8 3) (@Cash.Proof.normAtom ℝ qq8 s.g) qq49
   have qq51 := @Cash.Proof.cLeaf ℝ qq8 qq48 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have qq52 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre reach 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3, 0⟩ qq48)
   have qq53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 reach) (Cash.Proof.normNeg _ _ _ qq50 qq51) qq52
   have qq54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq53 hr
   have qq55 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq48) rfl
   have qq56 := @Cash.Proof.epsR ℝ qq8 (Cash.Proof.pre reach 1 Cash.Proof.eps)
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) qq56 rfl
   have qq58 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48) (Cash.Proof.leaf ⟨1, 0, 2⟩ (Cash.Proof.pre reach 1 Cash.Proof.eps))
   have qq59 := Cash.Proof.hmul _ _ _ _ _ qq54 (@Cash.Proof.hpos ℝ qq8 (⟨1, 0, 2⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq55 qq57 qq58)
   have qq60 := @Cash.Proof.sendCmp ℝ qq8 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge q k hq
   let qq61 : ℝ := Cash.Proof.pre (Nat.cast q) 1 Cash.Proof.eps
   have qq62 := @Cash.Proof.cLeaf ℝ qq8 qq61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 (Nat.cast q)) qq62
   have qq64 := @Cash.Proof.ajs ℝ qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq61)
   have qq65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 (Nat.cast k)) qq63 qq64
   have qq66 := Cash.Proof.preL reach _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq61)
   have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨0, 1, 0⟩) (⟨0, 1, 2⟩) qq66 rfl
   have qq68 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   have qq69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (Cash.Proof.preL reach _ _ _ 1 qq68) rfl
   have qq70 := Cash.Proof.mulR _ _ _ _ _ _ qq67 qq69 (@Cash.Proof.ajs ℝ _ _ _)
   have qq71 := Cash.Proof.preR (Nat.cast q) _ _ _ 1 (@Cash.Proof.epsR ℝ qq8 qq48)
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq71 rfl
   have qq73 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ qq8 qq48)
   have qq74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq73 rfl
   have qq75 := Cash.Proof.mulR _ _ _ _ _ _ qq72 qq74 (@Cash.Proof.aj ℝ _ _ _)
   let qq76 := Cash.Proof.pre (Nat.cast q) 1 qq48
   let qq77 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq76
   let qq78 := Cash.Proof.pre reach 1 (Cash.Proof.pre (Nat.cast k) 1 Cash.Proof.eps)
   let qq79 := Cash.Proof.leaf ⟨1, 0, 2⟩ qq78
   let qq80 := Cash.Proof.pre (Nat.cast k) 1 qq48
   let qq81 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq80
   let qq82 := Cash.Proof.pre reach 1 qq61
   let qq83 := Cash.Proof.leaf ⟨0, 1, 2⟩ qq82
   have qq84 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq77 qq79) (Cash.Proof.node qq83 qq81)
   have qq85 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq77 qq79) (@Cash.Proof.ajs ℝ qq8 qq81 qq83) qq84
   have qq86 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq59 (Cash.Proof.certify _ _ _ _ qq65 qq60) (Cash.Proof.mulL _ _ _ _ _ _ qq75 qq70 qq85)
   have qq87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq76) rfl
   have qq88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq78) rfl
   have qq89 := Cash.Proof.mulL _ _ _ _ _ _ qq87 qq88 (@Cash.Proof.aj ℝ _ _ _)
   have qq90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq82) rfl
   have qq91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ qq8 qq80) rfl
   have qq92 := Cash.Proof.mulL _ _ _ _ _ _ qq90 qq91 (@Cash.Proof.aj ℝ _ _ _)
   let qq93 := Cash.Proof.leaf ⟨3, 0, 0⟩ qq76
   let qq94 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq78
   let qq95 := Cash.Proof.node qq93 qq94
   let qq96 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq82
   let qq97 := Cash.Proof.node qq96 (Cash.Proof.leaf ⟨0, 3, 0⟩ qq80)
   have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq89 qq92 (@Cash.Proof.aj ℝ qq8 qq95 qq97)
   have qq99 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq86 (@Cash.Proof.hpos ℝ qq8 (⟨3, 0, 0⟩) rfl) qq98
   have qq100 := @Cash.Proof.cLeaf ℝ qq8 qq41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq101 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq8 (r s)) qq100
   have qq102 := Cash.Proof.preR (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsR ℝ qq8 qq41)
   have qq103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq102 rfl
   have qq104 := Cash.Proof.normMul _ _ _ _ _ qq101 (@Cash.Proof.normAtom ℝ qq8 (Nat.cast k)) qq103
   have qq105 := @Cash.Proof.epsL ℝ qq8 (Cash.Proof.pre (u s) 1 Cash.Proof.eps)
   have qq106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq105) rfl
   have qq107 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 t) (@Cash.Proof.normAtom ℝ qq8 (u s)) qq106
   let qq108 := Cash.Proof.pre qq7 1 Cash.Proof.eps
   have qq109 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq108)
   have qq110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq109) (@Eq.refl Bool true)
   have qq111 := Cash.Proof.normMul _ _ _ _ _ qq107 (@Cash.Proof.normAtom ℝ qq8 qq7) qq110
   let qq112 := Cash.Proof.pre (u s) 1 qq108
   let qq113 := Cash.Proof.pre t 1 qq112
   have qq114 := @Cash.Proof.cLeaf ℝ qq8 qq113 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq115 := Cash.Proof.normSub _ _ _ _ _ qq104 (Cash.Proof.normNeg _ _ _ qq111 qq114) (@Cash.Proof.aj ℝ _ _ _)
   let qq116 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq117 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq116)
   have qq118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq117) (@Eq.refl Bool true)
   have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq8 qq116) rfl
   have qq120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq8 2) (@Cash.Proof.normAtom ℝ qq8 qq4) qq119
   have qq121 := Cash.Proof.normAdd _ _ _ _ _ qq115 (Cash.Proof.normMul _ _ _ _ _ qq107 qq120 qq118) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have qq122 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 3, 0⟩) qq71 rfl
   have qq123 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq73 rfl
   have qq124 := Cash.Proof.mulR _ _ _ _ _ _ qq122 qq123 (@Cash.Proof.aj ℝ _ _ _)
   let qq125 := Cash.Proof.leaf ⟨0, 3, 0⟩ qq76
   let qq126 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 qq41)
   let qq127 := Cash.Proof.leaf ⟨3, 0, 0⟩ qq80
   let qq128 := Cash.Proof.pre (u s) 1 qq116
   let qq129 := Cash.Proof.pre t 1 qq128
   let qq130 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq129
   let qq131 := Cash.Proof.node qq130 qq127
   let qq132 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq113
   have qq133 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq127 qq130) (@Cash.Proof.aj ℝ qq8 qq131 qq132)
   let qq134 := Cash.Proof.node qq126 qq125
   have qq135 := @Cash.Proof.aj ℝ qq8 qq134 (Cash.Proof.node qq131 qq132)
   have qq136 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq125 qq126) qq133 qq135
   have qq137 := Cash.Proof.normAdd _ qq6 _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq50 qq65 qq124) qq121 qq136
   have qq138 := Cash.Proof.preL (Nat.cast k) _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq27)
   have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
   have qq140 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 (Nat.cast k)) (@Cash.Proof.normAtom ℝ qq8 (t⁻¹)) qq139
   have qq141 := Eq.trans (@Cash.Rules.div_rule ℝ qq8 (Nat.cast k) t) qq140
   have qq142 := Cash.Proof.preL (r s) _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq27)
   have qq143 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast k) _ _ _ 1 qq142) rfl
   have qq144 := @Cash.Proof.cLeaf ℝ qq8 qq112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq109 rfl
   have qq146 := @Cash.Proof.normMul ℝ _ (u s) qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq108) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq112) (@Cash.Proof.normAtom ℝ qq8 (u s))
     (@Cash.Proof.normAtom ℝ qq8 qq7) qq145
   let qq147 := Cash.Proof.pre (r s) 1 qq27
   let qq148 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k) 1 qq147)
   let qq149 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq112
   have qq150 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ qq101 qq141 qq143) (Cash.Proof.normNeg _ _ _ qq146 qq144) (@Cash.Proof.ajs ℝ qq8 qq148 qq149)
   have qq151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq117 rfl
   let qq152 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq128
   have qq153 := @Cash.Proof.normMul ℝ _ (u s) qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u s) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq116) qq152 (@Cash.Proof.normAtom ℝ qq8 (u s)) qq120 qq151
   have qq154 := @Cash.Proof.aj ℝ qq8 (Cash.Proof.node qq152 qq149) qq148
   have qq155 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq8 qq149 qq152) qq154
   have qq156 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq150 qq153 qq155) (@Cash.Proof.normAtom ℝ qq8 ε) (@Cash.Proof.left0 ℝ _ _ qq148 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ qq148))
   have qq157 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps qq128 qq128 1 (@Cash.Proof.epsL ℝ qq8 qq128)
   have qq158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq157 (@Eq.refl Bool true)
   have qq159 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps qq112 qq112 1 (@Cash.Proof.epsL ℝ qq8 qq112)
   have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq159 (@Eq.refl Bool true)
   let qq161 := Cash.Proof.node qq130 qq132
   have qq162 := @Cash.Proof.mulR ℝ _ qq152 qq149 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) qq130 qq132 qq161 qq158 qq160 (@Cash.Proof.aj ℝ qq8 qq130 qq132)
   have qq163 := Cash.Proof.mulR _ _ _ _ _ _ qq162 qq18 (@Cash.Proof.ajs ℝ _ qq161 _)
   have qq164 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq8 qq147)
   have qq165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (Nat.cast k) _ _ _ 1 qq164) (@Eq.refl Bool true)
   have qq166 := Cash.Proof.mulR _ _ _ _ _ _ qq163 qq165 (@Cash.Proof.ajs ℝ _ _ _)
   have qq167 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 t) qq156 qq166
   have qq168 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq66 rfl
   have qq169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL reach _ _ _ 1 qq68) rfl
   have qq170 := Cash.Proof.mulR _ _ _ _ _ _ qq168 qq169 (@Cash.Proof.ajs ℝ qq8 qq96 qq94)
   have qq171 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq8 reach) qq65 qq170
   let qq172 := Cash.Proof.pre t 1 (Cash.Proof.pre ε 1 Cash.Proof.eps)
   have qq173 := @Cash.Proof.ajs ℝ qq8 qq94 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq172)
   let qq174 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq172) qq94
   let qq175 := Cash.Proof.node qq96 qq161
   have qq176 := Cash.Proof.both _ _ _ _ _ _ _ qq173 (@Cash.Proof.aj ℝ qq8 qq96 qq161) (@Cash.Proof.aj ℝ qq8 qq174 qq175)
   let qq177 := Cash.Proof.pre (Nat.cast k) 1 (Cash.Proof.pre t 1 qq147)
   let qq178 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq177
   let qq179 := Cash.Proof.node qq174 qq175
   have qq180 := Cash.Proof.right1 _ _ _ _ _ qq176 (@Cash.Proof.aj ℝ qq8 qq178 qq179)
   have qq181 := @Cash.Proof.cLeaf ℝ qq8 qq177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq182 := @Cash.Proof.cLeaf ℝ qq8 qq172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq183 := @Cash.Proof.cLeaf ℝ qq8 qq78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq184 := Cash.Proof.both _ _ _ _ _ _ _ qq182 qq183 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   have qq185 := @Cash.Proof.cLeaf ℝ qq8 qq82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq186 := @Cash.Proof.cLeaf ℝ qq8 qq129 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have qq187 := @Cash.Proof.cLeaf ℝ qq8 qq113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let qq188 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq129
   let qq189 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq113
   have qq190 := @Cash.Proof.both ℝ _ qq130 qq132 qq188 qq189 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq186 qq187 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   have qq191 := Cash.Proof.both _ _ _ _ _ _ _ qq185 qq190 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   have qq192 := Cash.Proof.both _ _ _ _ _ _ _ qq184 qq191 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   let qq193 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq177
   let qq194 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq172
   let qq195 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq78
   let qq196 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq82
   have qq197 := @Cash.Proof.both ℝ _ qq178 qq179 qq193 (Cash.Proof.node (Cash.Proof.node qq194 qq195) (Cash.Proof.node qq196 (Cash.Proof.node qq188 qq189))) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq181 qq192
     (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   have qq198 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq171 qq167 qq180) qq197
   have qq199 := @Cash.Proof.left0 ℝ _ qq130 qq127 qq188 Cash.Proof.z qq127 qq186 (@Cash.Proof.azl ℝ qq8 qq127)
   have qq200 := @Cash.Proof.both ℝ _ qq131 qq132 qq188 qq189 qq127 Cash.Proof.z qq127 qq199 qq187 (@Cash.Proof.azr ℝ qq8 qq127)
   let qq201 := Cash.Proof.node qq196 qq127
   have qq202 := @Cash.Proof.right1 ℝ _ qq196 (Cash.Proof.node qq188 qq189) (Cash.Proof.node qq131 qq132) qq127 qq201 qq200 (@Cash.Proof.aj ℝ qq8 qq196 qq127)
   let qq203 := Cash.Proof.node qq134 qq195
   have qq204 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq8 qq134 qq195) (@Cash.Proof.aj ℝ qq8 qq194 qq203)
   let qq205 := Cash.Proof.node qq194 qq203
   have qq206 := Cash.Proof.both _ _ _ _ _ _ _ qq204 qq202 (@Cash.Proof.aj ℝ qq8 qq205 qq201)
   let qq207 := Cash.Proof.node qq205 qq201
   have qq208 := Cash.Proof.right1 _ _ _ _ _ qq206 (@Cash.Proof.aj ℝ qq8 qq193 qq207)
   have qq210 := @Cash.Proof.cLeaf ℝ qq8 qq76 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have qq211 := @Cash.Proof.right1 ℝ _ qq126 qq125 qq93 Cash.Proof.z qq126 qq210 (@Cash.Proof.azr ℝ qq8 qq126)
   have qq212 := @Cash.Proof.both ℝ _ qq93 qq94 qq134 qq195 qq126 Cash.Proof.z qq126 qq211 qq183 (@Cash.Proof.azr ℝ qq8 qq126)
   let qq213 := Cash.Proof.node qq194 qq126
   have qq214 := @Cash.Proof.right1 ℝ _ qq194 qq203 qq95 qq126 qq213 qq212 (@Cash.Proof.aj ℝ qq8 qq194 qq126)
   have qq215 := @Cash.Proof.cLeaf ℝ qq8 qq80 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have qq216 := Cash.Proof.both _ _ _ _ _ _ _ qq185 qq215 (@Cash.Proof.azl ℝ qq8 Cash.Proof.z)
   have qq217 := Cash.Proof.both _ _ _ _ _ _ _ qq214 qq216 (@Cash.Proof.azr ℝ qq8 qq213)
   have qq218 := @Cash.Proof.right1 ℝ _ qq193 qq207 (Cash.Proof.node qq95 qq97) qq213 (Cash.Proof.node qq193 qq213) qq217 (@Cash.Proof.aj ℝ qq8 qq193 qq213)
   have qq222 := fun (qq1 : ¬3 * s.g * (Nat.cast k - Nat.cast q) + qq6 ≤ reach * (Nat.cast k - Nat.cast q) + t * (-r s * (Nat.cast k / t) - u s * qq7 + u s * qq5 + ε)) => have qq209 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.normSub _ _ _ _ _ qq137 qq198 qq208) (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq219 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq99 qq209 qq218 :); have qq220 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ qq40 qq47) qq219 (@Cash.Proof.both ℝ _ qq178 _ qq193 qq213 _ qq194 qq194 qq181 (@Cash.Proof.right1 ℝ _ qq194 qq126 _ _ qq194 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ qq194))
     (@Cash.Proof.azl ℝ _ qq194)) :); have qq221 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq13 qq16 qq18) qq220 qq182 :); (Cash.Proof.hfalse qq221 :)
   exact Classical.byContradiction qq222)

lemma exp_gap : (exp (-s.r) * exp s.w)^2 = s.b.mu / s.u := by
  have hp := div_pos s.b.mu_pos s.hu
  rw [← exp_add, pow_two, ← exp_add, show -s.r + s.w + (-s.r + s.w) =
    log (s.b.mu / s.u) by unfold r; ring, exp_log hp]

lemma rms_value :
    (exp (-s.r) * (exp s.w + exp (s.w-s.g)))^2 ≤ s.b.mu/s.u + 3 * exp (-s.g) := by
  rw [sub_eq_add_neg, exp_add, ← mul_one_add, ← mul_assoc, mul_pow, s.exp_gap]
  have h : s.b.mu/s.u ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 let q3 := s.b.b⁻¹
                                 have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                 have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q4 (@Cash.Proof.azr ℝ _ _)
                                 have q6 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ q5 (hv s)
                                 let q8 := s.b.a⁻¹
                                 let q9 := q8⁻¹
                                 have q11 := fun (q7 : 0 < q9) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                   (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q7
                                 let q13 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                 have q14 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q14
                                 let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                 have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q15 (@Cash.Proof.azl ℝ q2 q16)
                                 have q19 := fun (q12 : q8 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 q12
                                 have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q8))
                                 have q22 := @Cash.Proof.cLeaf ℝ q2 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q23 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q4 (@Cash.Proof.azr ℝ _ _)) (hu s)
                                 have q25 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.ge q16) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q23 q22)
                                 have q26 := Or.resolve_right (Or.imp q11 q19 (And.left q20)) q25
                                 let q27 := Cash.Proof.pre q9 1 Cash.Proof.eps
                                 have q28 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                 have q32 := fun (q30 : q8 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q30
                                 have q34 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                 have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                 have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) (@Cash.Proof.normAtom ℝ q2 q9) q35
                                 let q37 := Cash.Proof.pre q8 1 q27
                                 have q38 := @Cash.Proof.cLeaf ℝ q2 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q36 q38) (@Cash.Proof.aj ℝ _ _ _)
                                 have q41 := fun (q33 : q8 * q9 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q33
                                 have q44 := fun (q42 : Cash.Proof.Holds Cash.Proof.Kind.eq q16) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ q16 _ _ q42 q23 q22)
                                 have q45 := Or.resolve_left (Or.imp q32 q41 (And.right (And.right q20))) q44
                                 have q46 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) q46
                                 have q48 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                 have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q8) q47 q48
                                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q28 rfl
                                 have q51 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q37) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 q27))
                                 have q52 := Cash.Proof.normMul _ _ _ _ _ q49 (@Cash.Proof.normAtom ℝ q2 q9) (Cash.Proof.mulL _ _ _ _ _ _ q35 q50 q51)
                                 have q53 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (Band.mu s.b) q8) q52
                                 have q54 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q54
                                 have q56 := Cash.Proof.normSub _ _ _ _ _ q53 q55 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                 have q60 := fun (q1 : ¬Band.mu s.b / u s ≤ 1) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (Cash.Proof.negLE _ _ _ q1) :); have q58 := (Cash.Proof.hadd _ _ _ _ _ q45 q57
                                   (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q54 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q37 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) :);
                                   have q59 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q26 q29) q58 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) :); (Cash.Proof.hfalse q59 :)
                                 exact Classical.byContradiction q60)
  have hg : exp (-s.g) ≤ 1 := exp_le_one_iff.mpr (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                      have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 10) q3
                                                      have q5 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                      have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.g) q4 q5
                                                      have q7 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q6 (hg s)
                                                      have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                                      have q9 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨10, 0, 0⟩) rfl) q8
                                                      have q10 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre s.g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 s.g) q10
                                                      have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q13 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps))
                                                      have q15 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre s.g 1 Cash.Proof.eps))
                                                      have q17 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                      have q20 := fun (q1 : ¬-s.g ≤ 0) => have q14 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q12 q13) (Cash.Proof.negLE _ _ _ q1) :);
                                                        have q16 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q9 q14 q15 :); have q19 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q7 q16 q18 :); (Cash.Proof.hfalse q19 :)
                                                      exact Classical.byContradiction q20))
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Band.mu s.b
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q4 := rexp (-s.g)
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (exp_pos (-s.g))
   let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q8 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q9 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q8
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   have q11 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q10
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q9 q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hg
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q15 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
   have q17 := Cash.Proof.mulR _ _ _ _ _ _ q14 q16 (@Cash.Proof.ajs ℝ _ _ _)
   let q18 := (u s)⁻¹
   have q19 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q18 1 Cash.Proof.eps)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q19) rfl
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 q18) q20
   have q22 := Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 (u s)) q21
   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q25 := Cash.Proof.mulR _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ _ _)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q27 := Cash.Proof.mulR _ _ _ _ _ _ q14 q26 (@Cash.Proof.ajs ℝ _ _ _)
   have q28 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q29 := Cash.Proof.pre q4 2 Cash.Proof.eps
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
   have q31 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q30
   let q32 := Cash.Proof.leaf ⟨2, 0, 0⟩ q7
   have q33 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q30) q32
   have q34 := Cash.Proof.mulL _ _ _ _ _ _ q25 q27 (Cash.Proof.both _ _ _ _ _ _ _ q31 q28 q33)
   have q35 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ _ _ (@Cash.Proof.normAdd ℝ _ _ q4 _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normAtom ℝ q5 q4) (@Cash.Proof.aj ℝ _ _ _))) q34
   have q36 := Cash.Proof.preL q18 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q29)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q36) (@Eq.refl Bool true)
   let q38 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q38) (@Eq.refl Bool true)
   let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q41 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 q29)
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q43 := Cash.Proof.mulR _ _ _ _ _ _ q39 q37 (@Cash.Proof.ajs ℝ q5 q40 q42)
   have q44 := Cash.Proof.preL q18 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q7)
   have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q44) (@Eq.refl Bool true)
   let q46 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 q7)
   let q47 := Cash.Proof.leaf ⟨2, 0, 0⟩ q46
   have q48 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q42 q40) q47
   have q49 := Cash.Proof.normMul _ _ _ _ _ q22 q35 (Cash.Proof.mulR _ _ _ _ _ _ q43 q45 q48)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 3) (@Cash.Proof.normAtom ℝ q5 q4) q50
   have q52 := @Cash.Proof.aj ℝ q5 q40 (Cash.Proof.leaf ⟨3, 0, 0⟩ q7)
   have q53 := @Cash.Proof.cLeaf ℝ q5 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   let q55 := Cash.Proof.leaf ⟨0, 3, 0⟩ q7
   have q56 := @Cash.Proof.both ℝ _ q40 (Cash.Proof.leaf ⟨3, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q57 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q22 q51 q52) q56
   have q58 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) q55 q40 Cash.Proof.z q55 q53 (@Cash.Proof.azl ℝ q5 q55)
   have q59 := Cash.Proof.left1 _ _ _ _ _ q58 (@Cash.Proof.aj ℝ q5 q42 q55)
   have q60 := @Cash.Proof.aj ℝ q5 q47 (Cash.Proof.node q42 q55)
   have q61 := Cash.Proof.normSub _ _ _ _ _ q49 q57 (Cash.Proof.left1 _ _ _ _ _ q59 q60)
   have q63 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) (@Eq.refl Bool true)
   have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q5 q41) (@Eq.refl Bool true)
   have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   let q66 := Cash.Proof.leaf ⟨1, 0, 1⟩ q41
   let q67 := Cash.Proof.leaf ⟨0, 3, 1⟩ q7
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ q5 q66 q67)
   let q69 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
   have q70 := @Cash.Proof.aj ℝ q5 q69 (Cash.Proof.node q66 q67)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q46) (@Eq.refl Bool true)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q5 q41) (@Eq.refl Bool true)
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q75 := @Cash.Proof.mulR ℝ _ q66 q67 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q66 q67 (Cash.Proof.node q66 q67) q73 q74 (@Cash.Proof.aj ℝ q5 q66 q67)
   have q76 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q18 _ _ _ 1 q15)
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q76 (@Eq.refl Bool true)
   have q78 := Cash.Proof.preB q4 _ _ _ 1 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
   have q79 := Cash.Proof.preR q2 _ _ _ 1 (Cash.Proof.preR q18 _ _ _ 1 q78)
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q79 (@Eq.refl Bool true)
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) q15 rfl
   have q82 := Cash.Proof.mulR _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ _ _ _)
   let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   let q84 := Cash.Proof.pre q2 1 (Cash.Proof.pre q18 1 (Cash.Proof.pre q4 3 Cash.Proof.eps))
   let q85 := Cash.Proof.leaf ⟨0, 1, 1⟩ q84
   let q86 := Cash.Proof.leaf ⟨3, 0, 1⟩ q29
   have q87 := @Cash.Proof.ajs ℝ q5 q83 (Cash.Proof.node q85 q86)
   let q88 := Cash.Proof.node q69 q86
   have q89 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q69 q86) (@Cash.Proof.aj ℝ q5 q85 q88)
   have q90 := @Cash.Proof.aLeaf ℝ q5 q41 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
   let q91 := Cash.Proof.leaf ⟨0, 1, 1⟩ q41
   have q92 := Cash.Proof.left0 _ _ _ _ _ q90 (@Cash.Proof.aj ℝ q5 q91 q67)
   have q93 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q85 q88) (Cash.Proof.node q91 q67)
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q72 q75 q70) (Cash.Proof.mulR _ _ _ _ _ _ q77 q82 q87) (Cash.Proof.both _ _ _ _ _ _ _ q89 q92 q93)
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) (@Eq.refl Bool true)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q46) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
   let q99 := Cash.Proof.leaf ⟨3, 0, 0⟩ q29
   have q100 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ q5 q47 q99)
   let q101 := Cash.Proof.leaf ⟨0, 1, 0⟩ q84
   let q102 := Cash.Proof.node q47 q99
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q96 q100 (@Cash.Proof.aj ℝ q5 q101 q102)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q106 := @Cash.Proof.mulL ℝ _ q91 q67 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q83 q55 (Cash.Proof.node q83 q55) q104 q105 (@Cash.Proof.aj ℝ q5 q83 q55)
   have q107 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q101 q102) (Cash.Proof.node q83 q55)
   have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (@Cash.Proof.normNeg ℝ _ _ q40 _ q22 q53) (@Cash.Proof.aj ℝ _ _ _)) h
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q7) rfl
   have q111 := Cash.Proof.hmul _ _ _ _ _ q6 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q110
   have q112 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q6 q26) q111 (@Cash.Proof.aj ℝ q5 q30 q32)
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q29) rfl
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q7) rfl
   have q115 := Cash.Proof.mulR _ _ _ _ _ _ q113 q114 (@Cash.Proof.aj ℝ q5 q30 q32)
   have q116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q36) rfl
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q44) rfl
   let q118 := Cash.Proof.leaf ⟨0, 2, 0⟩ q46
   have q119 := Cash.Proof.mulR _ _ _ _ _ _ q116 q117 (@Cash.Proof.ajs ℝ q5 q83 q118)
   have q120 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q118 q30) (Cash.Proof.node q83 q32)
   have q121 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q30 q118) (@Cash.Proof.ajs ℝ q5 q32 q83) q120
   have q122 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q109 q112 (Cash.Proof.mulL _ _ _ _ _ _ q115 q119 q121)
   have q123 := @Cash.Proof.cLeaf ℝ q5 q46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q124 := @Cash.Proof.aLeaf ℝ q5 q29 (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) rfl
   let q125 := Cash.Proof.leaf ⟨4, 0, 0⟩ q29
   have q126 := Cash.Proof.both _ _ _ _ _ _ _ q123 q124 (@Cash.Proof.azl ℝ q5 q125)
   have q127 := Cash.Proof.left1 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q5 q101 q125)
   have q128 := @Cash.Proof.aLeaf ℝ q5 q41 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
   have q129 := @Cash.Proof.aLeaf ℝ q5 q7 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q130 := Cash.Proof.leaf ⟨0, 2, 0⟩ q41
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q128 q129 (@Cash.Proof.aj ℝ q5 q130 q10)
   have q132 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q101 q125) (Cash.Proof.node q130 q10)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q76 rfl
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q79 rfl
   have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 1⟩) (⟨0, 3, 1⟩) q15 rfl
   let q137 := Cash.Proof.leaf ⟨1, 0, 1⟩ q84
   let q138 := Cash.Proof.leaf ⟨0, 3, 1⟩ q29
   have q139 := Cash.Proof.mulR _ _ _ _ _ _ q135 q136 (@Cash.Proof.aj ℝ q5 q137 q138)
   have q140 := @Cash.Proof.ajs ℝ q5 q42 (Cash.Proof.node q137 q138)
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q41) rfl
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q84) rfl
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 1⟩) (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsR ℝ q5 q29) rfl
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
   let q146 := Cash.Proof.leaf ⟨0, 3, 0⟩ q29
   have q147 := Cash.Proof.mulL _ _ _ _ _ _ q143 q144 (@Cash.Proof.aj ℝ q5 q145 q146)
   have q148 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q145 q146) (Cash.Proof.leaf ⟨2, 0, 0⟩ q41)
   have q150 := @Cash.Proof.cLeaf ℝ q5 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q151 := @Cash.Proof.aLeaf ℝ q5 q29 (⟨4, 0, 0⟩) (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) rfl
   have q152 := @Cash.Proof.both ℝ _ q101 q125 q145 q146 Cash.Proof.z q30 q30 q150 q151 (@Cash.Proof.azl ℝ q5 q30)
   have q153 := @Cash.Proof.cLeaf ℝ q5 q41 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q154 := @Cash.Proof.left0 ℝ _ q130 q10 (Cash.Proof.leaf ⟨2, 0, 0⟩ q41) Cash.Proof.z q10 q153 (@Cash.Proof.azl ℝ q5 q10)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q152 q154 (@Cash.Proof.aj ℝ q5 q30 q10)
   have q158 := fun (q1 : ¬q2 / u s * (1 + rexp (-s.g)) ^ 2 ≤ q2 / u s + 3 * q4) => have q62 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q61 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q71 := (Cash.Proof.hmul _ _ _ _ _ q62
     (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q63 q68 q70) :); have q95 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q13 q71 q94 :); have q108 := (Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q95
     (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q103 q106 q107) :); have q133 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q108 q122 (Cash.Proof.both _ _ _ _ _ _ _ q127 q131 q132) :);
     have q141 := (Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q6 q71 (Cash.Proof.mulR _ _ _ _ _ _ q134 q139 q140) :); have q149 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q141 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl)
     (Cash.Proof.mulL _ _ _ _ _ _ q147 q142 q148) :); have q156 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q133 q149 q155 :); have q157 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.hmul _ _ _ _ _ q6 q13 q17) q156 (@Cash.Proof.both ℝ _ _ _ q30 q10 _ _ _ (@Cash.Proof.cLeaf ℝ _ q29 _ _ (@Eq.refl Bool true)) q8 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q157 :)
   exact Classical.byContradiction q158)

variable {L : Type} [Fintype L]

lemma sum_cost {z : L → ℂ} (hr : RMS z (exp s.w + exp (s.w-s.g))) :
    ∑ l, (‖s.scale (z l)‖^2 + exp (-s.g)) ≤
      Fintype.card L * (s.b.mu/s.u + 4 * exp (-s.g)) := by
  simp_rw [scale_norm, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := rexp (-r s)
   let q3 := ∑ i, ‖z i‖ ^ 2
   let q4 := rexp (-s.g)
   let q5 : ℝ := Nat.cast (Fintype.card L)
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Rules.natNonneg ℝ q7 (Fintype.card L))
   have q9 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps)
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Band.mu s.b) _ _ _ 1 q9) rfl
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Band.mu s.b)) (@Cash.Proof.normAtom ℝ q7 ((u s)⁻¹)) q10
   have q12 := Eq.trans (@Cash.Rules.div_rule ℝ q7 (Band.mu s.b) (u s)) q11
   let q13 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q14 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q13) rfl
   have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 3) (@Cash.Proof.normAtom ℝ q7 q4) q14
   let q16 := Cash.Proof.pre (Band.mu s.b) 1 (Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps)
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q18 := @Cash.Proof.aj ℝ q7 q17 (Cash.Proof.leaf ⟨3, 0, 0⟩ q13)
   let q19 := rexp s.w
   let q20 := Cash.Proof.pre q19 1 Cash.Proof.eps
   have q21 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q20)
   have q22 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
   let q23 := rexp (s.w - s.g)
   let q24 := Cash.Proof.pre q23 1 Cash.Proof.eps
   have q25 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q24)
   have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
   have q27 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q20)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q24))
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q22 q26 q27)
   have q29 := Cash.Proof.preB q19 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q29) rfl
   have q31 := Cash.Proof.preL q19 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q24)
   let q32 := Cash.Proof.pre q19 1 q24
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q20 q24 q32 1 1 q31) (@Eq.refl Bool true)
   let q34 := Cash.Proof.pre q19 2 Cash.Proof.eps
   let q35 := Cash.Proof.pre q2 2 q34
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q37 := Cash.Proof.pre q2 2 q32
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   have q39 := Cash.Proof.mulR _ _ _ _ _ _ q30 q33 (@Cash.Proof.ajs ℝ q7 q36 q38)
   have q40 := @Cash.Proof.preR ℝ _ q19 q24 Cash.Proof.eps q24 1 (@Cash.Proof.epsR ℝ q7 q24)
   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ q2 q24 q20 q32 1 1 q40) (@Eq.refl Bool true)
   have q42 := Cash.Proof.preB q23 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preB q2 _ _ _ 1 1 q42) (@Eq.refl Bool true)
   let q44 := Cash.Proof.pre q23 2 Cash.Proof.eps
   let q45 := Cash.Proof.pre q2 2 q44
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q47 := Cash.Proof.mulR _ _ _ _ _ _ q41 q43 (@Cash.Proof.aj ℝ q7 q38 q46)
   have q48 := @Cash.Proof.aLeaf ℝ q7 q37 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q49 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q37) (Cash.Proof.node q36 q46)
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q7 q36 q46) q49
   have q51 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q28) (Cash.Proof.mulL _ _ _ _ _ _ q39 q47 q50)
   have q52 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q53 := @Cash.Proof.cLeaf ℝ q7 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q54 := @Cash.Proof.cLeaf ℝ q7 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.both ℝ _ q36 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q45) Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q57 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q12 q15 q18) (Cash.Proof.normNeg _ _ _ q51 q56) (@Cash.Proof.ajs ℝ _ _ _)
   have q58 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 (rms_value s)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q37) (@Eq.refl Bool true)
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q35) (@Eq.refl Bool true)
   have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q45) (@Eq.refl Bool true)
   let q62 := Cash.Proof.leaf ⟨0, 1, 1⟩ q35
   let q63 := Cash.Proof.leaf ⟨0, 1, 1⟩ q45
   have q64 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj ℝ q7 q62 q63)
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   let q66 := Cash.Proof.node q62 q63
   have q67 := Cash.Proof.mulL _ _ _ _ _ _ q59 q64 (@Cash.Proof.aj ℝ q7 q65 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q16) (@Eq.refl Bool true)
   have q69 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
   let q70 := Cash.Proof.leaf ⟨1, 0, 1⟩ q16
   let q71 := Cash.Proof.leaf ⟨3, 0, 1⟩ q13
   have q72 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ q7 q70 q71)
   have q73 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q65 q66) (Cash.Proof.node q70 q71)
   have q74 := Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q67 q72 q73)
   have q75 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q35 q35 1 (@Cash.Proof.epsL ℝ q7 q35)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q75 (@Eq.refl Bool true)
   have q77 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q45 q45 1 (@Cash.Proof.epsL ℝ q7 q45)
   have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) q77 (@Eq.refl Bool true)
   let q79 := Cash.Proof.pre q5 1 q35
   let q80 := Cash.Proof.leaf ⟨0, 1, 1⟩ q79
   let q81 := Cash.Proof.pre q5 1 q45
   let q82 := Cash.Proof.leaf ⟨0, 1, 1⟩ q81
   have q83 := Cash.Proof.mulR _ _ _ _ _ _ q76 q78 (@Cash.Proof.ajs ℝ q7 q80 q82)
   have q84 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q37 q37 1 (@Cash.Proof.epsL ℝ q7 q37)
   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q84 (@Eq.refl Bool true)
   let q86 := Cash.Proof.pre q5 1 q37
   let q87 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
   let q88 := Cash.Proof.node q82 q80
   have q89 := Cash.Proof.mulR _ _ _ _ _ _ q85 q83 (@Cash.Proof.ajs ℝ q7 q87 q88)
   have q90 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q16 q16 1 (@Cash.Proof.epsL ℝ q7 q16)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q90 (@Eq.refl Bool true)
   have q92 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q13)
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q92 rfl
   let q94 := Cash.Proof.pre q5 1 q16
   let q95 := Cash.Proof.leaf ⟨1, 0, 1⟩ q94
   let q96 := Cash.Proof.pre q5 1 q13
   let q97 := Cash.Proof.leaf ⟨3, 0, 1⟩ q96
   have q98 := Cash.Proof.mulR _ _ _ _ _ _ q91 q93 (@Cash.Proof.aj ℝ q7 q95 q97)
   have q99 := Cash.Proof.mulR _ _ _ _ _ _ q89 q98 (@Cash.Proof.ajs ℝ _ _ _)
   have q100 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q8 q74 q99
   have q101 := Cash.Proof.preB q2 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
   have q103 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ q2 _ (@Cash.Proof.normAtom ℝ q7 q2)) q102
   let q104 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q105 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q104)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 (@Eq.refl Bool true)
   have q107 := Cash.Proof.normMul _ _ _ _ _ q103 (@Cash.Proof.normAtom ℝ q7 q3) q106
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q92 rfl
   let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q96
   have q110 := @Cash.Proof.normMul ℝ _ q5 q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) q109 (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q4) q108
   let q111 := Cash.Proof.pre q2 2 q104
   let q112 := Cash.Proof.leaf ⟨1, 0, 0⟩ q111
   have q113 := Cash.Proof.normAdd _ _ _ _ _ q107 q110 (@Cash.Proof.ajs ℝ q7 q112 q109)
   have q114 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q13) rfl
   have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 q4) q114
   have q116 := @Cash.Proof.aj ℝ q7 q17 (Cash.Proof.leaf ⟨4, 0, 0⟩ q13)
   have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q92 rfl
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   let q120 := Cash.Proof.leaf ⟨4, 0, 0⟩ q96
   have q121 := Cash.Proof.mulR _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ q7 q119 q120)
   have q122 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (Cash.Proof.normAdd _ _ _ _ _ q12 q115 q116) q121
   have q123 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := @Cash.Proof.cLeaf ℝ q7 q96 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
   let q125 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   have q126 := @Cash.Proof.both ℝ _ q119 q120 q125 (Cash.Proof.leaf ⟨0, 4, 0⟩ q96) Cash.Proof.z Cash.Proof.z Cash.Proof.z q123 q124 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q127 := @Cash.Proof.aLeaf ℝ q7 q96 (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 3, 0⟩) rfl
   let q128 := Cash.Proof.leaf ⟨0, 3, 0⟩ q96
   have q129 := Cash.Proof.right1 _ _ _ _ _ q127 (@Cash.Proof.aj ℝ q7 q125 q128)
   have q130 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q125 q128) q112
   have q131 := Cash.Proof.normSub _ _ _ _ _ q113 (Cash.Proof.normNeg _ _ _ q122 q126) (Cash.Proof.left0 _ _ _ _ _ q129 q130)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q111) (@Eq.refl Bool true)
   have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q94) (@Eq.refl Bool true)
   have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨1, 0, 1⟩) (⟨0, 3, 1⟩) (@Cash.Proof.epsR ℝ q7 q96) (@Eq.refl Bool true)
   let q136 := Cash.Proof.leaf ⟨0, 1, 1⟩ q94
   let q137 := Cash.Proof.leaf ⟨0, 3, 1⟩ q96
   have q138 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ q7 q136 q137)
   have q139 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q136 q137) (Cash.Proof.leaf ⟨1, 0, 1⟩ q111)
   have q141 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (exp_pos (-r s))
   have q142 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q19) (@Cash.Proof.normAtom ℝ q7 q23) (@Cash.Proof.aj ℝ _ _ _)
   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
   let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   let q146 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
   have q147 := Cash.Proof.mulR _ _ _ _ _ _ q143 q144 (@Cash.Proof.ajs ℝ q7 q145 q146)
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
   have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 rfl
   let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q151 := Cash.Proof.mulR _ _ _ _ _ _ q148 q149 (@Cash.Proof.aj ℝ q7 q146 q150)
   have q152 := @Cash.Proof.aLeaf ℝ q7 q32 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q153 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q32) (Cash.Proof.node q145 q150)
   have q154 := Cash.Proof.both _ _ _ _ _ _ _ q152 (@Cash.Proof.aj ℝ q7 q145 q150) q153
   have q155 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q142) (Cash.Proof.mulL _ _ _ _ _ _ q147 q151 q154)
   have q156 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q34)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 rfl
   have q158 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q44 q44 1 (@Cash.Proof.epsL ℝ q7 q44)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 (@Eq.refl Bool true)
   let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 q34)
   let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 q44)
   have q162 := Cash.Proof.mulR _ _ _ _ _ _ q157 q159 (@Cash.Proof.ajs ℝ q7 q160 q161)
   have q163 := @Cash.Proof.preL ℝ _ q5 Cash.Proof.eps q32 q32 1 (@Cash.Proof.epsL ℝ q7 q32)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q163 (@Eq.refl Bool true)
   let q165 := Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre q5 1 q32)
   let q166 := Cash.Proof.node q161 q160
   have q167 := Cash.Proof.mulR _ _ _ _ _ _ q164 q162 (@Cash.Proof.ajs ℝ q7 q165 q166)
   have q168 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q155 q167
   have q169 := @Cash.Proof.cLeaf ℝ q7 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q170 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
   have q171 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q104) q170 (@Cash.Proof.normAtom ℝ q7 q3) q169
   have q172 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q166 q165) q170
   have q173 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q168 q171 q172) (@RMS.bound L _ _ _ z _ hr)
   have q174 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q44)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q174) (@Eq.refl Bool true)
   have q176 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q34)
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q176) (@Eq.refl Bool true)
   let q178 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
   let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   have q180 := Cash.Proof.mulR _ _ _ _ _ _ q175 q177 (@Cash.Proof.aj ℝ q7 q178 q179)
   have q181 := Cash.Proof.preL q2 _ _ _ 2 (@Cash.Proof.epsL ℝ q7 q32)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q181) (@Eq.refl Bool true)
   let q183 := Cash.Proof.node q178 q179
   let q184 := Cash.Proof.leaf ⟨2, 0, 0⟩ q86
   have q185 := Cash.Proof.mulR _ _ _ _ _ _ q180 q182 (@Cash.Proof.aj ℝ q7 q183 q184)
   have q186 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 rfl
   have q187 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q183 q184) (Cash.Proof.leaf ⟨0, 1, 0⟩ q111)
   have q188 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q141 q141 q102) q173 (Cash.Proof.mulR _ _ _ _ _ _ q185 q186 q187)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q86) (@Eq.refl Bool true)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q81) (@Eq.refl Bool true)
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q79) (@Eq.refl Bool true)
   let q192 := Cash.Proof.leaf ⟨1, 0, 1⟩ q81
   let q193 := Cash.Proof.leaf ⟨1, 0, 1⟩ q79
   have q194 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ q7 q192 q193)
   let q195 := Cash.Proof.node q192 q193
   let q196 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
   have q197 := Cash.Proof.mulL _ _ _ _ _ _ q194 q189 (@Cash.Proof.aj ℝ q7 q195 q196)
   have q198 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q111) rfl
   have q199 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q195 q196) (Cash.Proof.leaf ⟨0, 1, 1⟩ q111)
   have q200 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q188 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q197 q198 q199)
   have q202 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q203 := @Cash.Proof.cLeaf ℝ q7 q96 (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
   have q204 := @Cash.Proof.both ℝ _ q95 q97 q136 q137 Cash.Proof.z Cash.Proof.z Cash.Proof.z q202 q203 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q205 := @Cash.Proof.cLeaf ℝ q7 q81 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q206 := @Cash.Proof.cLeaf ℝ q7 q79 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q207 := @Cash.Proof.both ℝ _ q82 q80 q192 q193 Cash.Proof.z Cash.Proof.z Cash.Proof.z q205 q206 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q208 := @Cash.Proof.cLeaf ℝ q7 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q209 := @Cash.Proof.both ℝ _ q88 q87 q195 q196 Cash.Proof.z Cash.Proof.z Cash.Proof.z q207 q208 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q210 := @Cash.Proof.both ℝ _ (Cash.Proof.node q95 q97) (Cash.Proof.node q88 q87) (Cash.Proof.node q136 q137) (Cash.Proof.node q195 q196) Cash.Proof.z Cash.Proof.z Cash.Proof.z q204 q209 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q212 := fun (q1 : ¬q2 ^ 2 * q3 + Nat.cast (Fintype.card L) * q4 ≤ q5 * (Band.mu s.b / u s + 4 * q4)) => have q132 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q131 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q140 := (Cash.Proof.hmul _ _ _ _ _ q132 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q138 q133 q139) :); have q201 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q140 q200
     (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q111 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q211 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q100 q201 q210 :); (Cash.Proof.hfalse q211 :)
   exact Classical.byContradiction q212)

lemma factor_core (ht : 0 < t) {z : L → ℂ} (hr : RMS z (exp s.w + exp (s.w-s.g)))
    (hz : ∀ l, ‖z l‖ ≤ 2 * exp (s.w+s.g)) (p q : L → ℕ) :
    ∏ l, ‖s.Core t (z l) (p l) (q l)‖ ≤ exp (t * (Fintype.card L * s.theta)) := by
  unfold Core
  refine (Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) (fun l _ ↦
    core_bound (mul_pos ht s.hu) s.hg (s.scale_small (hz l)) (p l) (q l))).trans ?_
  rw [← exp_sum, ← Finset.sum_div, ← Finset.mul_sum, exp_le_exp]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.sum_cost hr) (mul_pos ht s.hu).le) (by simp)).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1
   let qq2 : ℝ := Nat.cast (Fintype.card L)
   let qq3 := Band.mu s.b
   have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
   have qq8 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have qq9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 t) qq7 qq8
   have qq10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq9 ht
   have qq11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ qq6 (Fintype.card L))
   have qq12 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
   have qq13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq12) rfl
   let qq14 := Cash.Proof.pre (u s) 1 Cash.Proof.eps
   have qq15 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14)
   have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (u s)) qq7 qq15
   have qq17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq16 (hu s)
   have qq18 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq7 (@Cash.Proof.azr ℝ _ _)) (exp_pos (-s.g))
   let qq19 := Cash.Proof.pre (rexp (-s.g)) 1 Cash.Proof.eps
   have qq20 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq19)
   have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq20 rfl
   let qq22 := Cash.Proof.pre (u s) 1 qq19
   have qq23 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq22)
   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq23) (@Eq.refl Bool true)
   have qq25 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq10 qq11 qq13) (Cash.Proof.hmul _ _ _ _ _ qq17 qq18 qq21) qq24
   have qq26 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq14)
   have qq27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq26 rfl
   have qq28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 t) (@Cash.Proof.normAtom ℝ qq6 (u s)) qq27
   let qq29 := Cash.Proof.pre (u s)⁻¹ 1 Cash.Proof.eps
   have qq30 := Cash.Proof.preL qq3 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq29)
   have qq31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
   have qq32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normAtom ℝ qq6 ((u s)⁻¹)) qq31
   have qq33 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 qq3 (u s)) qq32
   have qq34 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq19) rfl
   have qq35 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 4) (@Cash.Proof.normAtom ℝ qq6 (rexp (-s.g))) qq34
   let qq36 := Cash.Proof.pre qq3 1 qq29
   have qq37 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq36) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq19)
   have qq38 := @Cash.Proof.preL ℝ _ qq2 Cash.Proof.eps qq36 qq36 1 (@Cash.Proof.epsL ℝ qq6 qq36)
   have qq39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq38 (@Eq.refl Bool true)
   have qq40 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq19)
   have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) qq40 rfl
   have qq42 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 qq36)) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre qq2 1 qq19))
   have qq43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) (Cash.Proof.normAdd _ _ _ _ _ qq33 qq35 qq37) (Cash.Proof.mulR _ _ _ _ _ _ qq39 qq41 qq42)
   have qq44 := Cash.Proof.preL (u s) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq29)
   have qq45 := Cash.Proof.preR qq2 _ _ _ 1 (Cash.Proof.preR qq3 _ _ _ 1 qq44)
   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 qq45) rfl
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.preL ℝ _ t qq14 _ _ 1 (@Cash.Proof.preR ℝ _ qq2 qq14 qq19 qq22 1 qq20)) rfl
   let qq48 := Cash.Proof.pre (u s) 1 qq29
   let qq49 := Cash.Proof.pre t 1 (Cash.Proof.pre qq2 1 (Cash.Proof.pre qq3 1 qq48))
   let qq50 := Cash.Proof.pre qq2 1 qq22
   let qq51 := Cash.Proof.pre t 1 qq50
   have qq52 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) (Cash.Proof.leaf ⟨4, 0, 0⟩ qq51)
   have qq53 := Cash.Proof.normMul _ _ _ _ _ qq28 qq43 (Cash.Proof.mulR _ _ _ _ _ _ qq46 qq47 qq52)
   have qq54 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
   have qq55 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq54
   have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq49) (@Eq.refl Bool true)
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq51) (@Eq.refl Bool true)
   let qq58 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq49
   have qq59 := @Cash.Proof.aj ℝ qq6 qq58 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq51)
   have qq60 := Cash.Proof.normMul _ _ _ _ _ qq53 qq55 (Cash.Proof.mulL _ _ _ _ _ _ qq56 qq57 qq59)
   let qq61 := Cash.Proof.pre qq3 1 Cash.Proof.eps
   have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq61) rfl
   have qq63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq55 qq62
   have qq64 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq14) rfl
   have qq65 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 3) (@Cash.Proof.normAtom ℝ qq6 (u s)) qq64
   have qq66 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) qq20 rfl
   have qq67 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have qq68 := @Cash.Proof.normMul ℝ _ (3 * u s) (rexp (-s.g)) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq22) qq65 (@Cash.Proof.normAtom ℝ qq6 (rexp (-s.g))) qq66
   have qq69 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq61) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq22)
   have qq70 := Cash.Proof.normAdd _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq6 qq3 2) qq63) qq68 qq69
   have qq71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) qq23 rfl
   have qq72 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq61)
   have qq73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq72 rfl
   let qq74 := Cash.Proof.pre qq2 1 qq61
   have qq75 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ qq74) (Cash.Proof.leaf ⟨3, 0, 0⟩ qq50)
   have qq76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq2) qq70 (Cash.Proof.mulR _ _ _ _ _ _ qq73 qq71 qq75)
   have qq77 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps qq50 qq50 1 (@Cash.Proof.epsL ℝ qq6 qq50)
   have qq78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) qq77 (@Eq.refl Bool true)
   have qq79 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps qq74 qq74 1 (@Cash.Proof.epsL ℝ qq6 qq74)
   have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq79 (@Eq.refl Bool true)
   let qq81 := Cash.Proof.pre t 1 qq74
   let qq82 := Cash.Proof.leaf ⟨1, 0, 1⟩ qq81
   have qq83 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq51) qq82
   have qq84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 t) qq76 (Cash.Proof.mulR _ _ _ _ _ _ qq78 qq80 qq83)
   have qq85 := @Cash.Proof.cLeaf ℝ qq6 qq81 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have qq86 := @Cash.Proof.cLeaf ℝ qq6 qq51 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   let qq87 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq81
   have qq88 := @Cash.Proof.both ℝ _ qq82 (Cash.Proof.leaf ⟨3, 0, 0⟩ qq51) qq87 (Cash.Proof.leaf ⟨0, 3, 0⟩ qq51) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq85 qq86 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
   have qq89 := Cash.Proof.normNeg (t * (qq2 * theta s)) _ _ qq84 qq88
   have qq90 := @Cash.Proof.aLeaf ℝ qq6 qq51 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq91 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq51
   have qq92 := Cash.Proof.right1 _ _ _ _ _ qq90 (@Cash.Proof.aj ℝ qq6 qq87 qq91)
   have qq93 := @Cash.Proof.aj ℝ qq6 qq58 (Cash.Proof.node qq87 qq91)
   have qq94 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) qq60) qq89 (Cash.Proof.left1 _ _ _ _ _ qq92 qq93)
   have qq97 := @Cash.Proof.cLeaf ℝ qq6 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq98 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (u s)) qq97
   have qq99 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)
   have qq100 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq98 qq99
   have qq102 := fun (qq96 : u s = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq100 qq96
   have qq104 := @Cash.Proof.cLeaf ℝ qq6 qq48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq44 rfl
   have qq106 := @Cash.Proof.normMul ℝ _ (u s) ((u s)⁻¹) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq29) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq48) (@Cash.Proof.normAtom ℝ qq6 (u s)) (@Cash.Proof.normAtom ℝ qq6 ((u s)⁻¹)) qq105
   have qq107 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq48)
   have qq108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.normNeg _ _ _ qq106 qq104) qq107
   have qq110 := fun (qq103 : u s * (u s)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq108 qq103
   have qq111 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 (u s)))
   have qq113 := @Cash.Proof.cLeaf ℝ qq6 qq14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq115 := fun (qq112 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ qq14)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ qq112 qq17 qq113)
   have qq116 := Or.resolve_left (Or.imp qq102 qq110 (And.right (And.right qq111))) qq115
   have qq117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq81) (@Eq.refl Bool true)
   have qq118 := @Cash.Proof.preR ℝ _ qq3 qq48 Cash.Proof.eps qq48 1 (@Cash.Proof.epsR ℝ qq6 qq48)
   have qq119 := @Cash.Proof.preR ℝ _ qq2 qq48 qq61 (Cash.Proof.pre qq3 1 qq48) 1 qq118
   have qq120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR t _ _ _ 1 qq119) rfl
   have qq121 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq81) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49)
   have qq122 := Cash.Proof.heqMul _ _ _ qq116 (Cash.Proof.mulL _ _ _ _ _ _ qq117 qq120 qq121)
   have qq123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq49) rfl
   have qq124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq81) (@Eq.refl Bool true)
   have qq125 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq49) qq82
   have qq126 := Cash.Proof.heqMul _ _ _ qq122 (Cash.Proof.mulL _ _ _ _ _ _ qq123 qq124 qq125)
   have qq128 := @Cash.Proof.cLeaf ℝ qq6 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq130 := fun (qq1 : ¬t * u s * (qq2 * (qq3 / u s + 4 * rexp (-s.g))) / 2 ≤ t * (qq2 * theta s)) => have qq95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq94 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
     have qq127 := (Cash.Proof.hadd _ _ _ _ _ qq95 qq126 (@Cash.Proof.both ℝ _ qq58 _ _ qq82 _ qq91 qq91 (@Cash.Proof.cLeaf ℝ _ qq49 _ _ (@Eq.refl Bool true)) (@Cash.Proof.left0 ℝ _ qq87 qq91 qq82 _ qq91 (@Cash.Proof.cLeaf ℝ _ qq81 _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ qq91)) (@Cash.Proof.azl ℝ _ qq91)) :); have qq129 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq25 qq127 qq128 :); (Cash.Proof.hfalse qq129 :)
   exact Classical.byContradiction qq130)

end Scan

end OAI.NumberTheory.RankCircuits.GScan
