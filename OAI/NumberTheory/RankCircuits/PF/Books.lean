-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Listings

/-!
# Value of a listing after the reservoir game
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

open Filter Topology
variable {S : Scene} {K : Type} [Field K]


open scoped Classical

lemma height_line {D V : Type} {P : Market V D} (a : Air K) (k : Temp P) (x y) :
    a.height k (line K x y) = 0 := by
  rw [line,map_smul,Air.height_pack]
  have e : (⨆ i, (a.session k).v ((a.σ ∘ wire Bool K) i)) = 1 := by
    apply le_antisymm
    · refine ciSup_le (fun i => ?_)
      simp only [Function.comp_apply,wire]
      split <;> simp
    · apply le_trans _ (le_ciSup (Set.finite_range _).bddAbove (true,true))
      simp [wire]
  rw [Session.ht,e,Real.log_one,smul_zero]

lemma wire_height (C : Chart S) (a : Air K) (k : Temp C.P) (μ : Toss C.Move) (r) :
    a.height k ((C.reservoir K r).stock μ) = 0 := by
  simp only [Chart.reservoir,Game.stock,Toss.linear]
  refine Eq.trans (μ.avg_congr ?_) (μ.const _)
  intro m _
  cases m <;> simp [Chart.wires,Chart.base,Chart.lineV,height_line]

lemma wire_bound (K : Type) [Field K] (C : Chart S) :
    ∃ B, 0 ≤ B ∧ ∀ r μ, bulk ((C.reservoir K r).stock μ) ≤ B := by
  obtain ⟨b,h⟩ := (Set.finite_range (fun m => bulk (C.wires K m))).bddAbove
  refine ⟨|b|,abs_nonneg _,fun r μ => ?_⟩
  rw [Game.stock,Toss.linear]
  exact μ.le (fun i => (h (Set.mem_range_self i)).trans (le_abs_self _))


variable [NumberField K]

inductive Valid : Air K → ℝ → Prop
  | base : Valid (cold K) 0
  | place (w : Place K) {c} (hc : 0 < c) : Valid (warm w) c

lemma Valid.nn {a : Air K} {c} (h : Valid a c) : 0 ≤ c := by cases h; rfl; positivity
lemma Valid.mode {a : Air K} {c} (h : Valid a c) : Mode a.σ a.v a.na c := by
  cases h with
  | base => exact Mode.cold (arch0 K)
  | place w hc =>
    cases w with
    | arch σ => exact Mode.arch σ _ hc
    | fin e => exact Mode.fin e.2 _ hc

variable (C : Chart S)

lemma solo_compare {a : Air K} {c} (hv : Valid a c) :
    ∃ D, ∀ᶠ n in atTop, ∀ μ,
      |(C.reservoir K (η n)).solo a (phase C c n) μ -
        (C.reservoir K (η n)).solo (cold K) C.P.frozen μ| ≤ D / date n := by
  cases hv with
  | base => exact ⟨0, .of_forall fun _ _ => by simp [phase_zero]⟩
  | @place w c hc =>
    obtain ⟨s,hs⟩ : ∃ s, w ∈ spots s := by
      cases w with
      | arch => exact ⟨∅,by simp⟩
      | fin e => exact ⟨{e},by simp⟩
    obtain ⟨B,hB,bd⟩ := wire_bound K C
    let d := c * C.P.tax * B
    have dn : 0 ≤ d := by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                           have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) q3 q4
                           have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 hc
                           have q7 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Market.tax C.P) 1 Cash.Proof.eps)
                           have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q7) rfl
                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Market.tax C.P)) q3 (@Cash.Proof.azr ℝ _ _)
                           have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (@Market.tax_pos ↥C.V (↥C.V ⊕ ↥C.H) C.P)
                           have q11 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps))
                           have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 B) q3 q11
                           have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 hB
                           have q14 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre B 1 Cash.Proof.eps)
                           have q15 := Cash.Proof.preL c _ _ _ 1 (Cash.Proof.preL (Market.tax C.P) _ _ _ 1 q14)
                           have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                           have q17 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q10 q8) q13 q16
                           have q18 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ c _ _ _ _ (@Cash.Proof.normAtom ℝ q2 c) (@Cash.Proof.normAtom ℝ q2 (Market.tax C.P)) q8) (@Cash.Proof.normAtom ℝ q2 B) q16
                           have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre c 1 (Cash.Proof.pre (Market.tax C.P) 1 (Cash.Proof.pre B 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q20 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre c 1 (Cash.Proof.pre (Market.tax C.P) 1 (Cash.Proof.pre B 1 Cash.Proof.eps))))
                           have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q18 q19) q20
                           have q24 := fun (q1 : ¬0 ≤ d) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (Cash.Proof.negLE _ _ _ q1) :); have q23 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q17 q22 q19 :);
                             (Cash.Proof.hfalse q23 :)
                           exact Classical.byContradiction q24)
    refine ⟨((spots s).card + 1) * d, ?_⟩

    filter_upwards [phase_eventually C hc.le] with n hn μ
    let x := (C.reservoir K (η n)).stock μ
    have hx := (C.reservoir K (η n)).stock_nn μ
    have err (v) :
        0 ≤ ((cold K).Q C.P.frozen x + d / date n) - (warm v).Q (phase C c n) x := by
      have := (warm v).Q_upper (phase C c n) hx
      rw [wire_height,hn] at this
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2
       let q2 : ℝ := Nat.cast (date n)
       let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
       let q4 := Game.stock (Chart.reservoir C K (η n)) μ
       let q5 := DFunLike.coe bulk q4
       let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
       have q7 := @Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q5) q7
       have q9 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre B 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 B) q8 q9
       have q11 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q10 (bd (η n) μ)
       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q13 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q12 q13
       have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 hc
       let q17 := q2⁻¹
       have q19 := fun (q16 : 0 ≤ q17) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q17 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q17) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
         (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q16
       let q21 := Cash.Proof.pre q2 1 Cash.Proof.eps
       have q22 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q22
       have q24 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)
       have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q23 q24
       have q27 := fun (q20 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 q20
       have q28 := Or.imp q19 q27 (And.left (@Cash.Rules.inv_rule ℝ q3 q2))
       have q30 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z))
         (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (date n))
       have q33 := fun (q29 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q21)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q29 q31 q30)
       let q34 := Cash.Proof.pre q17 1 Cash.Proof.eps
       have q35 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q34)
       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
       have q37 := Cash.Proof.hmul _ _ _ _ _ q15 (Or.resolve_right q28 q33) q36
       let q38 := Market.tax C.P
       have q39 := Cash.Proof.preR q38 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q34)
       have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q39) (@Eq.refl Bool true)
       have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q38) q12 (@Cash.Proof.azr ℝ _ _)
       have q42 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q41 (@Market.tax_pos ↥C.V (↥C.V ⊕ ↥C.H) C.P)
       have q43 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q37 q42 q40
       have q44 := @Cash.Proof.preR ℝ _ q17 q6 Cash.Proof.eps q6 1 (@Cash.Proof.epsR ℝ q3 q6)
       have q45 := @Cash.Proof.preR ℝ _ q38 q6 q34 (Cash.Proof.pre q17 1 q6) 1 q44
       have q46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR c _ _ _ 1 q45) rfl
       have q47 := Cash.Proof.preL B _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q34)
       have q48 := Cash.Proof.preR c _ _ _ 1 (Cash.Proof.preR q38 _ _ _ 1 q47)
       have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 (@Eq.refl Bool true)
       have q50 := Cash.Proof.mulL _ _ _ _ _ _ q46 q49 (@Cash.Proof.aj ℝ _ _ _)
       have q51 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q11 q43 q50
       have q52 := @Cash.Proof.preL ℝ _ q38 Cash.Proof.eps q6 q6 1 (@Cash.Proof.epsL ℝ q3 q6)
       have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 (@Eq.refl Bool true)
       have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q38) (@Cash.Proof.normAtom ℝ q3 q5) q53
       have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q54 (@Cash.Proof.azl ℝ _ _)
       have q56 := Cash.Proof.preL q17 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q6)
       have q57 := @Cash.Proof.preR ℝ _ q38 q34 q6 (Cash.Proof.pre q17 1 q6) 1 q56
       have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q57) (@Eq.refl Bool true)
       have q59 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ c q2) (@Cash.Proof.normMul ℝ _ c q17 _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ _ q17) q36)) q55 q58
       let q60 := Air.Q (cold K) (Market.frozen C.P) q4
       let q61 := Cash.Proof.pre q60 1 Cash.Proof.eps
       let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
       let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 (Cash.Proof.pre q38 1 (Cash.Proof.pre q17 1 q6)))
       have q64 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q60) q59 (@Cash.Proof.ajs ℝ q3 q62 q63)
       let q65 := Air.Q (warm v) (phase C c n) q4
       let q66 := Cash.Proof.pre q65 1 Cash.Proof.eps
       have q67 := @Cash.Proof.cLeaf ℝ q3 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q65) q67
       let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
       have q70 := @Cash.Proof.aj ℝ q3 q63 (Cash.Proof.node q69 q62)
       have q71 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q62 q69) q70
       have q72 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q64 q68 q71) this
       have q73 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q38 1 Cash.Proof.eps)
       have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q73) rfl
       have q75 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ q3 q38) q74
       have q76 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre B 1 Cash.Proof.eps)
       have q77 := Cash.Proof.preL c _ _ _ 1 (Cash.Proof.preL q38 _ _ _ 1 q76)
       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
       have q79 := Cash.Proof.normMul _ _ _ _ _ q75 (@Cash.Proof.normAtom ℝ q3 B) q78
       have q80 := Cash.Proof.preL c _ _ _ 1 (Cash.Proof.preL q38 _ _ _ 1 q47)
       have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q80 (@Eq.refl Bool true)
       have q82 := Cash.Proof.normMul _ _ _ _ _ q79 (@Cash.Proof.normAtom ℝ q3 q17) q81
       have q83 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q60) (Eq.trans (@Cash.Rules.div_rule ℝ q3 d q2) q82) (@Cash.Proof.ajs ℝ _ q62 _)
       have q84 := Cash.Proof.normSub _ _ _ _ _ q83 q68 (@Cash.Proof.left0 ℝ _ _ q62 q69 _ _ (@Cash.Proof.ajs ℝ _ _ q69) (@Cash.Proof.aj ℝ _ _ q62))
       have q85 := @Cash.Proof.cLeaf ℝ q3 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q86 := @Cash.Proof.cLeaf ℝ q3 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       let q87 := Cash.Proof.pre c 1 (Cash.Proof.pre q38 1 (Cash.Proof.pre B 1 q34))
       have q88 := @Cash.Proof.cLeaf ℝ q3 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q89 := Cash.Proof.both _ _ _ _ _ _ _ q86 q88 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q85 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q84 q90) (@Cash.Proof.azl ℝ _ _)
       let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q87
       have q94 := Cash.Proof.right0 _ _ _ _ _ q86 (@Cash.Proof.azl ℝ q3 q93)
       have q95 := Cash.Proof.both _ _ _ _ _ _ _ q94 q85 (@Cash.Proof.azr ℝ q3 q93)
       have q96 := Cash.Proof.left1 _ _ _ _ _ q95 (@Cash.Proof.aj ℝ q3 q63 q93)
       have q98 := fun (q1 : ¬0 ≤ Air.Q (cold K) (Market.frozen C.P) x + d / q2 - Air.Q (warm v) (phase C c n) x) => have q92 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
         have q97 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q51 (Cash.Proof.hadd _ _ _ _ _ q72 q92 q96) (@Cash.Proof.both ℝ _ _ _ q63 q93 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q88
         (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q97 :)
       exact Classical.byContradiction q98)
    have one := Finset.single_le_sum (fun v _ => err v) hs
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const (b := d / date n), nsmul_eq_mul] at one
    simp only [Game.solo,add_sub_add_right_eq_sub]
    change |(warm w).Q _ x - (cold K).Q _ x| ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Air.Q (warm w) (phase C c n) x - Air.Q (cold K) (Market.frozen C.P) x
     let q3 := |q2|
     let q4 : ℝ := Nat.cast (Finset.card (spots s))
     let q5 : ℝ := Nat.cast (date n)
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q8 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps))
     have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 d) q7 q8
     have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 dn
     let q12 := q5⁻¹
     have q14 := fun (q11 : 0 ≤ q12) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6)
       (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q11
     let q16 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q17 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q17
     have q19 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q18 q19
     have q22 := fun (q15 : q5 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q20 q15
     have q23 := Or.imp q14 q22 (And.left (@Cash.Rules.inv_rule ℝ q6 q5))
     have q25 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q6 (date n))
     have q28 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q26 q25)
     have q29 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q12 1 Cash.Proof.eps)
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL d _ _ _ 1 q29) rfl
     have q31 := Cash.Proof.hmul _ _ _ _ _ q10 (Or.resolve_right q23 q28) q30
     have q32 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre d 1 Cash.Proof.eps)
     have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q32) rfl
     have q35 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre d 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre d 1 Cash.Proof.eps)))
     have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q6 d) (Cash.Proof.mulL _ _ _ _ _ _ q33 q34 q35)
     have q37 := Cash.Proof.preL q4 _ _ _ 1 (Cash.Proof.preL d _ _ _ 1 q29)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 (@Eq.refl Bool true)
     let q39 := Cash.Proof.pre d 1 (Cash.Proof.pre q12 1 Cash.Proof.eps)
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     let q41 := Cash.Proof.pre q4 1 q39
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q30 q38 (@Cash.Proof.ajs ℝ q6 q40 q42)
     have q44 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q6 q12) q43
     have q45 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q46 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q47 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
     let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q49 := @Cash.Proof.both ℝ _ q42 q40 q47 q48 Cash.Proof.z Cash.Proof.z Cash.Proof.z q45 q46 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q50 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q5) q44) q49
     have q51 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q50 (@Cash.Proof.right1 ℝ _ q47 q48 _ _ _ (@Cash.Proof.ajs ℝ _ _ q48) (@Cash.Proof.aj ℝ _ q47 _))
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q41) (@Eq.refl Bool true)
     have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q39) (@Eq.refl Bool true)
     let q55 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q55) (@Eq.refl Bool true)
     let q57 := Cash.Proof.leaf ⟨0, 1, 1⟩ q39
     let q58 := Cash.Proof.leaf ⟨1, 0, 1⟩ q55
     have q59 := Cash.Proof.mulL _ _ _ _ _ _ q54 q56 (@Cash.Proof.aj ℝ q6 q57 q58)
     let q60 := Cash.Proof.leaf ⟨0, 1, 1⟩ q41
     have q61 := @Cash.Proof.aj ℝ q6 q60 (Cash.Proof.node q57 q58)
     have q63 := @Air.Q_product _ _ _ _ _ _ _ (@Chart.instNonemptySubtypeSiteMemFinsetV S C) qi2 (@phase_pos S C _ hc n) s _ hx
     let q64 := ∑ w ∈ spots s, Air.Q (warm w) (phase C c n) x
     let q65 := ∑ x_1 ∈ spots s, Air.Q (cold K) (Market.frozen C.P) x
     let q66 := Cash.Proof.pre q65 1 Cash.Proof.eps
     have q67 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q68 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q65) q67
     let q69 := Cash.Proof.pre q64 1 Cash.Proof.eps
     let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q69
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q64) q68 (@Cash.Proof.ajs ℝ q6 q70 q71)
     have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q72 q63
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q66) (@Eq.refl Bool true)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q69) (@Eq.refl Bool true)
     let q76 := Cash.Proof.leaf ⟨0, 1, 1⟩ q66
     let q77 := Cash.Proof.leaf ⟨1, 0, 1⟩ q69
     have q78 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ q6 q76 q77)
     have q79 := Cash.Proof.hmul _ _ _ _ _ q73 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q78
     let q80 := Cash.Proof.node q57 q77
     have q81 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q57 q77) (@Cash.Proof.aj ℝ q6 q76 q80)
     let q82 := Cash.Proof.node q76 q80
     have q83 := Cash.Proof.left0 _ _ _ _ _ q81 (@Cash.Proof.aj ℝ q6 q82 q58)
     let q84 := Cash.Proof.node q82 q58
     have q85 := Cash.Proof.left1 _ _ _ _ _ q83 (@Cash.Proof.aj ℝ q6 q60 q84)
     have q87 := Eq.trans (@Cash.Rules.div_rule ℝ q6 d q5) (@Cash.Proof.normMul ℝ _ d q12 _ _ q40 (@Cash.Proof.normAtom ℝ q6 d) (@Cash.Proof.normAtom ℝ q6 q12) q30)
     have q88 := @Cash.Proof.preL ℝ _ q4 Cash.Proof.eps q39 q39 1 (@Cash.Proof.epsL ℝ q6 q39)
     have q89 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q88 (@Eq.refl Bool true)
     have q90 := @Cash.Proof.normMul ℝ _ q4 (d / q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) q40 q42 (@Cash.Proof.normAtom ℝ q6 q4) q87 q89
     have q91 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q65) q90 (@Cash.Proof.ajs ℝ _ _ q42)
     have q92 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
     have q94 := @Cash.Proof.normNeg ℝ _ q64 q70 q93 (@Cash.Proof.normAtom ℝ q6 q64) q92
     let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q96 := @Cash.Proof.aj ℝ q6 q42 (Cash.Proof.node q95 q93)
     have q97 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q95 q93) q96
     have q98 := @Cash.Proof.normAtom ℝ q6 (Air.Q (cold K) (Market.frozen C.P) x)
     have q99 := Cash.Proof.normAdd _ _ _ _ _ q98 q87 (@Cash.Proof.aj ℝ _ _ q40)
     have q100 := @Cash.Proof.normAtom ℝ q6 (Air.Q (warm w) (phase C c n) x)
     let q101 := Cash.Proof.pre (Air.Q (warm w) (phase C c n) x) 1 Cash.Proof.eps
     have q102 := @Cash.Proof.cLeaf ℝ q6 q101 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q101
     let q104 := Cash.Proof.pre (Air.Q (cold K) (Market.frozen C.P) x) 1 Cash.Proof.eps
     let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     have q106 := @Cash.Proof.aj ℝ q6 q105 (Cash.Proof.node q40 q103)
     have q107 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q40 q103) q106
     have q108 := Cash.Proof.normSub _ _ _ _ _ q99 (Cash.Proof.normNeg _ _ _ q100 q102) q107
     have q109 := @Cash.Proof.cLeaf ℝ q6 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := @Cash.Proof.cLeaf ℝ q6 q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q101
     have q112 := @Cash.Proof.both ℝ _ q40 q103 q48 q111 Cash.Proof.z Cash.Proof.z Cash.Proof.z q46 q110 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ q109 q112 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q114 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     let q115 := Cash.Proof.node q48 q93
     have q116 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q93 q48) (@Cash.Proof.aj ℝ q6 q95 q115)
     let q117 := Cash.Proof.node q95 q115
     have q118 := Cash.Proof.right0 _ _ _ _ _ q116 (@Cash.Proof.aj ℝ q6 q117 q111)
     have q119 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q42 q114) (Cash.Proof.node q117 q111)
     have q120 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q42 q114) q118 q119
     have q121 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q91 q94 q97) (Cash.Proof.normNeg _ _ _ q108 q113) q120
     have q122 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q121 one
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q101) (@Eq.refl Bool true)
     have q124 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q66) rfl
     have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q69) rfl
     let q126 := Cash.Proof.leaf ⟨0, 1, 1⟩ q69
     have q127 := Cash.Proof.mulL _ _ _ _ _ _ q54 q125 (@Cash.Proof.aj ℝ q6 q57 q126)
     let q128 := Cash.Proof.leaf ⟨1, 0, 1⟩ q66
     let q129 := Cash.Proof.node q57 q126
     have q130 := Cash.Proof.mulL _ _ _ _ _ _ q124 q127 (@Cash.Proof.aj ℝ q6 q128 q129)
     let q131 := Cash.Proof.node q128 q129
     let q132 := Cash.Proof.leaf ⟨1, 0, 1⟩ q101
     have q133 := Cash.Proof.mulL _ _ _ _ _ _ q130 q123 (@Cash.Proof.aj ℝ q6 q131 q132)
     have q134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q41) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q104) (@Eq.refl Bool true)
     let q136 := Cash.Proof.leaf ⟨1, 0, 1⟩ q41
     let q137 := Cash.Proof.leaf ⟨0, 1, 1⟩ q104
     have q138 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ q6 q136 q137)
     have q139 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q136 q137) (Cash.Proof.node q131 q132)
     have q140 := Cash.Proof.hmul _ _ _ _ _ q122 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q138 q133 q139)
     let q142 := |q2|
     have q143 := Cash.Proof.normSub _ _ _ _ _ q100 (Cash.Proof.normNeg _ _ _ q98 q109) (@Cash.Proof.ajs ℝ q6 q111 q114)
     have q144 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q145 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     let q146 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     have q147 := @Cash.Proof.normNeg ℝ _ q3 q145 q146 (@Cash.Proof.normAtom ℝ q6 q3) q144
     let q148 := Cash.Proof.node q111 q146
     have q149 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q111 q146) (@Cash.Proof.aj ℝ q6 q114 q148)
     have q151 := fun (q141 : q142 = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q143 q147 q149) q141
     have q153 := @Cash.Proof.cLeaf ℝ q6 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q154 := @Cash.Proof.both ℝ _ q114 q111 q105 q103 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q102 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q155 := @Cash.Proof.normNeg ℝ _ q2 (Cash.Proof.node q114 q111) (Cash.Proof.node q105 q103) q143 q154
     have q156 := @Cash.Proof.aj ℝ q6 q105 (Cash.Proof.node q103 q146)
     have q157 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q103 q146) q156
     have q159 := fun (q152 : q142 = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q155 q147 q157) q152
     have q160 := And.right (And.right (@Cash.Rules.abs_rule ℝ q6 q2))
     let q162 := Cash.Proof.node q48 q70
     have q163 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q48 q70) (@Cash.Proof.aj ℝ q6 q71 q162)
     let q164 := Cash.Proof.node q71 q162
     have q165 := Cash.Proof.left0 _ _ _ _ _ q163 (@Cash.Proof.aj ℝ q6 q164 q145)
     have q166 := @Cash.Proof.aj ℝ q6 q47 (Cash.Proof.node q164 q145)
     have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q108 q7 (@Cash.Proof.azr ℝ _ _)) (err w)
     have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q104) rfl
     have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q39) rfl
     have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q101) rfl
     let q172 := Cash.Proof.leaf ⟨2, 0, 0⟩ q39
     let q173 := Cash.Proof.leaf ⟨0, 2, 0⟩ q101
     have q174 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ q6 q172 q173)
     let q175 := Cash.Proof.leaf ⟨2, 0, 0⟩ q104
     have q176 := @Cash.Proof.aj ℝ q6 q175 (Cash.Proof.node q172 q173)
     have q177 := Cash.Proof.hmul _ _ _ _ _ q168 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q169 q174 q176)
     have q178 := @Cash.Proof.aLeaf ℝ q6 q101 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     have q179 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     let q180 := Cash.Proof.node q40 q93
     have q181 := @Cash.Proof.left0 ℝ _ q48 q93 q172 q40 q180 q179 (@Cash.Proof.aj ℝ q6 q40 q93)
     have q182 := Cash.Proof.left1 _ _ _ _ _ q181 (@Cash.Proof.aj ℝ q6 q95 q180)
     let q183 := Cash.Proof.node q95 q180
     have q184 := Cash.Proof.both _ _ _ _ _ _ _ q182 q178 (@Cash.Proof.aj ℝ q6 q183 q103)
     have q185 := @Cash.Proof.aLeaf ℝ q6 q104 (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) rfl
     let q186 := Cash.Proof.node q42 q105
     have q187 := @Cash.Proof.left1 ℝ _ q42 q114 q175 q105 q186 q185 (@Cash.Proof.aj ℝ q6 q42 q105)
     have q188 := @Cash.Proof.aj ℝ q6 q186 (Cash.Proof.node q183 q103)
     have q189 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q122 q177 (Cash.Proof.both _ _ _ _ _ _ _ q187 q184 q188)
     have q190 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q191 := @Cash.Proof.right0 ℝ _ q42 q105 q47 Cash.Proof.z q105 q190 (@Cash.Proof.azl ℝ q6 q105)
     have q192 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q193 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q194 := @Cash.Proof.both ℝ _ q48 q70 q40 q93 Cash.Proof.z Cash.Proof.z Cash.Proof.z q193 q92 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q195 := @Cash.Proof.both ℝ _ q71 q162 q95 q180 Cash.Proof.z Cash.Proof.z Cash.Proof.z q192 q194 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q196 := Cash.Proof.node q103 q145
     have q197 := Cash.Proof.both _ _ _ _ _ _ _ q195 (@Cash.Proof.ajs ℝ q6 q145 q103) (@Cash.Proof.azl ℝ q6 q196)
     have q198 := @Cash.Proof.both ℝ _ q47 (Cash.Proof.node q164 q145) q186 (Cash.Proof.node q183 q103) q105 q196 (Cash.Proof.node q105 q196) q191 q197 (@Cash.Proof.aj ℝ q6 q105 q196)
     have q200 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q201 := Cash.Proof.both _ _ _ _ _ _ _ q102 q200 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q202 := Cash.Proof.both _ _ _ _ _ _ _ q153 q201 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q6 q104) rfl
     have q207 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q101) rfl
     have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q55) rfl
     let q209 := Cash.Proof.leaf ⟨0, 1, 1⟩ q101
     let q210 := Cash.Proof.leaf ⟨0, 1, 1⟩ q55
     have q211 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ q6 q209 q210)
     let q212 := Cash.Proof.leaf ⟨1, 0, 1⟩ q104
     let q213 := Cash.Proof.node q209 q210
     have q214 := Cash.Proof.mulL _ _ _ _ _ _ q206 q211 (@Cash.Proof.aj ℝ q6 q212 q213)
     have q215 := @Cash.Proof.cLeaf ℝ q6 q104 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q216 := @Cash.Proof.left1 ℝ _ q136 q137 q212 Cash.Proof.z q136 q215 (@Cash.Proof.azr ℝ q6 q136)
     have q217 := @Cash.Proof.cLeaf ℝ q6 q101 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q218 := @Cash.Proof.right0 ℝ _ q209 q210 q132 Cash.Proof.z q210 q217 (@Cash.Proof.azl ℝ q6 q210)
     let q219 := Cash.Proof.node q131 q210
     have q220 := @Cash.Proof.left1 ℝ _ q131 q132 q213 q210 q219 q218 (@Cash.Proof.aj ℝ q6 q131 q210)
     have q221 := Cash.Proof.both _ _ _ _ _ _ _ q216 q220 (@Cash.Proof.aj ℝ q6 q136 q219)
     have q223 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q224 := @Cash.Proof.cLeaf ℝ q6 q66 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q225 := @Cash.Proof.aLeaf ℝ q6 q39 (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) rfl
     have q226 := @Cash.Proof.cLeaf ℝ q6 q69 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q227 := @Cash.Proof.both ℝ _ q57 q77 q57 q126 q48 Cash.Proof.z q48 q225 q226 (@Cash.Proof.azr ℝ q6 q48)
     have q228 := @Cash.Proof.both ℝ _ q76 q80 q128 q129 Cash.Proof.z q48 q48 q224 q227 (@Cash.Proof.azl ℝ q6 q48)
     have q229 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q230 := @Cash.Proof.both ℝ _ q82 q58 q131 q210 q48 Cash.Proof.z q48 q228 q229 (@Cash.Proof.azr ℝ q6 q48)
     have q231 := @Cash.Proof.both ℝ _ q60 q84 q136 q219 Cash.Proof.z q48 q48 q223 q230 (@Cash.Proof.azl ℝ q6 q48)
     have q234 := fun (q1 : ¬q3 ≤ (q4 + 1) * d / q5) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q62 := (Cash.Proof.hmul _ _ _ _ _ q52 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl)
       (Cash.Proof.mulL _ _ _ _ _ _ q53 q59 q61) :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q62 q79 q85 :); have q167 := (Cash.Proof.hadd _ _ _ _ _ q52 q73 (Cash.Proof.left1 _ _ _ _ _ q165 q166) :);
       have q199 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q167 q189 q198 :); have q204 := (fun (q161 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q114 q148)) =>
       have q203 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q161 q199 q202 :); (Cash.Proof.hfalse q203 :) :); have q205 := (Or.resolve_left (Or.imp q151 q159 (And.right q160)) q204 :);
       have q222 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q140 (Cash.Proof.heqMul _ _ _ q205 q214) q221 :); have q232 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q86 q222 q231 :);
       have q233 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q31 q232 q46 :); (Cash.Proof.hfalse q233 :)
     exact Classical.byContradiction q234)

def baseline (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (C.reservoir K (η n)).pot (Game.zero C.Site K) (cold K) C.P.frozen

def book (a : Air K) (c : ℝ) (l : Listing S K) (n : ℕ) : ℝ :=
  κ n * ((C.reservoir K (η n)).pot (l.game C n) a (phase C c n) -
    baseline C K n)


lemma κ_small (D : ℝ) : Tendsto (fun n => κ n * (D / date n)) atTop (𝓝 0) := by
  have e n : κ n * (D / date n) = D / N n ^ 2 := by
    have h := Npos n
    rw [κ,date_eq]; field_simp
  simp_rw [e]
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide)).comp large_N)

lemma book_empty {a : Air K} {c} (hv : Valid a c) :
    Tendsto (book C a c Listing.empty) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  apply squeeze_zero_norm' (a := fun n => κ n * (D / date n)) _ (κ_small D)
  filter_upwards [hD] with n hn
  let G := C.reservoir K (η n)
  let H := (Listing.empty (K := K)).game C n
  let k := phase C c n
  have e (μ ν) : G.winnings H a k μ ν = G.solo a k μ := by
    have h1 : H.lot = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
    have h2 : H.score = fun _ => 0 := by
      funext i
      simp [H,Listing.game,Listing.empty]
    simp [Game.winnings,Game.solo,Game.stock,h1,h2,Toss.const]
  rw [book, Real.norm_eq_abs,abs_mul, abs_of_pos (κpos n)]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  obtain ⟨μ,ν,he⟩ := G.pot_attained H a k
  obtain ⟨v,hv⟩ := G.solo_attained (cold K) C.P.frozen

  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 := Chart.reservoir C K (η n)
   let q3 := phase C c n
   let q4 := Game.pot q2 (Listing.game C n Listing.empty) a q3 - baseline C K n
   let q5 := |q4|
   let q7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q8 := |q4|
   let q9 := Market.frozen C.P
   let q10 := Game.pot G (Game.zero (Chart.Site C) K) (cold K) q9
   let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
   have q12 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q10) q12
   let q14 := Cash.Proof.pre (Game.pot G H a q3) 1 Cash.Proof.eps
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
   have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Game.pot G H a q3)) q13 (@Cash.Proof.ajs ℝ q7 q15 q16)
   let q18 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q19 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q19
   let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   let q22 := Cash.Proof.node q21 q15
   have q23 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q15 q21) (@Cash.Proof.aj ℝ q7 q16 q22)
   have q25 := fun (q6 : q8 = q4) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q23) q6
   let q27 := -q4
   have q28 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q29 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   have q32 := @Cash.Proof.both ℝ _ q16 q15 q30 q31 Cash.Proof.z Cash.Proof.z Cash.Proof.z q28 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q33 := Cash.Proof.node q21 q31
   have q34 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q7 q31 q21) (@Cash.Proof.aj ℝ q7 q30 q33)
   have q35 := Cash.Proof.normSub q27 _ _ _ _ (Cash.Proof.normNeg _ _ _ q17 q32) q20 q34
   have q37 := fun (q26 : q8 = q27) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q35 q26
   have q38 := And.right (And.right (@Cash.Rules.abs_rule ℝ q7 q4))
   have q40 := @Cash.Proof.normAtom ℝ q7 ((Nat.cast (date n))⁻¹)
   have q41 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
   have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q41) rfl
   have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 D) q40 q42
   have q44 := Eq.trans (@Cash.Rules.div_rule ℝ q7 D (Nat.cast (date n))) q43
   let q45 := Game.solo q2 a q3 μ - Game.solo q2 (cold K) q9 μ
   let q46 := |q45|
   let q47 := Cash.Proof.pre q46 1 Cash.Proof.eps
   have q48 := @Cash.Proof.cLeaf ℝ q7 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q46) q48
   let q50 := Cash.Proof.pre D 1 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
   let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q52 := @Cash.Proof.ajs ℝ q7 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
   have q53 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q49 q52) (hn μ)
   have q55 := @Sum.nonemptyLeft _ ↥C.H (@Chart.instNonemptySubtypeSiteMemFinsetV S C)
   have q56 := @Game.solo_le _ _ K qi1 C.P _ _ G (@Chart.instNonemptyMove S C) _ (@Chart.instNonemptySubtypeSiteMemFinsetV S C) _ q55 (cold K) q9 μ
   have q57 := @Cash.Proof.normAtom ℝ q7 (Game.solo G (cold K) q9 μ)
   let q58 := Cash.Proof.pre (Game.solo G (cold K) q9 μ) 1 Cash.Proof.eps
   have q59 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := @Cash.Proof.aj ℝ q7 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q58)
   have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q10) (Cash.Proof.normNeg _ _ _ q57 q59) q60
   have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 q56
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Game.solo G a k μ)) (Cash.Proof.normNeg _ _ _ q57 q59) (@Cash.Proof.ajs ℝ _ _ _)
   have q64 := @Cash.Proof.cLeaf ℝ q7 q58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q65 := Cash.Proof.pre (Game.solo G a k μ) 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf ℝ q7 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q58) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) Cash.Proof.z Cash.Proof.z Cash.Proof.z q64 q66
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q68 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65))
   have q69 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q46) (Cash.Proof.normNeg _ _ _ q63 q67) q68
   have q70 := @And.right (0 ≤ |q45|) (q45 ≤ |q45| ∧ -q45 ≤ |q45| ∧ (|q45| = q45 ∨ |q45| = -q45)) (@Cash.Rules.abs_rule ℝ q7 q45)
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q69 (And.left q70)
   have q72 := Cash.Proof.hadd _ _ _ _ _ q62 q71 (@Cash.Proof.both ℝ _ q30 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q30 _) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q64 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q73 := @Cash.Proof.cLeaf ℝ q7 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q74 := @Cash.Proof.normNeg ℝ _ (D / Nat.cast (date n)) q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q44 q73
   have q75 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50)
   have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q74 q75
   let q78 := Game.winnings G H a k μ ν
   have q79 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q78 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q78) q79
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q78 1 Cash.Proof.eps)
   have q82 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) q81
   have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Game.solo G a k μ)) q80 q82
   have q84 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q83 (e μ ν)
   have q87 := @Cash.Proof.cLeaf ℝ q7 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q88 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q16 (Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q30 Cash.Proof.z Cash.Proof.z Cash.Proof.z q87 q28 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q89 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q81 q51 Cash.Proof.z q81 q73 (@Cash.Proof.azl ℝ q7 q81)
   have q90 := @Cash.Proof.cLeaf ℝ q7 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q91 := @Cash.Proof.left0 ℝ _ q21 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) Cash.Proof.z q15 q90 (@Cash.Proof.azl ℝ q7 q15)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q89 q91 (@Cash.Proof.aj ℝ q7 q81 q15)
   have q93 := Cash.Proof.both _ _ _ _ _ _ _ q88 q92 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q81 q15))
   have q95 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q78 _ _ q31 _ (@Cash.Proof.normAtom ℝ q7 q78) (@Cash.Proof.normNeg ℝ _ _ q15 q31 (@Cash.Proof.normAtom ℝ q7 (Game.pot G H a q3)) q29)
     (@Cash.Proof.aj ℝ _ _ q31)) he
   have q96 := @Cash.Proof.cLeaf ℝ q7 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q78 1 Cash.Proof.eps)) q31 q81 q15 Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q96 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q103 := fun (q101 : Listing.I (S := S) (K := K) Listing.empty) => @instNonemptyOfInhabited (Option (Listing.empty.menu q101).I) instInhabitedOption
   have q104 := @Game.le_pot _ _ K qi1 C.P _ _ _ _ G H (@Chart.instNonemptyMove S C) (@Pi.instNonempty _ _ q103) _ (@Chart.instNonemptySubtypeSiteMemFinsetV S C) _ q55 a k v ν
   have q105 := @Cash.Proof.normAtom ℝ q7 (Game.winnings G H a k v ν)
   let q106 := Cash.Proof.pre (Game.winnings G H a k v ν) 1 Cash.Proof.eps
   have q107 := @Cash.Proof.cLeaf ℝ q7 q106 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q108 := @Cash.Proof.ajs ℝ q7 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q106)
   have q109 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Game.pot G H a q3)) (Cash.Proof.normNeg _ _ _ q105 q107) q108
   have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q109 q104
   have q111 := @Cash.Proof.normAtom ℝ q7 (Game.solo G (cold K) q9 v)
   let q112 := Cash.Proof.pre (Game.solo G (cold K) q9 v) 1 Cash.Proof.eps
   have q113 := @Cash.Proof.cLeaf ℝ q7 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q114 := Cash.Proof.pre (Game.solo G a k v) 1 Cash.Proof.eps
   let q115 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
   have q117 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Game.solo G a k v)) (Cash.Proof.normNeg _ _ _ q111 q113) (@Cash.Proof.aj ℝ q7 q115 q116)
   have q118 := @Cash.Proof.cLeaf ℝ q7 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q119 := @Cash.Proof.cLeaf ℝ q7 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   have q121 := @Cash.Proof.both ℝ _ q115 q116 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) q120 Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q119 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q122 := @Cash.Proof.cLeaf ℝ q7 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q122 q113 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q124 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q117 q121) q123
   let q125 := Game.solo q2 a q3 v - Game.solo q2 (cold K) q9 v
   let q126 := |q125|
   let q127 := Cash.Proof.pre q126 1 Cash.Proof.eps
   have q128 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) (Cash.Proof.node q115 q116)
   have q129 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q126) q124 q128
   have q130 := @And.right (0 ≤ |q125|) (q125 ≤ |q125| ∧ -q125 ≤ |q125| ∧ (|q125| = q125 ∨ |q125| = -q125)) (@Cash.Rules.abs_rule ℝ q7 q125)
   have q131 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q129 (And.left (And.right q130))
   have q132 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ q10 q120 q16 _ q111 q13 (@Cash.Proof.aj ℝ _ q120 q16)) hv
   have q133 := @Cash.Proof.left1 ℝ _ q120 q16 q30 Cash.Proof.z q120 q28 (@Cash.Proof.azr ℝ q7 q120)
   have q134 := @Cash.Proof.right0 ℝ _ q30 q33 (Cash.Proof.node q120 q16) q120 (Cash.Proof.node q120 q33) q133 (@Cash.Proof.aj ℝ q7 q120 q33)
   have q136 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q115 _ _ (@Cash.Proof.normAtom ℝ q7 (Game.solo G a k v)) (Cash.Proof.normNeg _ _ _ q105 q107) (@Cash.Proof.aj ℝ _ q115 _)) (e v ν)
   have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q114) rfl
   have q138 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q106) rfl
   have q139 := Cash.Proof.mulL _ _ _ _ _ _ q137 q138 (@Cash.Proof.aj ℝ _ _ _)
   have q140 := @Cash.Proof.cLeaf ℝ q7 q127 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q141 := @Cash.Proof.normNeg ℝ _ q126 (Cash.Proof.leaf ⟨1, 0, 0⟩ q127) (Cash.Proof.leaf ⟨0, 1, 0⟩ q127) (@Cash.Proof.normAtom ℝ q7 q126) q140
   have q142 := @Cash.Proof.aj ℝ q7 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q127)
   have q143 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q44 q141 q142) (hn v)
   have q146 := Cash.Proof.both _ _ _ _ _ _ _ q90 q140 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q147 := Cash.Proof.left0 _ _ _ _ _ q146 (@Cash.Proof.azl ℝ q7 q31)
   let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q106
   have q149 := Cash.Proof.right1 _ _ _ _ _ q147 (@Cash.Proof.aj ℝ q7 q148 q31)
   have q150 := Cash.Proof.both _ _ _ _ _ _ _ q118 q149 (@Cash.Proof.azl ℝ q7 (Cash.Proof.node q148 q31))
   have q155 := fun (q1 : ¬q5 ≤ D / Nat.cast (date n)) => have q77 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 (Cash.Proof.negLE _ _ _ q1) :); have q85 := (Cash.Proof.hadd _ _ _ _ _ q77 q84 (@Cash.Proof.right1 ℝ _ _ q81 _ _ _
     (@Cash.Proof.left0 ℝ _ _ _ q81 _ _ (@Cash.Proof.aj ℝ _ _ q81) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q86 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q72 q85 (@Cash.Proof.left1 ℝ _ _ _ _ _ _
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q65 _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q99 := (fun (q39 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q16 q22)) =>
     have q54 := (Cash.Proof.hadd _ _ _ _ _ q53 q39 (@Cash.Proof.both ℝ _ _ q51 q16 q22 _ _ _ (@Cash.Proof.aj ℝ _ _ q16) (@Cash.Proof.aj ℝ _ q51 q22) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q94 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q54 q86 q93 :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q95 q94 q97 :); (Cash.Proof.hfalse q98 :) :);
     have q144 := (Cash.Proof.hadd _ _ _ _ _ q77 q143 (@Cash.Proof.both ℝ _ _ _ q51 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q50 _ _ rfl) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) :); have q145 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
     (Cash.Proof.heqMul _ _ _ q136 q139) q144 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q153 := (fun (q100 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q30 q33)) =>
     have q135 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q131 (Cash.Proof.hadd _ _ _ _ _ q132 q100 q134) (@Cash.Proof.both ℝ _ _ _ q120 q33 q115 _ _ (@Cash.Proof.left1 ℝ _ q115 q116 q120 _ q115 q119 (@Cash.Proof.azr ℝ _ q115))
     (@Cash.Proof.right0 ℝ _ q21 q31 _ _ _ (@Cash.Proof.ajs ℝ _ _ q21) (@Cash.Proof.aj ℝ _ _ q31)) (@Cash.Proof.aj ℝ _ q115 _)) :); have q151 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q135 q145 q150 :);
     have q152 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q110 q151 (@Cash.Proof.both ℝ _ _ q15 q148 q31 _ _ _ (@Cash.Proof.cLeaf ℝ _ q106 _ _ rfl) q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q152 :) :);
     (Or.elim (Or.imp q25 q37 (And.right q38)) q99 q153 :)
   exact Classical.byContradiction q155)

lemma book_product (l : Listing S K) {c} (hc : 0 < c) (n : ℕ) (s : Finset (FinPlace K)) :
    ∑ _ ∈ spots s, book C (cold K) 0 l n ≤ ∑ w ∈ spots s, book C (warm w) c l n := by
  simp only [book,phase_zero,← Finset.mul_sum,Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (κpos n).le
  exact sub_le_sub (Game.pot_product _ _ _ (phase_pos C hc n) s) (le_refl _)

lemma book_upper (l : Listing S K) {c} (hc : 0 < c) (w : Place K) {δ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, book C (warm w) c l n ≤
      book C (cold K) 0 (l.pay (compRate w c)) n + δ := by
  obtain ⟨B,_,hB⟩ := wire_bound K C
  obtain ⟨b,bn,hb⟩ := l.small C
  let D := c * C.P.tax * (B+b)
  filter_upwards [l.compensate C w hc.le, phase_eventually C hc.le, hb,
    (κ_small D).eventually (ge_mem_nhds hδ)] with n cost temp bd small
  let G := C.reservoir K (η n)
  let H := l.game C n
  let H' : Game _ _ l.Acts := (l.pay (compRate w c)).game C n
  let k := phase C c n
  obtain ⟨μ,ν,eq⟩ := G.pot_attained H (warm w) k
  have le := G.le_pot H' (cold K) C.P.frozen μ ν

  rw [Game.winnings,show H'.stock = H.stock from rfl] at le
  have charge :
      k.val * (warm w).height k (H.stock ν) + ν.avg H.score ≤ ν.avg H'.score := by
    rw [Game.stock,Toss.linear, ← Toss.mul, ← Toss.add]
    exact ν.mono cost
  have size : bulk (G.stock μ + H.stock ν) ≤ B+b := by
    rw [map_add]
    apply add_le_add (hB _ _)
    rw [Game.stock,Toss.linear]
    apply le_trans (ν.le bd)
    have : N n ≤ κ n := le_self_pow₀ (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                          have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                          have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n)) q3 q4
                                          have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 (@Cash.Rules.natNonneg ℝ q2 n)
                                          have q7 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps))
                                          have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast n))
                                            (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)))
                                            (Cash.Proof.right0 _ _ _ _ _ q7 q8)
                                          have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q13 := fun (q1 : ¬1 ≤ N n) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :); (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q11) :)
                                          exact Classical.byContradiction q13)) (by decide)
    exact mul_le_of_le_one_right bn (by (set_option backward.isDefEq.respectTransparency false in
                                         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                         have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q3
                                         let q5 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
                                         have q6 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                         have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q4 q6
                                         have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 this
                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         let q11 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
                                         have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)
                                         have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q10 q12
                                         have q15 := fun (q9 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 q9
                                         have q17 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q17
                                         let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q5
                                         have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q18 (@Cash.Proof.azl ℝ q2 q19)
                                         have q22 := fun (q16 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 q16
                                         have q23 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (κ n)))
                                         have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                         have q26 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q25 q26
                                         have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (κpos n)
                                         have q29 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q31 := fun (q24 : Cash.Proof.Holds Cash.Proof.Kind.ge q19) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q24 q28 q29)
                                         have q32 := Or.resolve_right (Or.imp q15 q22 (And.left q23)) q31
                                         have q33 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q11)
                                         have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                         have q35 := Cash.Proof.preL (N n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q11)
                                         have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 rfl
                                         have q37 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ _ _)
                                         have q40 := fun (q38 : κ n = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q38
                                         have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (κ n) 1 q11) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q34) q42
                                         have q44 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (κ n) 1 q11))
                                         have q45 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q43 q44
                                         have q47 := fun (q41 : κ n * (κ n)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q45 q41
                                         have q50 := fun (q48 : Cash.Proof.Holds Cash.Proof.Kind.eq q19) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q48 q28 q29)
                                         have q51 := Or.resolve_left (Or.imp q40 q47 (And.right (And.right q23))) q50
                                         have q52 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q53 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q52
                                         have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                                         have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q54
                                         have q56 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (N n) (κ n)) q55
                                         have q57 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 q11)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                         have q61 := fun (q1 : ¬N n / κ n ≤ 1) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q56 q53 q57) (Cash.Proof.negLE _ _ _ q1) :);
                                           have q59 := (Cash.Proof.hadd _ _ _ _ _ q51 q58 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q52 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                           have q60 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q32 q37) q59 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q42 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                           (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q60 :)
                                         exact Classical.byContradiction q61))
  have up := (warm w).Q_upper k (add_nonneg (G.stock_nn μ) (H.stock_nn ν))
  have zero : (warm w).height k (G.stock μ) = 0 := wire_height ..
  rw [map_add,zero,zero_add,mul_add,← mul_assoc _ C.P.tax] at up
  have error : k.val * C.P.tax * bulk (G.stock μ + H.stock ν) ≤ D / date n := by
    unfold D
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _
     let q2 := Market.tax C.P
     let q3 := DFunLike.coe bulk (Game.stock G μ + Game.stock H ν)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre k.val 1 Cash.Proof.eps
     have q6 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 k.val) (@Cash.Proof.normAtom ℝ q4 q2) q7
     have q9 := Cash.Proof.preR B _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q9) rfl
     have q11 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q5)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q11) rfl
     let q13 := Cash.Proof.pre q2 1 (Cash.Proof.pre B 1 q5)
     let q14 := Cash.Proof.pre q2 1 (Cash.Proof.pre b 1 q5)
     have q15 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
     have q16 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normAdd ℝ _ B b _ _ _ (@Cash.Proof.normAtom ℝ _ B) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q10 q12 q15)
     let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q18 := Cash.Proof.preL k.val _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q18) (@Eq.refl Bool true)
     have q20 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q4 q3) q19
     let q21 := Cash.Proof.pre q2 1 (Cash.Proof.pre k.val 1 q17)
     have q22 := @Cash.Proof.cLeaf ℝ q4 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q23 := Cash.Proof.normSub _ _ _ _ _ q16 (Cash.Proof.normNeg _ _ _ q20 q22) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q24 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
     have q25 := And.left (@Subtype.property ℝ (fun x => x ∈ Temp C.P) k)
     have q26 := LT.lt.le (@Market.tax_pos ↥C.V (↥C.V ⊕ ↥C.H) C.P)
     have q27 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q24 size (@mul_nonneg _ _ _ _ _ q24 q25 q26)
     have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 q27
     have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q30 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q29 q30
     have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hc
     have q33 := @Cash.Proof.preR ℝ _ c q14 Cash.Proof.eps q14 1 (@Cash.Proof.epsR ℝ q4 q14)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 (@Eq.refl Bool true)
     have q35 := @Cash.Proof.preR ℝ _ c q21 Cash.Proof.eps q21 1 (@Cash.Proof.epsR ℝ q4 q21)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q35 (@Eq.refl Bool true)
     let q37 := Cash.Proof.pre c 1 q14
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
     let q39 := Cash.Proof.pre c 1 q21
     let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q41 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q4 q38 q40)
     have q42 := @Cash.Proof.preR ℝ _ c q13 Cash.Proof.eps q13 1 (@Cash.Proof.epsR ℝ q4 q13)
     have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
     let q44 := Cash.Proof.pre c 1 q13
     have q45 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q40 q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
     have q46 := Cash.Proof.hmul _ _ _ _ _ q28 q32 (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q45)
     have q47 := @Cash.Proof.normAtom ℝ q4 ((Nat.cast (date n))⁻¹)
     let q48 : ℝ := Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps
     have q49 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q48)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
     have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) q47 q50
     have q52 := Eq.trans (@Cash.Rules.div_rule ℝ q4 c (Nat.cast (date n))) q51
     have q53 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 k.val) q53
     have q55 := Cash.Proof.normSub _ _ _ _ _ q52 q54 (@Cash.Proof.aj ℝ _ _ _)
     have q56 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q55 temp
     have q57 := Cash.Proof.preR b _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q48)
     have q58 := Cash.Proof.preB c _ _ _ 1 1 (Cash.Proof.preR q2 _ _ _ 1 q57)
     have q59 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
     have q60 := Cash.Proof.preR c _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q11)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q60 rfl
     let q62 := Cash.Proof.pre q2 1 (Cash.Proof.pre b 1 q48)
     let q63 := Cash.Proof.pre c 2 q62
     let q64 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
     have q65 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) q64
     have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preB ℝ _ c q48 _ _ 1 1 (@Cash.Proof.preR ℝ _ q2 q48 _ _ 1 (@Cash.Proof.preR ℝ _ B q48 _ q48 1 (@Cash.Proof.epsR ℝ q4 q48)))) rfl
     have q67 := Cash.Proof.preR c _ _ _ 1 (Cash.Proof.preR q2 _ _ _ 1 q9)
     have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q67 rfl
     let q69 := Cash.Proof.pre q2 1 (Cash.Proof.pre B 1 q48)
     let q70 := Cash.Proof.pre c 2 q69
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
     have q72 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q71
     have q73 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q59 q61 q65) (Cash.Proof.mulL _ _ _ _ _ _ q66 q68 q72) (@Cash.Proof.ajs ℝ _ _ _)
     have q74 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q74) rfl
     have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 c) (@Cash.Proof.normAtom ℝ q4 q2) q75
     have q77 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre B 1 Cash.Proof.eps)
     have q78 := Cash.Proof.preL c _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q77)
     have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
     have q80 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
     have q81 := Cash.Proof.preL c _ _ _ 1 (Cash.Proof.preL q2 _ _ _ 1 q80)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q83 := Cash.Proof.mulR _ _ _ _ _ _ q79 q82 (@Cash.Proof.ajs ℝ _ _ _)
     have q84 := Cash.Proof.normMul _ _ _ _ _ q76 (@Cash.Proof.normAdd ℝ _ B b _ _ _ (@Cash.Proof.normAtom ℝ _ B) (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.aj ℝ _ _ _)) q83
     have q85 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 _ q48 _ 1 (@Cash.Proof.preL ℝ _ b _ q48 q48 1 (@Cash.Proof.epsL ℝ q4 q48)))
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q87 := Cash.Proof.preL c _ _ _ 1 (@Cash.Proof.preL ℝ _ q2 _ q48 _ 1 (@Cash.Proof.preL ℝ _ B _ q48 q48 1 (@Cash.Proof.epsL ℝ q4 q48)))
     have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj ℝ _ _ _)
     have q90 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ q84 q47 q89)
     have q91 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 q62) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q92 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre c 1 q69) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q94 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ q3 _ _ _ q8 (@Cash.Proof.normAtom ℝ q4 q3) q19) (Cash.Proof.normNeg _ _ _ q90 q93) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _))
     have q96 := @Cash.Proof.preL ℝ _ c Cash.Proof.eps q21 q21 1 (@Cash.Proof.epsL ℝ q4 q21)
     have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true)
     have q98 := @Cash.Proof.preB ℝ _ c Cash.Proof.eps q62 q62 1 1 (@Cash.Proof.epsL ℝ q4 q62)
     have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q98 (@Eq.refl Bool true)
     let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
     let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q102 := Cash.Proof.mulR _ _ _ _ _ _ q99 q97 (@Cash.Proof.ajs ℝ q4 q100 q101)
     have q103 := @Cash.Proof.preB ℝ _ c Cash.Proof.eps q69 q69 1 1 (@Cash.Proof.epsL ℝ q4 q69)
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
     have q105 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node q101 q100) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70)
     have q107 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := @Cash.Proof.left1 ℝ _ q71 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) (Cash.Proof.leaf ⟨0, 1, 0⟩ q70) Cash.Proof.z q71 q107 (@Cash.Proof.azr ℝ q4 q71)
     have q109 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q110 := @Cash.Proof.right1 ℝ _ q101 q100 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) Cash.Proof.z q101 q109 (@Cash.Proof.azr ℝ q4 q101)
     have q111 := Cash.Proof.left0 _ _ _ _ _ q110 (@Cash.Proof.aj ℝ q4 q101 q64)
     have q112 := @Cash.Proof.aj ℝ q4 q71 (Cash.Proof.node q101 q64)
     have q115 := fun (q1 : ¬k.val * q2 * q3 ≤ c * q2 * (B + b) / Nat.cast (date n)) => have q95 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q94 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q106 := (Cash.Proof.hmul _ _ _ _ _ q32 q95
       (Cash.Proof.mulR _ _ _ _ _ _ q102 q104 q105) :); have q113 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q56 q73) q106 (Cash.Proof.both _ _ _ _ _ _ _ q108 q111 q112) :);
       have q114 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q46 q113 (@Cash.Proof.both ℝ _ _ _ q71 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q44 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ q40 q38 q101 q64 _ _ _
       (@Cash.Proof.cLeaf ℝ _ q39 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q114 :)
     exact Classical.byContradiction q115)

  have bound : G.pot H (warm w) k ≤ G.pot H' (cold K) C.P.frozen + D / date n := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _
     let q2 := Game.pot G H' (cold K) (Market.frozen C.P)
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q4 := @Cash.Proof.normAtom ℝ q3 (DFunLike.coe (Air.height (warm w) k) (Game.stock H ν))
     let q5 := Cash.Proof.pre (DFunLike.coe (Air.height (warm w) k) (Game.stock H ν)) 1 Cash.Proof.eps
     have q6 := Cash.Proof.preL k.val _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q5)
     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 (@Eq.refl Bool true)
     have q8 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.val) q4 q7
     have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q3 (Toss.avg ν H.score)) (@Cash.Proof.ajs ℝ _ _ _)
     have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Toss.avg ν H.score) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q11 := Cash.Proof.pre k.val 1 q5
     have q12 := @Cash.Proof.cLeaf ℝ q3 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.both _ _ _ _ _ _ _ q10 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg ν H'.score)) (Cash.Proof.normNeg _ _ _ q9 q13) (@Cash.Proof.aj ℝ _ _ _)
     have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 charge
     let q16 := Game.stock G μ + Game.stock H ν
     let q17 := Air.Q (cold K) (Market.frozen C.P) q16
     have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg μ G.score)) (@Cash.Proof.normAtom ℝ q3 (Toss.avg ν H'.score)) (@Cash.Proof.ajs ℝ _ _ _)
     let q19 := Cash.Proof.pre q17 1 Cash.Proof.eps
     let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
     let q21 := Cash.Proof.pre (Toss.avg μ G.score) 1 Cash.Proof.eps
     let q22 := Cash.Proof.leaf ⟨1, 0, 0⟩ q21
     let q23 := Cash.Proof.pre (Toss.avg ν H'.score) 1 Cash.Proof.eps
     have q24 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.node q20 q22)
     have q25 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q20 q22) q24
     have q26 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q17) q18 q25
     have q27 := @Cash.Proof.cLeaf ℝ q3 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q28 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q29 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q21
     have q31 := @Cash.Proof.both ℝ _ q20 q22 (Cash.Proof.leaf ⟨0, 1, 0⟩ q19) q30 Cash.Proof.z Cash.Proof.z Cash.Proof.z q28 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q32 := Cash.Proof.both _ _ _ _ _ _ _ q27 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (Cash.Proof.normNeg _ _ _ q26 q32) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q30 _ _ _ (@Cash.Proof.ajs ℝ _ _ q30) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 le
     have q35 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Market.tax C.P) 1 Cash.Proof.eps)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.val _ _ _ 1 q35) rfl
     have q37 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 k.val) (@Cash.Proof.normAtom ℝ q3 (Market.tax C.P)) q36
     let q38 := Cash.Proof.pre (DFunLike.coe bulk q16) 1 Cash.Proof.eps
     have q39 := Cash.Proof.preL (Market.tax C.P) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q38)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL k.val _ _ _ 1 q39) (@Eq.refl Bool true)
     have q41 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ _ _) q40
     have q42 := Cash.Proof.normAdd _ _ _ _ _ q8 q41 (@Cash.Proof.ajs ℝ _ _ _)
     have q43 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q17) q42 (@Cash.Proof.right1 ℝ _ _ _ q20 _ _ (@Cash.Proof.aj ℝ _ q20 _) (@Cash.Proof.aj ℝ _ _ _))
     let q44 := Air.Q (warm w) k q16
     let q45 := Cash.Proof.pre q44 1 Cash.Proof.eps
     have q46 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q44) q46
     let q48 := Cash.Proof.pre k.val 1 (Cash.Proof.pre (Market.tax C.P) 1 q38)
     let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     let q50 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     have q52 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q50 q49) (Cash.Proof.node q20 q51)
     have q53 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q49 q50) q52
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q43 q47 q53) up
     let q55 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     let q56 := Cash.Proof.node q55 q50
     have q57 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q55 q50) (@Cash.Proof.aj ℝ q3 q56 q49)
     have q58 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q59 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
     let q61 := Cash.Proof.node q60 q51
     have q62 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q60 q51) (@Cash.Proof.aj ℝ q3 q30 q61)
     let q63 := Cash.Proof.node q30 q61
     have q64 := Cash.Proof.both _ _ _ _ _ _ _ q58 q62 (@Cash.Proof.azl ℝ q3 q63)
     have q65 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q56 q49) q63
     have q66 := Cash.Proof.hadd _ _ _ _ _ q34 q54 (Cash.Proof.both _ _ _ _ _ _ _ q57 q64 q65)
     have q67 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q44) (@Cash.Proof.normAdd ℝ _ _ _ q22 _ _ (@Cash.Proof.normAtom ℝ q3 (Toss.avg μ G.score)) (@Cash.Proof.normAtom ℝ q3 (Toss.avg ν H.score))
       (@Cash.Proof.ajs ℝ _ q22 _)) (@Cash.Proof.aj ℝ _ _ _)
     have q68 := @Cash.Proof.normAtom ℝ q3 (Game.pot G H (warm w) k)
     let q69 := Cash.Proof.pre (Game.pot G H (warm w) k) 1 Cash.Proof.eps
     have q70 := @Cash.Proof.cLeaf ℝ q3 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Toss.avg ν H.score) 1 Cash.Proof.eps)
     let q73 := Cash.Proof.node q22 q71
     have q74 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q22 q71) (@Cash.Proof.aj ℝ q3 q72 q73)
     let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     have q76 := @Cash.Proof.aj ℝ q3 q75 (Cash.Proof.node q72 q73)
     have q77 := Cash.Proof.normSub _ _ _ _ _ q67 (Cash.Proof.normNeg _ _ _ q68 q70) (Cash.Proof.left1 _ _ _ _ _ q74 q76)
     have q78 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q77 eq
     have q79 := @Cash.Proof.normAtom ℝ q3 ((Nat.cast (date n))⁻¹)
     have q80 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
     have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q80) rfl
     have q82 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 D) q79 q81
     have q83 := Eq.trans (@Cash.Rules.div_rule ℝ q3 D (Nat.cast (date n))) q82
     have q84 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q83 (@Cash.Proof.ajs ℝ _ q60 _)
     have q85 := @Cash.Proof.cLeaf ℝ q3 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q86 := Cash.Proof.pre D 1 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
     have q87 := @Cash.Proof.cLeaf ℝ q3 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q85 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q89 := Cash.Proof.normSub _ _ _ _ _ q68 (Cash.Proof.normNeg _ _ _ q84 q88) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     let q91 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
     have q92 := @Cash.Proof.cLeaf ℝ q3 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q93 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
     have q94 := Cash.Proof.right1 _ _ _ _ _ q92 (@Cash.Proof.azr ℝ q3 q93)
     have q95 := Cash.Proof.left1 _ _ _ _ _ q94 (@Cash.Proof.aj ℝ q3 q22 q93)
     let q96 := Cash.Proof.node q72 q91
     let q97 := Cash.Proof.node q22 q93
     have q98 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q72 q91) q95 (@Cash.Proof.aj ℝ q3 q96 q97)
     have q99 := @Cash.Proof.aj ℝ q3 q75 (Cash.Proof.node q96 q97)
     have q101 := @Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q102 := Cash.Proof.normMul _ _ _ _ _ q37 (@Cash.Proof.normAtom ℝ _ _) q40
     let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     have q104 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) q103
     have q105 := Cash.Proof.normSub _ _ _ _ _ q83 (Cash.Proof.normNeg _ _ _ q102 q101) q104
     have q106 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q105 error
     have q107 := @Cash.Proof.cLeaf ℝ q3 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q108 := @Cash.Proof.left1 ℝ _ q72 q91 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) Cash.Proof.z q72 q107 (@Cash.Proof.azr ℝ q3 q72)
     have q109 := Cash.Proof.left0 _ _ _ _ _ q108 (@Cash.Proof.aj ℝ q3 q72 q97)
     have q110 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q75 q103) (Cash.Proof.node q72 q97)
     have q111 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q75 q103) q109 q110
     have q113 := @Cash.Proof.cLeaf ℝ q3 q45 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q114 := @Cash.Proof.left1 ℝ _ q55 q50 q75 Cash.Proof.z q55 q113 (@Cash.Proof.azr ℝ q3 q55)
     have q115 := @Cash.Proof.both ℝ _ q56 q49 q75 q103 q55 Cash.Proof.z q55 q114 q101 (@Cash.Proof.azr ℝ q3 q55)
     have q116 := @Cash.Proof.cLeaf ℝ q3 q21 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q117 := @Cash.Proof.left0 ℝ _ q60 q51 q93 Cash.Proof.z q51 q85 (@Cash.Proof.azl ℝ q3 q51)
     have q118 := @Cash.Proof.both ℝ _ q30 q61 q22 q93 Cash.Proof.z q51 q51 q116 q117 (@Cash.Proof.azl ℝ q3 q51)
     have q119 := @Cash.Proof.right1 ℝ _ q72 q97 q63 q51 (Cash.Proof.node q72 q51) q118 (@Cash.Proof.aj ℝ q3 q72 q51)
     have q120 := @Cash.Proof.aj ℝ q3 q55 (Cash.Proof.node q72 q51)
     have q123 := fun (q1 : ¬Game.pot G H (warm w) k ≤ q2 + D / Nat.cast (date n)) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q89 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q100 := (Cash.Proof.hadd _ _ _ _ _ q78 q90
       (Cash.Proof.left1 _ _ _ _ _ q98 q99) :); have q112 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q100 q106 q111 :); have q121 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q66 q112
       (Cash.Proof.both _ _ _ _ _ _ _ q115 q119 q120) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q121 (@Cash.Proof.both ℝ _ _ _ q55 _ _ _ _ q27 (@Cash.Proof.both ℝ _ _ _ q72 q51 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q122 :)
     exact Classical.byContradiction q123)
  rw [book,book,phase_zero]
  change κ n * (G.pot H (warm w) k - _) ≤ κ n * (G.pot H' (cold K) C.P.frozen - _) + _
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Cash.Proof.normAtom ℝ q2 ((Nat.cast (date n))⁻¹)
   let q4 : ℝ := Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps
   have q5 := Cash.Proof.preL D _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q4)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 D) q3 q6
   have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q2 D (Nat.cast (date n))) q7
   have q9 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 (Cash.Proof.pre D 1 q4))
   have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 (@Eq.refl Bool true)
   have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q8 q10
   let q12 := Cash.Proof.pre (κ n) 1 (Cash.Proof.pre D 1 q4)
   have q13 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 δ) (Cash.Proof.normNeg _ _ _ q11 q13) (@Cash.Proof.ajs ℝ _ _ _)
   have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 small
   let q16 := Cash.Proof.pre (Game.pot G H' (cold K) (Market.frozen C.P)) 1 Cash.Proof.eps
   have q17 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q16)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
   let q19 := Cash.Proof.pre (κ n) 1 q16
   have q20 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨1, 0, 0⟩ q12)
   have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q8 (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.mulR _ _ _ _ _ _ q18 q10 q20)
   have q22 := @Cash.Proof.normAtom ℝ q2 (Game.pot G H (warm w) k)
   let q23 := Cash.Proof.pre (Game.pot G H (warm w) k) 1 Cash.Proof.eps
   have q24 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q23)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
   have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q22 q25
   let q27 := Cash.Proof.pre (κ n) 1 q23
   have q28 := @Cash.Proof.cLeaf ℝ q2 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normSub _ _ _ _ _ q21 (Cash.Proof.normNeg _ _ _ q26 q28) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 (@mul_le_mul_of_nonneg_left ℝ _ _ _ _ _ _ (@IsOrderedRing.toPosMulMono ℝ _ _ Real.instIsOrderedRing) bound (@LT.lt.le ℝ _ _ _ (@κpos n)))
   let q31 := Cash.Proof.pre (baseline C K n) 1 Cash.Proof.eps
   have q32 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q31)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q32 rfl
   let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   have q35 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (κ n) 1 q31)) q34
   have q36 := @Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (baseline C K n)) q36
   have q38 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
   have q39 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) (Cash.Proof.normSub _ _ _ _ _ q22 q37 q38) (Cash.Proof.mulR _ _ _ _ _ _ q33 q25 q35)
   have q40 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q37 (@Cash.Proof.ajs ℝ _ _ _))
     (@Cash.Proof.mulR ℝ _ _ _ _ _ _ _ q33 q18 (@Cash.Proof.ajs ℝ _ _ _))) (@Cash.Proof.normAtom ℝ q2 δ) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q41 := @Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (κ n) 1 q31) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := Cash.Proof.both _ _ _ _ _ _ _ q43 q42 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q41 q44 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)
   have q47 := Cash.Proof.right0 _ _ _ _ _ q43 (@Cash.Proof.azl ℝ q2 q46)
   let q48 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
   have q49 := Cash.Proof.right1 _ _ _ _ _ q47 (@Cash.Proof.aj ℝ q2 q48 q46)
   have q50 := @Cash.Proof.aj ℝ q2 q34 (Cash.Proof.node q48 q46)
   have q51 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q40 q45) (Cash.Proof.left1 _ _ _ _ _ q49 q50)
   have q55 := fun (q1 : ¬κ n * (Game.pot G H (warm w) k - baseline C K n) ≤ κ n * (Game.pot G H' (cold K) (Market.frozen C.P) - baseline C K n) + δ) => have q52 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q51
     (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q53 := (Cash.Proof.hadd _ _ _ _ _ q30 q52 (@Cash.Proof.both ℝ _ _ _ q34 _ _ q46 _ (@Cash.Proof.left1 ℝ _ _ _ q34 _ _ (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.right0 ℝ _ q48 q46 _ _ q46 q41 (@Cash.Proof.azl ℝ q2 q46)) (@Cash.Proof.aj ℝ _ _ q46)) :); have q54 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q15 q53 (@Cash.Proof.both ℝ _ _ _ _ q46 _ _ _
     (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true)) q42 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q54 :)
   exact Classical.byContradiction q55)


lemma slack (b d : ℝ) :
    ∀ᶠ n in atTop, b * (N n / κ n) + d / date n ≤ η n / 10 := by
  have t : Tendsto (fun n => b / N n + d * η n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := b) |>.div_atTop large_N).add (small_η.const_mul d)
  filter_upwards [t.eventually (ge_mem_nhds (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                 let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q4 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q5 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 10) q4
                                                 have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                                                 have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q5 q6
                                                 have q8 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                                                 have q9 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 10) q7) q8
                                                 have q10 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 9⟩ Cash.Proof.eps)
                                                 have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q9 q10
                                                 have q13 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 9⟩) rfl) q6
                                                 have q14 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                                 have q16 := fun (q1 : @Not (@LT.lt ℝ _ 0 (1 / 10))) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :);
                                                   have q15 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q12 q13 q14 :); (Cash.Proof.hfalse q15 :)
                                                 exact Classical.byContradiction q16) : (0:ℝ) < 1/10))] with n hn
  have h := mul_le_mul_of_nonneg_right hn (ηpos n).le
  rw [show 1/10 * η n = η n / 10 by ring] at h
  apply h.trans_eq'
  have hp := Npos n
  rw [date_eq,κ,η]; field_simp

/-- Difference bound by a price witness with good geometry. -/
lemma book_difference {a : Air K} {c} (hv : Valid a c)
    (l l' : Listing S K) :
    ∀ᶠ n in atTop, ∃ p : LocalPrice C a c n, C.Sound p.dist (η n) ∧
      book C a c l n - book C a c l' n ≤
        (∑ i, (l.menu i).play a.σ (a.mark C n p)) -
        (∑ i, (l'.menu i).play a.σ (a.mark C n p)) + η n := by
  obtain ⟨D,hD⟩ := solo_compare C hv
  obtain ⟨b,hb,e⟩ := l.small C
  obtain ⟨b',hb',e'⟩ := l'.small C
  filter_upwards [hD,e,e',slack (C.P.spread * (b+b')) (2*D),
    small_η.eventually (ge_mem_nhds C.pos),phase_eventually C hv.nn] with n bd s s' err small temp

  have diff := Game.difference (C.reservoir K (η n)) (l.game C n) (l'.game C n)
    a (phase C c n) (B := (b+b') * (N n / κ n))
    (fun j => (s j).trans (mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                           have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                           have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b' 1 Cash.Proof.eps))
                                                           have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b') q3 q4
                                                           have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hb'
                                                           have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q8 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b' 1 Cash.Proof.eps))
                                                           have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b b' _ _ _ (@Cash.Proof.normAtom ℝ q2 b)
                                                             (@Cash.Proof.normAtom ℝ q2 b') (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                             (@Cash.Proof.azl ℝ q2 Cash.Proof.z))) (Cash.Proof.right1 _ _ _ _ _ q7 q8)
                                                           have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b' 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                           have q13 := fun (q1 : ¬b ≤ b + b') => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                             (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q11) :)
                                                           exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                      have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                      have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                                                                                      have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q3 q4
                                                                                                      have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Npos n)
                                                                                                      have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                      let q9 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
                                                                                                      have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                                                                      have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q8 q10
                                                                                                      have q13 := fun (q7 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q7
                                                                                                      let q15 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
                                                                                                      have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q16
                                                                                                      have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                                                                      have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                                                                                                      have q21 := fun (q14 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
                                                                                                      have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (κ n)))
                                                                                                      have q24 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                                                                      have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q3 q24
                                                                                                      have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (κpos n)
                                                                                                      have q27 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                      have q29 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => Cash.Proof.hfalse
                                                                                                        (Cash.Proof.hadd _ _ _ _ _ q23 q26 q27)
                                                                                                      have q30 := Or.resolve_right (Or.imp q13 q21 (And.left q22)) q29
                                                                                                      have q31 := Cash.Proof.preL (N n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q9)
                                                                                                      have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                                      have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                      have q34 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _
                                                                                                        (@Cash.Proof.normAtom ℝ q2 (N n)) (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q32)) q33
                                                                                                      have q35 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 1 q9))
                                                                                                      have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q34 q35
                                                                                                      have q39 := fun (q1 : ¬0 ≤ N n / κ n) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                        have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q30 q32) q37 q33 :); (Cash.Proof.hfalse q38 :)
                                                                                                      exact Classical.byContradiction q39))))
    (fun j => (s' j).trans (mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                            have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                            have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                            have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q3 q4
                                                            have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q5 hb
                                                            have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b' 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q8 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
                                                            have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b') (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAdd ℝ _ b b' _ _ _ (@Cash.Proof.normAtom ℝ q2 b)
                                                              (@Cash.Proof.normAtom ℝ q2 b') (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                              (@Cash.Proof.azl ℝ q2 Cash.Proof.z))) (Cash.Proof.right0 _ _ _ _ _ q7 q8)
                                                            have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                            have q13 := fun (q1 : ¬b' ≤ b + b') => have q10 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q9 (Cash.Proof.negLE _ _ _ q1) :);
                                                              (Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q6 q10 q11) :)
                                                            exact Classical.byContradiction q13)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                       have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (N n) 1 Cash.Proof.eps))
                                                                                                       have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (N n)) q3 q4
                                                                                                       have q6 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q5 (Npos n)
                                                                                                       have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                       let q9 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
                                                                                                       have q10 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                                                                                       have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q8 q10
                                                                                                       have q13 := fun (q7 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q11 q7
                                                                                                       let q15 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
                                                                                                       have q16 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                       have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q16
                                                                                                       have q18 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
                                                                                                       have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q17 q18
                                                                                                       have q21 := fun (q14 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q19 q14
                                                                                                       have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (κ n)))
                                                                                                       have q24 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q15)
                                                                                                       have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q3 q24
                                                                                                       have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 (κpos n)
                                                                                                       have q27 := @Cash.Proof.cLeaf ℝ q2 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                       have q29 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)) => Cash.Proof.hfalse
                                                                                                         (Cash.Proof.hadd _ _ _ _ _ q23 q26 q27)
                                                                                                       have q30 := Or.resolve_right (Or.imp q13 q21 (And.left q22)) q29
                                                                                                       have q31 := Cash.Proof.preL (N n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q9)
                                                                                                       have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                                       have q33 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (N n) 1 q9) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                       have q34 := Cash.Proof.normNeg _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ _
                                                                                                         (@Cash.Proof.normAtom ℝ q2 (N n)) (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q32)) q33
                                                                                                       have q35 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (N n) 1 q9))
                                                                                                       have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q34 q35
                                                                                                       have q39 := fun (q1 : ¬0 ≤ N n / κ n) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q36 (Cash.Proof.negLE _ _ _ q1) :);
                                                                                                         have q38 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q6 q30 q32) q37 q33 :); (Cash.Proof.hfalse q38 :)
                                                                                                       exact Classical.byContradiction q39))))
    (sub_lt_self _ (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        let q3 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
                        have q4 := Cash.Proof.preL (η n) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q3)
                        have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                        have q6 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (η n)) (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q5
                        have q7 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (η n) (κ n)) q6
                        have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (η n) 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q7 q8) (@Cash.Proof.azl ℝ _ _)
                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q12 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (η n) 1 Cash.Proof.eps))
                        have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (η n)) q11 q12
                        have q14 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q13 (ηpos n)
                        have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                        have q17 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                        have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 ((κ n)⁻¹)) q16 q17
                        have q20 := fun (q15 : 0 < (κ n)⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q18 q15
                        let q22 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
                        have q23 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q23
                        have q25 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)
                        have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q24 q25
                        have q28 := fun (q21 : κ n ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 q21
                        have q29 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 (κ n)))
                        have q31 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q22)
                        have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (κ n)) q11 q31
                        have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q32 (κpos n)
                        have q34 := @Cash.Proof.cLeaf ℝ q2 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q36 := fun (q30 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.leaf ⟨0, 1, 0⟩ q22)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q30 q33 q34)
                        have q37 := Or.resolve_right (Or.imp q20 q28 (And.left q29)) q36
                        have q38 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (η n) 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q40 := fun (q1 : ¬0 < η n / κ n) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q39 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10
                          (Cash.Proof.hmul _ _ _ _ _ q14 q37 q5) q38 :); (Cash.Proof.hfalse q39 :)
                        exact Classical.byContradiction q40) : 0 < η n / κ n))
  rw [temp] at diff
  obtain ⟨p,μ,near,maximal,val⟩ := diff
  have stay : μ .stay ≠ 0 := C.interior (K := K) μ (ηpos n) small (fun ν => by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := Chart.reservoir C K (η n)
     let q3 := Game.solo q2 (cold K) (Market.frozen C.P) ν
     let q4 := Game.solo q2 (cold K) (Market.frozen C.P) μ
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q7 := @Cash.Proof.normAtom ℝ q6 ((Nat.cast (date n))⁻¹)
     have q8 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
     have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q8) rfl
     have q10 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 D) q7 q9
     have q11 := Eq.trans (@Cash.Rules.div_rule ℝ q6 D (Nat.cast (date n))) q10
     let q12 := Game.solo q2 a (phase C c n) μ
     let q13 := q12 - q4
     let q14 := |q13|
     let q15 := Cash.Proof.pre q14 1 Cash.Proof.eps
     have q16 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q14) q16
     let q18 := Cash.Proof.pre D 1 (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)
     let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     have q20 := @Cash.Proof.ajs ℝ q6 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
     have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q11 q17 q20) (bd μ)
     let q22 := Game.solo q2 a (phase C c n) ν
     let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q24 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q24
     let q26 := Cash.Proof.pre q22 1 Cash.Proof.eps
     let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
     let q28 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
     have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q22) q25 (@Cash.Proof.ajs ℝ q6 q27 q28)
     have q30 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q31 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q32 := Cash.Proof.leaf ⟨0, 1, 0⟩ q26
     have q33 := @Cash.Proof.both ℝ _ q28 q27 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q32 Cash.Proof.z Cash.Proof.z Cash.Proof.z q30 q31 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q34 := @Cash.Proof.cLeaf ℝ q6 q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q35 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) q32 q28 q27 Cash.Proof.z Cash.Proof.z Cash.Proof.z q24 q34 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q36 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q29 q33) q35
     let q37 := q22 - q3
     let q38 := |q37|
     let q39 := Cash.Proof.pre q38 1 Cash.Proof.eps
     let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
     have q41 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q28 q40) q27
     have q42 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q40 q28) q41
     have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q38) q36 q42
     have q44 := @And.right (0 ≤ |q37|) (q37 ≤ |q37| ∧ -q37 ≤ |q37| ∧ (|q37| = q37 ∨ |q37| = -q37)) (@Cash.Rules.abs_rule ℝ q6 q37)
     have q45 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q43 (And.left (And.right q44))
     have q46 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
     have q47 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q6 10) q46
     let q48 := Cash.Proof.pre (η n) 1 Cash.Proof.eps
     have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q6 q48) rfl
     have q50 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (η n)) q47 q49
     have q51 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (η n) 10) q50
     let q52 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     let q54 := Cash.Proof.leaf ⟨1, 0, 9⟩ q48
     have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q51 (@Cash.Proof.ajs ℝ q6 q53 q54)
     have q56 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q58 := @Cash.Proof.both ℝ _ q54 q53 (Cash.Proof.leaf ⟨0, 1, 9⟩ q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) Cash.Proof.z Cash.Proof.z Cash.Proof.z q56 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) (Cash.Proof.normNeg _ _ _ q55 q58) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q62 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q63 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
     have q64 := @Cash.Proof.normNeg ℝ _ q38 q40 q63 (@Cash.Proof.normAtom ℝ q6 q38) q62
     have q65 := Cash.Proof.normSub _ _ _ _ _ q11 q64 (@Cash.Proof.ajs ℝ q6 q19 q63)
     have q66 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 (bd ν)
     let q67 := Market.spread C.P
     have q68 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre b' 1 Cash.Proof.eps)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q67 _ _ _ 1 q68) rfl
     have q70 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre b 1 Cash.Proof.eps)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q67 _ _ _ 1 q70) rfl
     have q72 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q67 1 (Cash.Proof.pre b' 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q67 1 (Cash.Proof.pre b 1 Cash.Proof.eps)))
     have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q67) (@Cash.Proof.normAdd ℝ _ b b' _ _ _ (@Cash.Proof.normAtom ℝ _ b) (@Cash.Proof.normAtom ℝ _ b') (@Cash.Proof.ajs ℝ _ _ _))
       (Cash.Proof.mulR _ _ _ _ _ _ q69 q71 q72)
     have q74 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (N n) _ _ _ 1 q74) rfl
     have q76 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (N n)) (@Cash.Proof.normAtom ℝ q6 ((κ n)⁻¹)) q75
     have q77 := Eq.trans (@Cash.Rules.div_rule ℝ q6 (N n) (κ n)) q76
     let q78 := Cash.Proof.pre (N n) 1 (Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps)
     have q79 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q78)
     have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q67 _ _ _ 1 q79) (@Eq.refl Bool true)
     have q81 := Cash.Proof.preL b' _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q78)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q67 _ _ _ 1 q81) (@Eq.refl Bool true)
     let q83 := Cash.Proof.pre b 1 q78
     let q84 := Cash.Proof.pre q67 1 q83
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
     let q86 := Cash.Proof.pre b' 1 q78
     let q87 := Cash.Proof.pre q67 1 q86
     let q88 := Cash.Proof.leaf ⟨1, 0, 0⟩ q87
     have q89 := Cash.Proof.mulL _ _ _ _ _ _ q80 q82 (@Cash.Proof.ajs ℝ q6 q85 q88)
     have q90 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q91 := @Cash.Rules.div_rule ℝ q6 (2 * D) (Nat.cast (date n))
     have q92 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre D 1 Cash.Proof.eps)
     have q93 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q92 rfl
     have q94 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 D) q93
     have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL D _ _ _ 1 q8) rfl
     have q96 := @Cash.Proof.normMul ℝ _ (2 * D) ((Nat.cast (date n))⁻¹) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre D 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast (date n))⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf
       ⟨2, 0, 0⟩ q18) q94 q7 q95
     have q97 := Cash.Proof.normAdd _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q73 q77 q89) (Eq.trans q91 q96) (@Cash.Proof.left1 ℝ _ q88 q85 _ _ _ (@Cash.Proof.aj ℝ _ q85 _) (@Cash.Proof.aj ℝ _ q88 _))
     have q98 := @Cash.Proof.cLeaf ℝ q6 q87 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q99 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q100 := @Cash.Proof.cLeaf ℝ q6 q18 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let q101 := Cash.Proof.leaf ⟨0, 2, 0⟩ q18
     have q102 := @Cash.Proof.both ℝ _ q85 (Cash.Proof.leaf ⟨2, 0, 0⟩ q18) (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q99 q100 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q103 := Cash.Proof.both _ _ _ _ _ _ _ q98 q102 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q104 := Cash.Proof.normSub _ _ _ _ _ q51 (Cash.Proof.normNeg _ _ _ q97 q103) (@Cash.Proof.aj ℝ _ q54 _)
     have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 err
     have q106 := @Cash.Proof.preL ℝ _ q67 Cash.Proof.eps q83 q83 1 (@Cash.Proof.epsL ℝ q6 q83)
     have q107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q106 (@Eq.refl Bool true)
     have q108 := @Cash.Proof.preL ℝ _ q67 Cash.Proof.eps q86 q86 1 (@Cash.Proof.epsL ℝ q6 q86)
     have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q108 (@Eq.refl Bool true)
     have q110 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q67 1 Cash.Proof.eps)) q85 q88 (Cash.Proof.node q88 q85) q107 q109
       (@Cash.Proof.ajs ℝ q6 q85 q88)
     have q111 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b' 1 Cash.Proof.eps))
     have q112 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 b) (@Cash.Proof.normAtom ℝ q6 b') q111
     have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
     have q114 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q79 rfl
     have q115 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q86) (Cash.Proof.leaf ⟨1, 0, 0⟩ q83)
     have q116 := Cash.Proof.normMul _ _ _ _ _ q112 q77 (Cash.Proof.mulL _ _ _ _ _ _ q113 q114 q115)
     have q117 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q67) q116 q110
     let q118 := Cash.Proof.pre q12 1 Cash.Proof.eps
     let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q118
     have q120 := @Cash.Proof.aj ℝ q6 q88 (Cash.Proof.node q85 q119)
     have q121 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q119 q85) q120
     have q122 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) q117 q121
     have q123 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q22) q31
     have q124 := Cash.Proof.normSub _ _ _ _ _ q122 q123 (@Cash.Proof.left1 ℝ _ q88 _ q32 _ _ (@Cash.Proof.left1 ℝ _ q85 q119 q32 _ _ (@Cash.Proof.ajs ℝ _ q119 q32) (@Cash.Proof.aj ℝ _ q85 _)) (@Cash.Proof.aj ℝ _ q88 _))
     have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (near ν)
     have q126 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normNeg ℝ _ q4 q53 _ (@Cash.Proof.normAtom ℝ q6 q4) q57) (@Cash.Proof.ajs ℝ _ q119 _)
     have q127 := @Cash.Proof.cLeaf ℝ q6 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q128 := @Cash.Proof.cLeaf ℝ q6 q118 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q119 q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q118) Cash.Proof.z Cash.Proof.z Cash.Proof.z q127 q128 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     let q130 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     have q131 := @Cash.Proof.aj ℝ q6 q130 (Cash.Proof.node q53 (Cash.Proof.leaf ⟨0, 1, 0⟩ q118))
     have q132 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q14) (Cash.Proof.normNeg _ _ _ q126 q129) q131
     have q133 := @And.right (0 ≤ |q13|) (q13 ≤ |q13| ∧ -q13 ≤ |q13| ∧ (|q13| = q13 ∨ |q13| = -q13)) (@Cash.Rules.abs_rule ℝ q6 q13)
     have q134 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q132 (And.left q133)
     have q135 := @Cash.Proof.left1 ℝ _ q32 q119 (Cash.Proof.leaf ⟨0, 1, 0⟩ q118) Cash.Proof.z q32 q128 (@Cash.Proof.azr ℝ q6 q32)
     have q136 := Cash.Proof.right1 _ _ _ _ _ q135 (@Cash.Proof.aj ℝ q6 q53 q32)
     let q137 := Cash.Proof.node q53 q32
     have q138 := Cash.Proof.left1 _ _ _ _ _ q136 (@Cash.Proof.aj ℝ q6 q85 q137)
     let q139 := Cash.Proof.node q85 q137
     have q140 := Cash.Proof.left1 _ _ _ _ _ q138 (@Cash.Proof.aj ℝ q6 q88 q139)
     have q141 := @Cash.Proof.aj ℝ q6 q130 (Cash.Proof.node q88 q139)
     have q142 := Cash.Proof.hadd _ _ _ _ _ q125 q134 (Cash.Proof.right1 _ _ _ _ _ q140 q141)
     have q143 := @Cash.Proof.cLeaf ℝ q6 q87 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q144 := @Cash.Proof.cLeaf ℝ q6 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q145 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) q101 q85 Cash.Proof.z q101 q144 (@Cash.Proof.azl ℝ q6 q101)
     have q146 := Cash.Proof.right0 _ _ _ _ _ q145 (@Cash.Proof.aj ℝ q6 q101 q137)
     let q147 := Cash.Proof.node q101 q137
     have q148 := Cash.Proof.both _ _ _ _ _ _ _ q143 q146 (@Cash.Proof.azl ℝ q6 q147)
     have q149 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q54 q130) q147
     have q150 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q54 q130) q148 q149
     have q151 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q105 q142 q150
     let q152 := Cash.Proof.node q63 q54
     have q153 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q63 q54) (@Cash.Proof.aj ℝ q6 q152 q130)
     have q154 := @Cash.Proof.aLeaf ℝ q6 q18 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
     let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     have q156 := Cash.Proof.right0 _ _ _ _ _ q154 (@Cash.Proof.aj ℝ q6 q155 q137)
     have q157 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q152 q130) (Cash.Proof.node q155 q137)
     have q158 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q66 q151 (Cash.Proof.both _ _ _ _ _ _ _ q153 q156 q157)
     have q159 := @Cash.Proof.cLeaf ℝ q6 q48 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
     have q160 := Cash.Proof.both _ _ _ _ _ _ _ q62 q159 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q161 := @Cash.Proof.right0 ℝ _ q152 q130 (Cash.Proof.node q40 (Cash.Proof.leaf ⟨0, 1, 9⟩ q48)) Cash.Proof.z q130 q160 (@Cash.Proof.azl ℝ q6 q130)
     have q162 := Cash.Proof.both _ _ _ _ _ _ _ q127 q31 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q163 := Cash.Proof.right1 _ _ _ _ _ q162 (@Cash.Proof.azr ℝ q6 q155)
     have q164 := Cash.Proof.both _ _ _ _ _ _ _ q161 q163 (@Cash.Proof.aj ℝ q6 q130 q155)
     have q167 := fun (q1 : ¬q3 ≤ q4 + η n / 10) => have q60 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q59 (@Cash.Proof.negLE ℝ _ q3 _ q1) :); have q61 := (Cash.Proof.hadd _ _ _ _ _ q45 q60 (@Cash.Proof.both ℝ _ _ q27 _ _ _ _ _
       (@Cash.Proof.both ℝ _ q28 q40 _ _ _ _ _ q30 (@Cash.Proof.aj ℝ _ q40 _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.ajs ℝ _ q27 _) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q165 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q61 q158 q164 :); have q166 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q165 (@Cash.Proof.both ℝ _ _ q19 q130 q155 _ _ _ (@Cash.Proof.cLeaf ℝ _ q15 _ _
       (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q166 :)
     exact Classical.byContradiction q167))
  refine ⟨p,C.sound a p (ηpos n).le (μ.maximal maximal stay), ?_⟩
  rw [← Listing.play, ← Listing.play]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Game.play (Listing.game C n l) (Air.ticket a p)
   let q3 := Game.play (Listing.game C n l') (Air.ticket a p)
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre (κ n) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q7
   have q9 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
   have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q8 q9
   have q12 := fun (q4 : κ n = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q10 q4
   let q14 := Cash.Proof.pre (κ n)⁻¹ 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) (@Cash.Proof.normAtom ℝ q5 ((κ n)⁻¹)) q16
   have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (κ n) 1 q14) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q17 q18) (@Cash.Proof.aj ℝ _ _ _)
   have q21 := fun (q13 : κ n * (κ n)⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q19 q13
   have q22 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 (κ n)))
   have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q25 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q6)
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q24 q25
   have q27 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q26 (κpos n)
   have q28 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := fun (q23 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q23 q27 q28)
   have q31 := Or.resolve_left (Or.imp q12 q21 (And.right (And.right q22))) q30
   let q32 := Cash.Proof.pre (η n) 1 Cash.Proof.eps
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q32) rfl
   have q34 := Cash.Proof.preR (η n) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q14)
   have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (κ n) _ _ _ 1 q34) rfl
   have q36 := Cash.Proof.mulL _ _ _ _ _ _ q33 q35 (@Cash.Proof.ajs ℝ _ _ _)
   let q37 := Cash.Proof.pre (baseline C K n) 1 Cash.Proof.eps
   have q38 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q37)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q38 rfl
   let q40 := Game.pot (Chart.reservoir C K (η n)) (Listing.game C n l) a (phase C c n)
   let q41 := Cash.Proof.pre q40 1 Cash.Proof.eps
   have q42 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q41)
   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q42 (@Eq.refl Bool true)
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (κ n) 1 q37)
   let q45 := Cash.Proof.pre (κ n) 1 q41
   let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
   have q47 := Cash.Proof.mulR _ _ _ _ _ _ q39 q43 (@Cash.Proof.ajs ℝ q5 q44 q46)
   have q48 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl))
     (@Cash.Proof.ajs ℝ _ _ _)) q47
   let q49 := Game.pot (Chart.reservoir C K (η n)) (Listing.game C n l') a (phase C c n)
   let q50 := Cash.Proof.pre q49 1 Cash.Proof.eps
   have q51 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q50)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 (@Eq.refl Bool true)
   let q53 := Cash.Proof.pre (κ n) 1 q50
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q55 := Cash.Proof.mulR _ _ _ _ _ _ q39 q52 (@Cash.Proof.ajs ℝ q5 q44 q54)
   have q56 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (baseline C K n)) q56
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q50
   have q59 := @Cash.Proof.ajs ℝ q5 q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q37)
   have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q49) q57 q59
   have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q60 q55
   have q62 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (κ n) 1 q37) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q65 := Cash.Proof.normSub _ _ _ _ _ q48 (Cash.Proof.normNeg _ _ _ q61 q64) (@Cash.Proof.both ℝ _ q46 q44 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q46 _) q63 (@Cash.Proof.azr ℝ _ _))
   let q66 := Cash.Proof.pre q2 1 Cash.Proof.eps
   have q67 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q66)
   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 (@Eq.refl Bool true)
   have q69 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) (@Cash.Proof.normAtom ℝ q5 q2) q68
   let q70 := Cash.Proof.pre q3 1 Cash.Proof.eps
   have q71 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q70)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q71 (@Eq.refl Bool true)
   have q73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) (@Cash.Proof.normAtom ℝ q5 q3) q72
   let q74 := Cash.Proof.pre (κ n) 1 q70
   have q75 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q76 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q73 q75) (@Cash.Proof.aj ℝ _ _ _)
   have q77 := Cash.Proof.normAdd _ _ _ _ _ q76 (@Cash.Proof.normAtom ℝ q5 (η n)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   let q78 := Cash.Proof.pre (κ n) 1 q66
   have q79 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q80 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q81 := @Cash.Proof.cLeaf ℝ q5 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q82 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
   let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q32
   have q84 := @Cash.Proof.both ℝ _ q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) (Cash.Proof.leaf ⟨1, 0, 0⟩ q74) q83 Cash.Proof.z Cash.Proof.z Cash.Proof.z q80 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q85 := Cash.Proof.both _ _ _ _ _ _ _ q79 q84 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q86 := Cash.Proof.normSub (book C a c l n - κ n * (q49 - baseline C K n)) _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q77 q85) (@Cash.Proof.aj ℝ _ _ _)
   have q88 := @Cash.Proof.cLeaf ℝ q5 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q90 := @Cash.Proof.normNeg ℝ _ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q70) q89 (@Cash.Proof.normAtom ℝ q5 q3) q88
   have q91 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) q89
   have q92 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q90 q91
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q71 rfl
   have q94 := @Cash.Proof.ajs ℝ q5 q82 (Cash.Proof.leaf ⟨1, 0, 0⟩ q78)
   have q95 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q92 (Cash.Proof.mulR _ _ _ _ _ _ q93 q68 q94)
   have q96 := Cash.Proof.preL (η n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q14)
   have q97 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
   have q98 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (η n)) (@Cash.Proof.normAtom ℝ q5 ((κ n)⁻¹)) q97
   have q99 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (η n) (κ n)) q98
   let q100 := Cash.Proof.pre (η n) 1 q14
   have q101 := @Cash.Proof.cLeaf ℝ q5 q100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := @Cash.Proof.cLeaf ℝ q5 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
   have q104 := @Cash.Proof.normNeg ℝ _ q49 q58 q103 (@Cash.Proof.normAtom ℝ q5 q49) q102
   let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q106 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q40) q104 (@Cash.Proof.ajs ℝ q5 q105 q103)
   have q107 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.node q103 q105) (Cash.Proof.leaf ⟨0, 1, 0⟩ q100)
   have q108 := Cash.Proof.normSub _ _ _ _ _ q106 (Cash.Proof.normNeg _ _ _ q99 q101) q107
   have q109 := Cash.Proof.preL (κ n) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q100)
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q109 rfl
   have q111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q51 rfl
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q53
   have q113 := Cash.Proof.mulR _ _ _ _ _ _ q111 q43 (@Cash.Proof.aj ℝ q5 q112 q46)
   let q114 := Cash.Proof.pre (κ n) 1 q100
   have q115 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114) (Cash.Proof.node q112 q46)
   have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (κ n)) q108 (Cash.Proof.mulR _ _ _ _ _ _ q110 q113 q115)
   have q117 := @Cash.Proof.cLeaf ℝ q5 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.cLeaf ℝ q5 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q119 := @Cash.Proof.cLeaf ℝ q5 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := @Cash.Proof.both ℝ _ q112 q46 q54 (Cash.Proof.leaf ⟨0, 1, 0⟩ q45) Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q121 := Cash.Proof.both _ _ _ _ _ _ _ q120 q117 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q122 := Cash.Proof.normSub _ _ _ _ _ q95 (Cash.Proof.normNeg _ _ _ q116 q121) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q82 _ _ _ (@Cash.Proof.ajs ℝ _ q82 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 (@mul_le_mul_of_nonneg_left ℝ _ _ _ _ _ _ (@IsOrderedRing.toPosMulMono ℝ _ _ Real.instIsOrderedRing) val (@LT.lt.le ℝ _ _ _ (κpos n)))
   have q124 := @Cash.Proof.cLeaf ℝ q5 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q125 := Cash.Proof.leaf ⟨1, 0, 0⟩ q114
   have q126 := Cash.Proof.right1 _ _ _ _ _ q75 (@Cash.Proof.azr ℝ q5 q125)
   have q127 := Cash.Proof.left0 _ _ _ _ _ q126 (@Cash.Proof.aj ℝ q5 q125 q83)
   have q128 := Cash.Proof.both _ _ _ _ _ _ _ q124 q127 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q125 q83))
   have q129 := Cash.Proof.both _ _ _ _ _ _ _ q120 q128 (@Cash.Proof.azl ℝ q5 (Cash.Proof.node q125 q83))
   have q131 := fun (q1 : ¬book C a c l n - book C a c l' n ≤ κ n * q2 - κ n * q3 + η n) => have q87 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q86 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q130 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q31 q36) (Cash.Proof.hadd _ _ _ _ _ q87 q123 q129) (@Cash.Proof.both ℝ _ _ _ q125 q83 _ _ _ q117 q81 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q130 :)
   exact Classical.byContradiction q131)

omit [NumberField K] in
lemma local_nonempty {a : Air K} {c} (hc : 0 ≤ c) (n) : Nonempty (LocalPrice C a c n) := by
  let k : Temp C.P := ⟨C.P.μ,C.P.μpos.le,le_rfl⟩
  let G := Game.zero C.Site K
  obtain ⟨p,_⟩ := G.winner G a k
  let d := (c / date n) / k.val
  have hk : 0 < k.val := C.P.μpos
  unfold LocalPrice
  rw [← show d * k.val = c / date n from div_mul_cancel₀ _ hk.ne']
  exact ⟨p.scale (div_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 : ℝ := Nat.cast (date n)
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                  have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q5 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre c 1 Cash.Proof.eps))
                                  have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) q4 q5
                                  have q7 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q6 hc
                                  have q10 := fun (q8 : 0 ≤ q2⁻¹) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q8
                                  have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) q12
                                  have q14 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                  have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q13 q14
                                  have q17 := fun (q11 : q2 < 0) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q15 q11
                                  have q18 := Or.imp q10 q17 (And.left (@Cash.Rules.inv_rule ℝ q3 q2))
                                  have q20 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q3)
                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (date n))
                                  have q23 := fun (q19 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q19 q21 q20)
                                  have q24 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)
                                  have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL c _ _ _ 1 q24) rfl
                                  have q26 := Cash.Proof.hmul _ _ _ _ _ q7 (Or.resolve_right q18 q23) q25
                                  have q27 := Eq.trans (@Cash.Rules.div_rule ℝ q3 c q2) (@Cash.Proof.normMul ℝ _ c _ _ _ _ (@Cash.Proof.normAtom ℝ q3 c) (@Cash.Proof.normAtom ℝ _ _) q25)
                                  have q28 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre c 1 (Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q27 q28) (@Cash.Proof.azl ℝ _ _)
                                  have q32 := fun (q1 : ¬0 ≤ c / q2) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q31 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q26 q30 q28 :);
                                    (Cash.Proof.hfalse q31 :)
                                  exact Classical.byContradiction q32)) hk.le)⟩

end OAI.NumberTheory.RankCircuits.PF
