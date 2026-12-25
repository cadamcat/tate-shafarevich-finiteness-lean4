-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Pad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

namespace Step

variable (K T) [Angular P] {g : ℝ}

lemma compact (hg : 1 ≤ g) (x : Desk P α) (l : Line) (f : α → Pad (exp g)) :
    ∃ y, Step K T x y id (exp (-g)) ∧ Barrier T y l (-exp (32*g)) f := by
  obtain ⟨y,k,b⟩ := Barrier.buy T x l (-exp (32*g)) f
  exact ⟨y,(k.mono (Pad.compact_cost hg)).vertical,b⟩

lemma split [Grading P] (hg : 1 ≤ g) (x : Desk P α) (l : Line)
    (f : α → Pad (exp g)) (t : ℝ) :
    ∃ y : Desk P (Pad (exp (8*g)) × α),
      Step K T x y Prod.snd (exp (-g)) ∧
      Barrier T y l (t + exp (-32*g)) Prod.fst ∧
      Barrier T y (-l) (-t + exp (-32*g)) (fun a => Pad.sub (f a.2) a.1) := by
  have := Pad.ne (exp_pos (8*g)).le
  obtain ⟨p,k⟩ := Debit.fresh x (Pad (exp (8*g)))
  obtain ⟨q,m,a'⟩ := Barrier.buy T p l (t + exp (-32*g)) Prod.fst
  obtain ⟨y,n,b⟩ := Barrier.buy T q (-l) (-t + exp (-32*g)) (fun j => Pad.sub (f j.2) j.1)
  have a : Barrier T y l (t + exp (-32*g)) Prod.fst := a'.carry (n.carry.comp Prod.fst)
  refine ⟨y,(((k.post m).post n).mono (Pad.split_cost hg t)).step ?_,a,b⟩

  intro v s h frozen
  have z : s.u.Frozen h (Pad.read K ∘ Prod.fst ∘ s.sym) := by
    refine s.u.frozen_split h _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                       have qq6 := fun (qq1 : ¬-(-t + rexp (-32 * g)) < t + rexp (-32 * g)) => have qq3 : ((t + rexp (-32 * g)) : ℝ) ≤ (-(-t + rexp (-32 * g))) := ((not_lt.mp qq1) :);
                                         have qq4 : (0 : ℝ) < (rexp (-32 * g)) := ((exp_pos (-32 * g)) :); (lt_irrefl _ (by linear_combination qq3 + 2 * qq4 : (0 : ℝ) < 0) :)
                                       exact Classical.byContradiction qq6)) (a.slope s _) (b.slope s (Pad.read K)) ?_
    convert frozen.comp (Pad.read K ∘ f) using 1
    ext
    simp [Pad.read_sub]
  exact fun _ _ e => Prod.ext (Pad.inj (z e)) (frozen e)

private lemma tame (L : Finset Line) {a : ℝ} (ha : 0 < a) (x : Desk P α) :
    ∃ y, Step K T x y id a ∧ ∀ l ∈ L, ∃ t, Barrier T y l t id := by
  have := x.finite
  induction L using Finset.induction generalizing a with
  | empty => exact ⟨x,Step.refl.mono ha.le,by simp⟩
  | @insert l L _ ih =>
    obtain ⟨z,k,h⟩ := ih (half_pos ha)
    obtain ⟨t,tp,large⟩ : ∃ t : ℝ, 0 < t ∧ log (Nat.card α) ≤ t * (a/2) :=
      ⟨max 1 (log (Nat.card α) / (a/2)),by (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            have q4 := @Cash.Rules.max_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) 1 (log (Nat.cast (Nat.card α)) / (a / 2))
                                            have q7 := fun (q1 : ¬0 < max 1 (log (Nat.cast (Nat.card α)) / (a / 2))) => have q3 : ((max 1 (log (Nat.cast (Nat.card α)) / (a / 2))) : ℝ) ≤ 0 := ((not_lt.mp q1) :);
                                              have q5 : (1 : ℝ) ≤ (max 1 (log (Nat.cast (Nat.card α)) / (a / 2))) := ((And.left q4) :); (lt_irrefl _ (by linear_combination q3 + q5 : (0 : ℝ) < 0) :)
                                            exact Classical.byContradiction q7),by (set_option backward.isDefEq.respectTransparency false in
                                                                                    let q2 := log (Nat.cast (Nat.card α))
                                                                                    have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                    let q4 := a / 2
                                                                                    let q5 := q2 / q4
                                                                                    let q6 := max 1 q5
                                                                                    let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                    let q8 := q4⁻¹
                                                                                    let q9 := Cash.Proof.pre q8 1 Cash.Proof.eps
                                                                                    have q10 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                                                                    have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                                                    have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 q8) q11
                                                                                    let q13 := Cash.Proof.pre q2 1 q9
                                                                                    have q14 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                    have q15 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q2 q4) q12) q14
                                                                                    let q16 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                                                    have q17 := @Cash.Proof.ajs ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                                                    have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) q15 q17
                                                                                    have q19 := @And.right (1 ≤ max 1 q5) (q5 ≤ max 1 q5 ∧ (max 1 q5 = 1 ∨ max 1 q5 = q5)) (@Cash.Rules.max_rule ℝ q7 1 q5)
                                                                                    have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (And.left q19)
                                                                                    have q22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                                    have q23 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q22
                                                                                    let q24 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                                                    have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q24) rfl
                                                                                    have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) q23 q25
                                                                                    have q27 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                    have q28 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 a 2) q26) q27
                                                                                    let q29 := Cash.Proof.leaf ⟨0, 1, 1⟩ q24
                                                                                    have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q28 (@Cash.Proof.azl ℝ q7 q29)
                                                                                    have q32 := fun (q21 : q4 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q30 q21
                                                                                    have q34 := Cash.Proof.preL a _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q9)
                                                                                    have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q34 rfl
                                                                                    have q36 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 a 2) q26) (@Cash.Proof.normAtom ℝ q7 q8) q35
                                                                                    let q37 := Cash.Proof.pre a 1 q9
                                                                                    have q38 := @Cash.Proof.cLeaf ℝ q7 q37 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                    have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q36 q38) (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q41 := fun (q33 : q4 * q8 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q39 q33
                                                                                    have q42 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
                                                                                    have q44 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                                                                    have q45 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                                                                                    have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 a) q44 q45
                                                                                    have q47 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q46 ha
                                                                                    have q48 := Cash.Proof.hmul _ _ _ _ _ q47 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q25
                                                                                    have q49 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                                    have q51 := fun (q43 : Cash.Proof.Holds Cash.Proof.Kind.eq q29) => have q50 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q43 q48 q49 :);
                                                                                      (Cash.Proof.hfalse q50 :)
                                                                                    have q52 := Or.resolve_left (Or.imp q32 q41 (And.right (And.right q42))) q51
                                                                                    have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q37) (@Eq.refl Bool true)
                                                                                    have q54 := Cash.Proof.preR q6 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q37)
                                                                                    have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q54 (@Eq.refl Bool true)
                                                                                    let q56 := Cash.Proof.leaf ⟨0, 1, 1⟩ q37
                                                                                    let q57 := Cash.Proof.pre q6 1 q37
                                                                                    let q58 := Cash.Proof.leaf ⟨1, 0, 1⟩ q57
                                                                                    have q59 := Cash.Proof.mulR _ _ _ _ _ _ q53 q55 (@Cash.Proof.ajs ℝ q7 q56 q58)
                                                                                    have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                                    have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q16) (@Eq.refl Bool true)
                                                                                    let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
                                                                                    have q63 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q62
                                                                                    have q64 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58
                                                                                    have q65 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q58) (Cash.Proof.node q56 q62)
                                                                                    have q66 := Cash.Proof.both _ _ _ _ _ _ _ q64 (@Cash.Proof.ajs ℝ q7 q62 q56) q65
                                                                                    have q67 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q60 q61 q63) q59 q66
                                                                                    have q68 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q24)
                                                                                    have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q68 (@Eq.refl Bool true)
                                                                                    have q70 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q6) (Eq.trans (@Cash.Rules.div_rule ℝ q7 a 2) q26) q69
                                                                                    have q71 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q6 1 q24) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                                                    have q72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) (Cash.Proof.normNeg _ _ _ q70 q71) (@Cash.Proof.aj ℝ _ _ _)
                                                                                    have q76 := fun (q74 : 0 < q8) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8)
                                                                                      (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q74
                                                                                    have q79 := fun (q77 : q4 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 q77
                                                                                    have q82 := fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.ge q29) => have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q48 q49 :);
                                                                                      (Cash.Proof.hfalse q81 :)
                                                                                    have q83 := Or.resolve_right (Or.imp q76 q79 (And.left q42)) q82
                                                                                    have q84 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (Cash.Proof.preL q6 _ _ _ 1 q34) (@Eq.refl Bool true)
                                                                                    let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                                                    let q86 := Cash.Proof.leaf ⟨0, 1, 1⟩ q57
                                                                                    have q87 := Cash.Proof.mulL _ _ _ _ _ _ q11 q84 (@Cash.Proof.ajs ℝ q7 q85 q86)
                                                                                    have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                                                                    have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q37) rfl
                                                                                    let q90 := Cash.Proof.leaf ⟨1, 0, 1⟩ q37
                                                                                    have q91 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90
                                                                                    have q92 := Cash.Proof.heqMul _ _ _ q52 (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q91)
                                                                                    have q93 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q86
                                                                                    have q94 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q86) (Cash.Proof.node q90 q85)
                                                                                    have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 (@Cash.Proof.aj ℝ q7 q90 q85) q94
                                                                                    have q99 := fun (q1 : ¬q2 ≤ q6 * q4) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (@Cash.Proof.negLE ℝ _ q2 _ q1) :);
                                                                                      have q96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q92 (Cash.Proof.hmul _ _ _ _ _ q73 q83 q87) q95 :);
                                                                                      have q97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q52 q67) q96 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                      (@Cash.Proof.both ℝ _ _ q58 _ q86 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q57 _ _ (@Eq.refl Bool true))
                                                                                      (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.both ℝ _ q56 q62 q90 q85 _ _ _ (@Cash.Proof.cLeaf ℝ _ q37 _ _ (@Eq.refl Bool true))
                                                                                      (@Cash.Proof.ajs ℝ _ q62 q85) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q98 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q97
                                                                                      (@Cash.Proof.both ℝ _ _ _ q85 q62 _ _ _ (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true))
                                                                                      (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :); (Cash.Proof.hfalse q98 :)
                                                                                    exact Classical.byContradiction q99)⟩
    obtain ⟨y,n,b⟩ := Barrier.buy T z l (-t) id
    have pay : Barrier.fee (-t) * log (Nat.card α) ≤ a/2 := by
      (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
       let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
       have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
       have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q4 q6
       have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 tp
       have q9 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q4 q9
       have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q10 ha
       have q12 := Cash.Proof.preR a _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
       have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 rfl
       have q14 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps)
       have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
       have q16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.normAtom ℝ q3 (t⁻¹)) q15
       have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Barrier.fee (-t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Barrier.fee (-t))) q17
       have q19 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Barrier.fee (-t)) 1 Cash.Proof.eps))
       have q20 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 1 t) q16) q18 q19
       have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (Barrier.cheap tp)
       have q22 := Cash.Proof.preR (Barrier.fee (-t)) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q5)
       have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL a _ _ _ 1 q22) (@Eq.refl Bool true)
       have q24 := Cash.Proof.preL a _ _ _ 1 (Cash.Proof.preL t _ _ _ 1 q14)
       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
       have q26 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre (Barrier.fee (-t)) 1 q5))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps))))
       have q27 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q8 q11 q13) q21 (Cash.Proof.mulR _ _ _ _ _ _ q23 q25 q26)
       have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
       have q29 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 2) q28
       have q30 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps)
       have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q30 rfl
       have q32 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q29 q31
       have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q12 rfl
       have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (Eq.trans (@Cash.Rules.div_rule ℝ q3 a 2) q32) q33
       have q35 := @Cash.Proof.normAtom ℝ q3 (log (Nat.cast (Nat.card α)))
       have q36 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q37 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre a 1 q5)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps))
       have q38 := Cash.Proof.normSub _ _ _ _ _ q34 (Cash.Proof.normNeg _ _ _ q35 q36) q37
       have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 large
       have q40 := Cash.Proof.preL (Barrier.fee (-t)) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q5)
       have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR a _ _ _ 1 q40) (@Eq.refl Bool true)
       have q42 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps)
       have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL (Barrier.fee (-t)) _ _ _ 1 q42) rfl
       have q44 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Barrier.fee (-t)) 1 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre
         (Barrier.fee (-t)) 1 q5)))
       have q45 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Barrier.fee (-t))) q4 (@Cash.Proof.azr ℝ _ _)) (@Barrier.fee_pos (-t))
       have q46 := Cash.Proof.hmul _ _ _ _ _ q45 q39 (Cash.Proof.mulR _ _ _ _ _ _ q43 q41 q44)
       have q47 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre a 1 (Cash.Proof.pre (Barrier.fee (-t)) 1 q5))
       have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q47 (@Eq.refl Bool true)
       have q49 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Barrier.fee (-t)) 1 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps))
       have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q49 (@Eq.refl Bool true)
       have q51 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre (Barrier.fee (-t)) 1 q5))) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Barrier.fee (-t)) 1 (Cash.Proof.pre (log (Nat.cast
         (Nat.card α))) 1 Cash.Proof.eps)))
       have q52 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q46 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q48 q50 q51)
       have q53 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
       have q54 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q3 a 2) q32) q53
       have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Barrier.fee (-t)) _ _ _ 1 q42) rfl
       have q56 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Barrier.fee (-t))) q35 q55
       have q57 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Barrier.fee (-t)) 1 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
       have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q30 rfl
       have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q49 rfl
       have q61 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Barrier.fee (-t)) 1 (Cash.Proof.pre (log (Nat.cast (Nat.card α))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
       have q65 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q65
       have q67 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
       have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q66 q67
       have q70 := fun (q64 : t = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q68 q64
       have q72 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
       have q73 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q14) rfl
       have q74 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normAtom ℝ q3 (t⁻¹)) q73
       have q75 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps)))
       have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q74 q72) q75
       have q78 := fun (q71 : t * t⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q76 q71
       have q79 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 t))
       have q81 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
       have q83 := fun (q80 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q80 q8 q81)
       have q84 := Or.resolve_left (Or.imp q70 q78 (And.right (And.right q79))) q83
       have q85 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps)
       have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
       have q87 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps))
       have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR a _ _ _ 1 q87) rfl
       have q89 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 (Cash.Proof.pre t 1 (Cash.Proof.pre t⁻¹ 1 Cash.Proof.eps))))
       have q90 := Cash.Proof.heqMul _ _ _ q84 (Cash.Proof.mulL _ _ _ _ _ _ q86 q88 q89)
       have q93 := fun (q1 : ¬Barrier.fee (-t) * log (Nat.cast (Nat.card α)) ≤ a / 2) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q56 q54 q57) (Cash.Proof.negLE _ _ _ q1) :);
         have q62 := (Cash.Proof.hmul _ _ _ _ _ q58 (@Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q60 q59 q61) :); have q63 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q52 q62
         (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
         have q91 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q63 q90 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
         (@Cash.Proof.aj ℝ _ _ _)) :); have q92 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q27 q91 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _
         (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) :); (Cash.Proof.hfalse q92 :)
       exact Classical.byContradiction q93)
    refine ⟨y,(k.trans n.vertical).mono (by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q5 := fun (q1 : ¬a / 2 + Barrier.fee (-t) * log (Nat.cast (Nat.card α)) ≤ a) => have q3 : (a : ℝ) < (a / 2 + Barrier.fee (-t) * log (Nat.cast (Nat.card α))) := ((not_le.mp q1) :);
                                               (lt_irrefl _ (by linear_combination pay + q3 : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q5)), ?_⟩
    intro l' hl
    rcases Finset.mem_insert.mp hl with rfl|hl
    · exact ⟨_,b⟩
    · obtain ⟨t',b'⟩ := h _ hl
      exact ⟨_,b'.carry n.carry⟩

lemma ground (x : Desk P α) {a : ℝ} (ha : 0 < a) :
    ∃ y, Step K T x y id a ∧ ∀ v (s : Station K T y v), s.Safe s.sym := by
  let := Fintype.ofFinite Line
  have := x.finite
  obtain ⟨y,k,h⟩ := tame K T Finset.univ ha x
  refine ⟨y,k,?_⟩
  intro v s f i hi l
  obtain ⟨t,b⟩ := h l (Finset.mem_univ _)
  simpa only [mul_zero] using! b.mark s f hi

end Step

end OAI.NumberTheory.RankCircuits.Sharp
