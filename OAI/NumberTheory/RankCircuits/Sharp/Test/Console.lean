-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Station

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

namespace Station

variable {x : Desk P α} {v : FinPlace F} {Ω : Type}
    (s : Station K T x v)

def Safe (g : s.Sym → Ω) :=
  ∀ f : Ω → K, s.u.R.Rooted (s.u.tune (f ∘ g))

def watch (g : s.Sym → Ω) (hg : s.Safe g) : Watch K Ω where
  R := s.u.R
  e := s.u.tune.comp (AlgHom.pi fun a => Pi.evalAlgHom _ _ (g a))
  pos f := s.u.tune_pos (f ∘ g)
  root f := hg f

end Station

variable (K T)

/-- Game, and guarantee for finalizing any task:
pick a tape reading the operational label from the final desk
symbol, so every continuation station occurs in the winning scope. -/
structure Console (x : Desk P α) where
  G : Game K
  [live : G.Live]
  base : G.Ω → α
  section_ : ∃ r, base ∘ r = id
  play {a b : ℝ} {task : G.Scope → Prop} :
    a < b → G.Win a task →
      ∃ (β : Type) (y : Desk P β) (r : β → G.Ω) (U : G.Scope),
      Step K T x y (base ∘ r) b ∧ task U ∧
      ∀ v (s : Station K T y v), ∃ h, s.watch (r ∘ s.sym) h ∈ U

attribute [instance] Console.live

variable (P) in
/-- Supply of consoles. -/
def Games : Prop :=
  ∀ {α : Type} (x : Desk P α), Nonempty (Console K T x)

variable {K T}

/-- Batch of lane tasks with common budget. -/
lemma Console.lanes {x : Desk P α} (c : Console K T x) {N : Type} [Fintype N]
    {budget : ℝ} {task : N → c.G.Scope → Prop}
    (h : ∀ i, c.G.Win (0.9 * budget) (task i)) (hb : 0 < budget) :
    ∃ (β : Type) (y : Desk P β) (r : β → c.G.Ω) (U : c.G.Scope),
      Step K T x y (c.base ∘ r) (Fintype.card N * budget) ∧
      (∀ i, task i U) ∧
      (∀ _ : N, ∀ v (s : Station K T y v), ∃ h, s.watch (r ∘ s.sym) h ∈ U) := by
  rcases isEmpty_or_nonempty N with empty|ne
  · obtain ⟨r,e⟩ := c.section_
    exact ⟨α,x,r,∅,by rw [e,Fintype.card_eq_zero,Nat.cast_zero,zero_mul]; exact Step.refl,
      isEmptyElim, isEmptyElim⟩
  obtain ⟨β,y,r,U,k,t,p⟩ := c.play (b := Fintype.card N * budget)
    (by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1
         let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         have q3 := @Cash.Proof.normAtom ℝ q2 (Nat.cast (Fintype.card N))
         have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
         have q5 := @Cash.Rules.div_rule ℝ q2 (Nat.cast 9) ((10 ^ 1 : ℝ) :)
         have q6 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q2 10)
         have q7 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
         have q8 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 0⟩) (⟨1, 0, 9⟩) (⟨9, 0, 9⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
         have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q2 9) (Cash.Proof.invConst _ _ _ q6 q7) q8
         have q10 := Eq.trans (@Cash.Rules.decimalNeg ℝ q2 9 1) (Eq.trans q5 q9)
         have q11 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre budget 1 Cash.Proof.eps)
         have q12 := Cash.Proof.mLeaf _ _ _ (⟨9, 0, 9⟩) (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) q11 rfl
         have q13 := Cash.Proof.normMul _ _ _ _ _ q10 (@Cash.Proof.normAtom ℝ q2 budget) q12
         have q14 := Cash.Proof.preL (Nat.cast (Fintype.card N)) _ _ _ 1 q11
         have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (⟨9, 0, 9⟩) q14 rfl
         have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
         have q17 := Cash.Proof.normMul _ _ _ _ _ q3 (@Cash.Proof.normAtom ℝ q2 budget) q16
         have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Fintype.card N)) 1 (Cash.Proof.pre budget 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q19 := @Cash.Proof.aLeaf ℝ q2 (Cash.Proof.pre (Nat.cast (Fintype.card N)) 1 (Cash.Proof.pre budget 1 Cash.Proof.eps)) (⟨9, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) rfl
         have q20 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normMul _ _ _ _ _ q3 q13 q15) (Cash.Proof.normNeg _ _ _ q17 q18) q19
         have q22 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
         have q23 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normNatZero ℝ q2) (@Cash.Proof.normOne ℝ q2) q22
         have q24 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have q25 := Cash.Proof.normNeg (Cash.Proof.node (Nat.cast 0) Cash.Proof.eps) _ _ q23 q24
         have q26 := Cash.Proof.normSub _ _ _ _ _ q3 q25 (@Cash.Proof.ajs ℝ _ _ _)
         have q27 := @Cash.Proof.sendGap ℝ q2 ℕ (Cash.embeddingNat ℝ) 0 (Fintype.card N) rfl (@Fintype.card_pos _ _ ne)
         have q28 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (Cash.Proof.certify _ _ _ _ q26 q27) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q24 (@Cash.Proof.azl ℝ _ _))
         have q29 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
         have q30 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre budget 1 Cash.Proof.eps))
         have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 budget) q29 q30
         have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 hb
         have q33 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q28 q32 q16
         have q34 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (Nat.cast (Fintype.card N)) 1 (Cash.Proof.pre budget 1 Cash.Proof.eps))
         have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q34 (@Eq.refl Bool true)
         have q36 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q33 (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 9⟩) rfl) q35
         have q38 := fun (q1 : ¬Nat.cast (Fintype.card N) * (0.9 * budget) < Nat.cast (Fintype.card N) * budget) => have q21 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
           have q37 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q21 q36 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q37 :)
         exact Classical.byContradiction q38)) (Game.Win.batch h)
  exact ⟨β,y,r,U,k,t,fun _ => p⟩

end OAI.NumberTheory.RankCircuits.Sharp
