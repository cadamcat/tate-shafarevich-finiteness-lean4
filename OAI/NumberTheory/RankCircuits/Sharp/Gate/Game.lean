-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Boxes
public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- A test of signals on Ω, evaluating to forward, rooted elements
of a spectral ring. -/
structure Watch (K : Type) [Field K] (Ω : Type) where
  R : Stage K
  e : (Ω → K) →ₐ[K] R.A
  pos x : R.Pos (e x)
  root x : R.Rooted (e x)

/-- Finite programs, which can expend resources to constrain the set
of possible tests. -/
structure Game (K : Type) [Field K] where
  Ω : Type
  State : Type 1
  sees : State → Set (Watch K Ω)
  Step : State → State → ℝ → Prop
  narrower {s t c} : Step s t c → sees t ⊆ sees s
  refl s : Step s s 0
  mono {s t b c} : Step s t b → b ≤ c → Step s t c
  add {s t u b c} : Step s t b → Step t u c → Step s u (b+c)

open Real

namespace Game

variable {K : Type} [Field K] {G : Game K}

abbrev Signal (G : Game K) := G.Ω → K

abbrev Scope (G : Game K) := Set (Watch K G.Ω)

/-- A task solvable at cost `c`.
The desired predicate on the final scope is understood to be
persistent (passes to smaller scopes); we include this requirement
in the definition. -/
def Win (G : Game K) (c : ℝ) (P : G.Scope → Prop) :=
  ∀ s : G.State, ∃ t : G.State, G.Step s t c ∧ ∀ U ⊆ G.sees t, P U

/-- Budget exp(−g). -/
def Get (G : Game K) (g : ℝ) := G.Win (exp (-g))

variable {P Q : G.Scope → Prop} {a b c : ℝ}

namespace Win

lemma pure (hc : 0 ≤ c) (h : ∀ U, P U) : G.Win c P :=
  fun s => ⟨s,G.mono (G.refl s) hc,fun U _ => h U⟩

lemma weaken (h : G.Win a P) (e : a ≤ b) : G.Win b P := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  exact ⟨t,G.mono k e,u⟩

lemma map (h : G.Win a P) (f : ∀ U, P U → Q U) : G.Win a Q := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  exact ⟨t,k,fun V hv => f V (u V hv)⟩

lemma bind (h : G.Win a P) (e : a+b ≤ c)
    (f : ∀ U, P U → G.Win b (fun V => V ⊆ U → Q V)) :
    G.Win c Q := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  obtain ⟨t',k',u'⟩ := f _ (u _ Set.Subset.rfl) t
  exact ⟨t',G.mono (G.add k k') e,fun V hv => u' V hv (hv.trans (G.narrower k'))⟩

lemma both (hp : G.Win a P) (hq : G.Win b Q) :
    G.Win (a+b) (fun U => P U ∧ Q U) := by
  intro s
  obtain ⟨t,k,u⟩ := hp s
  obtain ⟨t',k',u'⟩ := hq t
  exact ⟨t',G.add k k',fun V hv => ⟨u V (hv.trans (G.narrower k')),u' V hv⟩⟩

lemma batchOn {I : Type*} {cost : I → ℝ} {P : I → G.Scope → Prop} {s : Finset I}
    (h : ∀ i ∈ s, G.Win (cost i) (P i)) :
    G.Win (∑ i ∈ s, cost i) (fun U => ∀ i ∈ s, P i U) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact pure le_rfl (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i (by simp)).both (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).map ?_
    intro U h j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.1
    · exact h.2 _ hj

lemma batch {I : Type*} [Fintype I] {cost : I → ℝ} {P : I → G.Scope → Prop}
    (h : ∀ i, G.Win (cost i) (P i)) :
    G.Win (∑ i, cost i) (fun U => ∀ i, P i U) :=
  (batchOn (fun i _ => h i)).map (fun _ f i => f i (Finset.mem_univ _))

end Win

namespace Get

lemma win (h : G.Get a P) : G.Win (exp (-a)) P := h

lemma pure (h : ∀ U, P U) : G.Get a P :=
  Win.pure (exp_pos _).le h

lemma map (h : G.Get a P) (f : ∀ U, P U → Q U) : G.Get a Q :=
  Win.map h f

lemma weaken (h : G.Get a P) (e : b ≤ a) : G.Get b P :=
  Win.weaken h (exp_le_exp.mpr (neg_le_neg e))

lemma use (h : G.Get a P) (e : b ≤ a) (f : ∀ U, P U → Q U) : G.Get b Q :=
  (h.weaken e).map f

lemma pair_cost (c : ℝ) : exp (-(c+1)) + exp (-(c+1)) ≤ exp (-c) := by
  rw [← two_mul]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := rexp (-(c + 1))
   let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q6 := Cash.Proof.pre (log (rexp (-c))) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨2, 0, 0⟩ q8
   let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (Cash.L.Rules.exp (-c)))
   have q13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q8) (@Eq.refl Bool true)
   have q14 := @Cash.Proof.normMul ℝ _ 2 q3 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q9 (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 q3) q13
   let q15 := Cash.Proof.pre (rexp (-c)) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-c))) q16
   have q18 := @Cash.Proof.aj ℝ q5 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q20 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) (@Eq.refl Bool true)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
   have q22 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 1⟩ q15)
   have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q8) rfl
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q15) rfl
   have q26 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) (Cash.Proof.leaf ⟨0, 1, 1⟩ q15) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.node q9 (Cash.Proof.leaf
     ⟨0, 1, 0⟩ q15)) q24 q25 q18
   have q28 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (-c))) (@Cash.Proof.normAtom ℝ q5 (log (rexp (-c))))
   have q29 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q30 := @Cash.Proof.left1 ℝ _ q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) Cash.Proof.z q9 q29 (@Cash.Proof.azr ℝ q5 q9)
   have q31 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q33 := Cash.Proof.left0 _ _ _ _ _ q31 (@Cash.Proof.azl ℝ q5 q32)
   have q34 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q24 (@Cash.L.topD ℝ _ _)
   have q35 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @Cash.Proof.cLeaf ℝ q5 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q41 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
   have q42 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q43 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q45 := Cash.L.log2Upper _ _ q42 (Cash.Proof.left1 _ _ _ _ _ q43 q44)
   have q46 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q47 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q47 rfl
   have q49 := Cash.Proof.mulL _ _ _ _ _ _ q46 q48 (@Cash.Proof.aj ℝ _ _ _)
   have q50 := Cash.L.posScaleD _ _ _ 1 q41 q49 (Cash.L.packD _ _ q45)
   have q51 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q50
   have q52 := @Cash.Proof.hpos ℝ q5 (⟨1063470849632879, 0, 49999999⟩) rfl
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q47 rfl
   have q55 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ _ _ _)
   let q56 := Cash.Proof.pre c 1 Cash.Proof.eps
   have q57 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 c) q57
   have q59 := Cash.Proof.normSub _ _ _ _ _ q58 (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q5 (log (rexp (-c)))) q35) (@Cash.Proof.ajs ℝ _ _ _)
   have q60 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q59 (And.right (Cash.L.Rules.exp (-c)))
   have q61 := @Cash.Proof.cLeaf ℝ q5 q56 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q62 := Cash.Proof.both _ _ _ _ _ _ _ q31 q61 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q56
   have q64 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q7 q63) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q62 (Cash.L.packD _ _ q60))
   have q65 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q51 q52 q55) q64 (@Cash.Proof.right0 ℝ _ q7 q63 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q7 _ _ (@Cash.Proof.aj ℝ _ _ q7) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ q63))
   have q66 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
   have q67 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q68 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q69 := Cash.L.log2Lower _ _ q42 (Cash.Proof.left0 _ _ _ _ _ q67 q68)
   have q70 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := Cash.Proof.both _ _ _ _ _ _ _ q67 q70 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q72 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q47 rfl
   have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
   have q75 := Cash.L.posScaleD _ _ _ 2 q66 q74 (Cash.L.negD _ _ 1 q71 (Cash.L.packD _ _ q69))
   have q76 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q77 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q78 := Cash.Proof.both _ _ _ _ _ _ _ q76 q77 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q79 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q78 q75)
   have q80 := @Cash.Proof.hpos ℝ q5 (⟨1063470799632879, 0, 49999999⟩) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q47 rfl
   have q83 := Cash.Proof.mulL _ _ _ _ _ _ q81 q82 (@Cash.Proof.aj ℝ _ _ _)
   have q84 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q85 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (⟨1, 0, 0⟩) rfl
   have q86 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q7
   let q87 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q7
   have q88 := @Cash.Proof.aj ℝ q5 q87 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q89 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q85 q86) q84 q88
   have q90 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q87 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q63
   have q91 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q65 (Cash.Proof.hmul _ _ _ _ _ q79 q80 q83) (Cash.Proof.left0 _ _ _ _ _ q89 q90)
   have q92 := Cash.Proof.both _ _ _ _ _ _ _ q76 q57 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q93 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAdd ℝ _ c _ q63 _ _ (@Cash.Proof.normAtom ℝ q5 c) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ q63 _)) q92
   let q94 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q95
   let q97 := Cash.Proof.leaf ⟨0, 1, 0⟩ q56
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   have q99 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node q97 q98)
   have q100 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q97 q98) q99
   have q101 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q93 q96 q100) (And.right (Cash.L.Rules.exp (-(c + 1))))
   have q102 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q103 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q105 := @Cash.Proof.both ℝ _ q97 q98 q63 q104 Cash.Proof.z Cash.Proof.z Cash.Proof.z q61 q103 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q105 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q107 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q63 q104)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q106 (Cash.L.packD _ _ q101))
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
   have q109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q56) rfl
   have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q94) (@Eq.refl Bool true)
   have q111 := @Cash.Proof.mulL ℝ _ q63 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q97 q98 (Cash.Proof.node q97 q98) q109 q110 (@Cash.Proof.aj ℝ q5 q97 q98)
   have q112 := Cash.Proof.heqMul _ _ _ q107 (Cash.Proof.mulL _ _ _ _ _ _ q108 q111 q99)
   let q114 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q11 q104)
   have q115 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q42 (@Cash.L.linkGiven ℝ _ _ q3 _ q104 (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q13 (@Cash.Proof.aj ℝ _ _ q104)
     (@Cash.Proof.both ℝ _ _ _ _ q104 _ q32 q32 q43 (@Cash.Proof.left1 ℝ _ q32 q98 q104 _ q32 q103 (@Cash.Proof.azr ℝ _ q32)) (@Cash.Proof.azl ℝ q5 q32))
   have q116 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-(c + 1))))
   have q117 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q24 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q116))
   have q119 := fun (q113 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q115 q117 (@Cash.L.negD ℝ _ q114 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q70 (@Cash.Proof.both ℝ _ q11 q104 q32 q98 _ _ _ q36 q95 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
     (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q113)
   have q120 := @Cash.L.unpackD ℝ q5 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q119)
   have q121 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q122 := Cash.Proof.left1 _ _ _ _ _ q103 (@Cash.Proof.azr ℝ q5 q97)
   have q123 := Cash.Proof.right1 _ _ _ _ _ q122 (@Cash.Proof.aj ℝ q5 q11 q97)
   have q124 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node q11 q97)
   have q125 := Cash.Proof.hadd _ _ _ _ _ q112 q120 (Cash.Proof.both _ _ _ _ _ _ _ q121 q123 q124)
   have q126 := Cash.Proof.right1 _ _ _ _ _ q57 (@Cash.Proof.azr ℝ q5 q11)
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q87 _ _ _ q7 _ q7 (@Cash.Proof.left0 ℝ _ _ q7 _ _ q7 q76 (@Cash.Proof.azl ℝ _ q7)) q43 (@Cash.Proof.azr ℝ _ q7)) q126 (@Cash.Proof.aj ℝ q5 q7 q11)
   have q128 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q91 q125 q127
   have q130 := fun (q1 : ¬2 * q3 ≤ rexp (-c)) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q14 q17 q18) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q23 := (Cash.L.posScaleD _ _ _ 1
     (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q20 q21 q22) (Cash.L.packD _ _ q19) :); have q27 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q26 q23 :); have q39 := (fun (q4 : Cash.L.D
     (Cash.Proof.node q7 q11) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q9) q28 q30 q33 _ 1 _ 6 q34 (Cash.L.packD _ _ q12) q27 (Cash.L.negD _ _ _ q37 q4) (@Eq.refl Bool true) :);
     have q40 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q6) q32) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q37 (Cash.L.refute _ _ q39)) :); have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q40 q128
     (@Cash.Proof.both ℝ _ _ q32 q7 q11 _ _ _ q31 (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q129 :)
   exact Classical.byContradiction q130)

/-- Budgeted sequential composition. -/
lemma bind (h : G.Get a P) (e : c+1 ≤ a)
    (f : ∀ U, P U → G.Get (c+1) (fun V => V ⊆ U → Q V)) :
    G.Get c Q :=
  Win.bind (h.weaken e) (pair_cost _) f

lemma both (hp : G.Get a P) (hq : G.Get b Q) (e : c+1 ≤ a) (g : c+1 ≤ b) :
    G.Get c (fun U => P U ∧ Q U) :=
  Win.weaken (Win.both (hp.weaken e) (hq.weaken g)) (pair_cost _)

variable {I : Type*}

lemma batch_cost {n : ℕ} (h : n ≤ exp (a-b)) :
    n • exp (-a) ≤ exp (-b) := by
  rw [nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := rexp (-a)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps)
   let q6 := Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps
   let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   let q8 := rexp (a - b)
   let q9 := Cash.Proof.pre (log q8) 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   let q11 := Cash.Proof.node q7 q10
   have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (Cash.L.Rules.exp (-a)))
   let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast n) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps))
   have q16 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
     (Cash.L.Rules.exp (-b)))
   have q17 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast n) _ _ _ 1 q17) rfl
   have q19 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) (@Cash.Proof.normAtom ℝ q4 q2) q18
   let q20 := Cash.Proof.pre (rexp (-b)) 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-b))) q21
   have q23 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q25 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (-b))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (-b))))
   have q26 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q27 := Cash.Proof.left1 _ _ _ _ _ q26 (@Cash.Proof.azr ℝ q4 q15)
   let q28 := Cash.Proof.pre (log (rexp (-b))) 1 Cash.Proof.eps
   have q29 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q30 := Cash.Proof.pre (Cash.L.Lg q15) 1 Cash.Proof.eps
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
   have q32 := Cash.Proof.left1 _ _ _ _ _ q29 (@Cash.Proof.azr ℝ q4 q31)
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   let q34 := Cash.Proof.node q31 q33
   have q39 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast n)) q39
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q8) q40 (@Cash.Proof.ajs ℝ _ _ _)
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 h
   have q43 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q48 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q49 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q54 := Cash.Proof.pre b 1 Cash.Proof.eps
   have q55 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q55
   let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q54
   have q58 := @Cash.Proof.cLeaf ℝ q4 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (-b)))) q58
   have q60 := Cash.Proof.normSub _ _ _ _ _ q56 q59 (@Cash.Proof.aj ℝ q4 q57 q33)
   have q61 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q60 (And.right (Cash.L.Rules.exp (-b)))
   have q62 := @Cash.Proof.cLeaf ℝ q4 q54 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q63 := Cash.Proof.both _ _ _ _ _ _ _ q62 q29 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q64 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q63 (Cash.L.packD _ _ q61))
   let q65 := Cash.Proof.pre a 1 Cash.Proof.eps
   have q66 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q66
   let q68 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
   have q69 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q69
   let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
   have q72 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q71
   have q73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q67 q70 q72) (And.right (Cash.L.Rules.exp (-a)))
   have q74 := @Cash.Proof.cLeaf ℝ q4 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q75 := @Cash.Proof.cLeaf ℝ q4 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
   have q79 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q77 q78) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q76 (Cash.L.packD _ _ q73))
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q68) rfl
   have q82 := Cash.Proof.heqMul _ _ _ q79 (Cash.Proof.mulL _ _ _ _ _ _ q80 q81 q72)
   have q83 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q84 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q8)) q83
   have q85 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q56 (@Cash.Proof.ajs ℝ q4 q77 q57)
   have q86 := @Cash.Proof.aj ℝ q4 q57 (Cash.Proof.node q77 q10)
   have q87 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q77 q10) q86
   have q88 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q85 q84 q87) (And.right (Cash.L.Rules.exp (a - b)))
   have q89 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q57 _ _ _ _ _ _ q62 (@Cash.Proof.both ℝ _ q77 q10 _ q52 _ _ _ q66 q49 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q88)
   have q90 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q52)) Cash.Proof.Kind.eq q89
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q54) rfl
   have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q65) rfl
   have q93 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q9) rfl
   have q94 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ q4 q77 q10)
   have q95 := Cash.Proof.heqMul _ _ _ q90 (Cash.Proof.mulL _ _ _ _ _ _ q91 q94 q86)
   have q96 := @Cash.Proof.right0 ℝ _ q77 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) Cash.Proof.z q10 q74 (@Cash.Proof.azl ℝ q4 q10)
   have q97 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) q71 (Cash.Proof.node q77 q10) q10 (Cash.Proof.node q10 q71) q96 (@Cash.Proof.aj ℝ q4 q10 q71)
   have q98 := @Cash.Proof.aj ℝ q4 q57 (Cash.Proof.node q10 q71)
   have q99 := Cash.Proof.hadd _ _ _ _ _ q82 q95 (Cash.Proof.right1 _ _ _ _ _ q97 q98)
   let q101 := Cash.Proof.node q31 (Cash.Proof.node q51 q71)
   have q102 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.L.linkGiven ℝ _ _ q2 _ q78 (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2)))
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q18 (@Cash.Proof.aj ℝ q4 q7 q78) (@Cash.Proof.left1 ℝ _ q31 _ _ _ q31 (@Cash.Proof.both ℝ _ q51 q71 q7 q78 _ _ _ (@Cash.Proof.cLeaf ℝ _ q6 _ _ (@Eq.refl Bool true)) q75
     (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ q4 q31))
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q30) (@Eq.refl Bool true)
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
   have q108 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q68) rfl
   have q109 := Cash.Proof.mulL _ _ _ _ _ _ q107 q108 (@Cash.Proof.aj ℝ q4 q7 q78)
   have q110 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.node q7 q78)
   have q117 := @Cash.Proof.right0 ℝ _ q78 q33 q71 Cash.Proof.z q33 q75 (@Cash.Proof.azl ℝ q4 q33)
   have q118 := @Cash.Proof.both ℝ _ q10 q71 q7 (Cash.Proof.node q78 q33) q11 q33 (Cash.Proof.node q11 q33) (@Cash.Proof.ajs ℝ q4 q10 q7) q117 (@Cash.Proof.aj ℝ q4 q11 q33)
   have q119 := @Cash.Proof.aj ℝ q4 q57 (Cash.Proof.node q11 q33)
   have q122 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q123 := Cash.Proof.both _ _ _ _ _ _ _ q122 q83 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q125 := fun (q1 : ¬Nat.cast n * q2 ≤ rexp (-b)) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q19 q22 q23) (Cash.Proof.negLE _ _ _ q1) :); have q36 := (fun (q14 : Cash.L.D q15 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q25 q27 q32 _ 1 1 _ q14 (Cash.L.packD _ _ q16) (Cash.L.packD _ _ q24) (@Cash.L.topD ℝ q4 q34) (@Eq.refl Bool true) :); have q38 := (fun
     (q12 : Cash.L.D q5 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _ q12 (Cash.L.packD _ _ q13) (Cash.L.refute _ _ q36) rfl :); have q47 := (fun
     (q3 : Cash.L.D q11 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.L.linkGiven ℝ _ _ q8 _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left1 ℝ _ q5 _ _ _ q5 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q5)) (@Cash.Proof.left1 ℝ _ q7 q10 _ _ q7 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azr ℝ _ q7)) _ _ 6 _ (Cash.L.refute _ _ q38)
     (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q45 (Cash.L.packD _ _ q42)) q3 rfl :); have q53 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q51 q52) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q50 (Cash.L.refute _ _ q47)) :);
     have q103 := (@Cash.L.weaken ℝ _ q15 1 3 rfl (Cash.L.refute _ _ q36) :); have q104 := (fun (q100 : Cash.L.D q101 3) => Cash.L.orClash _ _ _ _ q102 q103 q100 :); have q105 := (@Cash.L.unpackD ℝ q4 q101 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q104) :); have q111 := (Cash.Proof.heqMul _ _ _ q105 (Cash.Proof.mulL _ _ _ _ _ _ q106 q109 q110) :); have q114 := (fun (q112 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q15) q25 q27 q32 _ 1 1 _ (@Cash.L.topD ℝ q4 q15) (Cash.L.packD _ _ q16) (Cash.L.packD _ _ q24) q112 rfl :); have q115 := (@Cash.L.unpackD ℝ q4 q34 Cash.Proof.Kind.gt
     (Cash.L.refute _ _ q114) :); have q116 := (Cash.Proof.hadd _ _ _ _ _ q111 q115 (@Cash.Proof.both ℝ _ _ _ q31 q33 _ _ _ (@Cash.Proof.cLeaf ℝ _ q30 _ _ (@Eq.refl Bool true)) (@Cash.Proof.left1 ℝ _ q7 q78 q33 _ _
     (@Cash.Proof.aj ℝ _ q78 q33) (@Cash.Proof.aj ℝ _ q7 _)) (@Cash.Proof.azl ℝ _ _)) :); have q120 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q99 q116 (Cash.Proof.left1 _ _ _ _ _ q118 q119) :);
     have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q120 (@Cash.Proof.both ℝ _ _ _ q57 _ _ q11 q11 q55 (@Cash.Proof.right1 ℝ _ q11 q33 _ _ q11 q58 (@Cash.Proof.azr ℝ _ q11)) (@Cash.Proof.azl ℝ _ q11)) :);
     have q124 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q53 q121 q123 :); (Cash.Proof.hfalse q124 :)
   exact Classical.byContradiction q125)

lemma batchOn {P : I → G.Scope → Prop} {s : Finset I}
    (h : ∀ i ∈ s, G.Get a (P i)) (b : ℝ) (hc : s.card ≤ exp (a-b)) :
    G.Get b (fun U => ∀ i ∈ s, P i U) :=
  (Win.batchOn (fun i hi => (h i hi).win)).weaken
    (by rw [Finset.sum_const]; exact batch_cost hc)

lemma batch [Fintype I] {P : I → G.Scope → Prop}
    (h : ∀ i, G.Get a (P i)) (b : ℝ) (hc : Fintype.card I ≤ exp (a-b)) :
    G.Get b (fun U => ∀ i, P i U) :=
  (Win.batch (fun i => (h i).win)).weaken
    (by rw [Finset.sum_const]; exact batch_cost hc)

lemma pair {P : Bool → G.Scope → Prop} (h : ∀ i, G.Get a (P i)) :
    G.Get (a-1) (fun U => ∀ i, P i U) :=
  batch h _ (by rw [Fintype.card_bool]; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := a - (a - 1)
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         let q5 := Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps
                                         have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                         have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q2))
                                         have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q9 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                         have q10 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q9
                                         have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp q2)) q11
                                         have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                         have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q12 q13
                                         have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q17 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps)
                                         have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q17 (@Eq.refl Bool true)
                                         have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                         have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                         have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                         have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                         have q30 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q31 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q34 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                         have q35 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                         have q36 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q31 q35)
                                         have q37 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q38 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                         have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q38 rfl
                                         have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q39 (@Cash.Proof.aj ℝ _ _ _)
                                         have q41 := Cash.L.posScaleD _ _ _ 1 q34 q40 (Cash.L.packD _ _ q36)
                                         have q42 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q41
                                         have q43 := @Cash.Proof.hpos ℝ q4 (⟨1063470849632879, 0, 49999999⟩) rfl
                                         have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q38 rfl
                                         have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
                                         have q47 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q48 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q49 := Cash.Proof.both _ _ _ _ _ _ _ q47 q48 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q50 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q21) (@Cash.Proof.ajs ℝ _ _ _)) q49
                                         have q51 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                         have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q50 (Cash.Proof.right1 _ _ _ _ _ q48 q51)
                                         have q53 := Cash.Proof.normSub _ _ _ _ _ q52 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q30) (@Cash.Proof.aj ℝ _ _ _)
                                         have q54 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q53 (And.right (Cash.L.Rules.exp q2))
                                         have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                         have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ _)
                                         have q58 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q54)) q57
                                         have q59 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) rfl
                                         have q60 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q61 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) (Cash.Proof.leaf ⟨0, 30685282, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q62 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q59 q60) q61
                                         have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q43 q46) q58 q62
                                         have q64 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                         have q65 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                         have q66 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q67 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q65 q66)
                                         have q68 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q69 := Cash.Proof.both _ _ _ _ _ _ _ q65 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q70 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q38 rfl
                                         have q72 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ _ _ _)
                                         have q73 := Cash.L.posScaleD _ _ _ 2 q64 q72 (Cash.L.negD _ _ 1 q69 (Cash.L.packD _ _ q67))
                                         have q74 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                         have q75 := Cash.Proof.both _ _ _ _ _ _ _ q21 q74 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q76 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q75 q73)
                                         have q77 := @Cash.Proof.hpos ℝ q4 (⟨1063470799632879, 0, 49999999⟩) rfl
                                         have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                         have q79 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q38 rfl
                                         have q80 := Cash.Proof.mulL _ _ _ _ _ _ q78 q79 (@Cash.Proof.aj ℝ _ _ _)
                                         have q81 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q82 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) rfl
                                         have q83 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                         have q84 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                         have q85 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q82 q83) q81 q84
                                         have q86 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q63 (Cash.Proof.hmul _ _ _ _ _ q76 q77 q80) q85
                                         have q88 := fun (q1 : ¬Nat.cast 2 ≤ rexp q2) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.L.posScaleD _ _ _ 1
                                           (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q19) (Cash.L.packD _ _ q15) :); have q27 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl)
                                           (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q26) (Cash.L.negD _ _ _ q23 q20) :); have q29 := (fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                           (@Cash.Proof.normAtom ℝ _ _)) q6 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                           (@Cash.Proof.azr ℝ _ _)) 1 _ _ _ (Cash.L.packD _ _ q7) q10 q27 q3 rfl :); have q33 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q29)) :);
                                           have q87 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q86 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
                                           (Cash.Proof.hfalse q87 :)
                                         exact Classical.byContradiction q88))

lemma fraction [Fintype I] {P : I → G.Scope → Prop} {c : I → ℝ}
    (hc : ∑ i, exp (-c i) ≤ 1) (h : ∀ i, G.Get (a+c i) (P i)) :
    G.Get a (fun U => ∀ i, P i U) := by
  apply (Win.batch (fun i => (h i).win)).weaken
  simp only [neg_add, exp_add, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le hc

end Get

end Game

/-! ## Small signals -/

variable {K : Type} [Field K] {Ω : Type} {x y : Ω → K} {a b c : ℝ}

/-- Integer magnitude at most `exp w`. -/
def Integer (w : ℝ) (x : Ω → K) : Prop :=
  ∀ i, ∃ z : ℤ, x i = z ∧ |(z:ℝ)| ≤ exp w

namespace Integer

lemma mono (hx : Integer a x) (h : a ≤ b) : Integer b x := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  exact ⟨z,e,g.trans (exp_le_exp.mpr h)⟩

lemma zero : Integer a (0 : Ω → K) :=
  fun _ => ⟨0,by simp,by simpa using (exp_pos a).le⟩

lemma neg (hx : Integer a x) : Integer a (-x) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  exact ⟨-z,by simp [e],by simpa⟩


lemma sub (hx : Integer a x) (hy : Integer a y) : Integer (a+1) (x-y) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  obtain ⟨t,f,h⟩ := hy i
  refine ⟨z-t,by simp [e,f],?_⟩
  rw [Int.cast_sub,exp_add]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Int.cast z - Int.cast t
   let q3 := |q2|
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   have q5 := And.right (@Cash.Rules.abs_rule ℝ q4 (Int.cast t))
   let q6 : ℝ := Cash.Proof.pre (Int.cast t) 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast t)) q7
   let q9 : ℝ := Cash.Proof.pre |Int.cast t| 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   have q11 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) q10
   have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast t|)) q8 q11
   have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (And.left q5)
   let q14 : ℝ := Cash.Proof.pre (Int.cast z) 1 Cash.Proof.eps
   have q15 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast z)) q15
   have q17 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q18 : ℝ := Cash.Proof.pre |Int.cast z| 1 Cash.Proof.eps
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
   have q20 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q18) q19
   have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast z|)) (Cash.Proof.normNeg _ _ _ q16 q17) q20
   have q22 := And.right (@Cash.Rules.abs_rule ℝ q4 (Int.cast z))
   have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (And.left (And.right q22))
   have q24 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp a) _ _ _ 1 q24) rfl
   have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) (@Cash.Proof.normAtom ℝ q4 (rexp 1)) q25
   let q27 := Cash.Proof.pre (rexp a) 1 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)
   have q28 := @Cash.Proof.cLeaf ℝ q4 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (Cash.Proof.normNeg _ _ _ q26 q28) (@Cash.Proof.aj ℝ _ _ _)
   have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q32 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
   have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast t|)) q31 q32
   have q34 := And.left (@Cash.Rules.abs_rule ℝ q4 (Int.cast t))
   have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 q34
   have q36 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast t|)) q36
   let q38 := Cash.Proof.pre (rexp a) 1 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) q37 (@Cash.Proof.aj ℝ q4 q39 q40)
   have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 h
   have q43 := Cash.Proof.right1 _ _ _ _ _ q36 (@Cash.Proof.azr ℝ q4 q39)
   have q44 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q45 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normOne ℝ q4) q44
   have q46 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp 1)) (Cash.Proof.normNeg _ _ _ q45 q46) (@Cash.Proof.ajs ℝ _ _ _)
   have q48 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (add_one_le_exp 1)
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
   have q50 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp 1) 1 Cash.Proof.eps)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q50 rfl
   have q52 := Cash.Proof.mulL _ _ _ _ _ _ q49 q51 (@Cash.Proof.aj ℝ _ _ _)
   have q53 := Cash.Proof.hmul _ _ _ _ _ q48 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q52
   have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (Cash.Proof.preL (rexp a) _ _ _ 1 q24) rfl
   have q56 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 1⟩ q27)
   have q57 := Cash.Proof.hmul Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q35 q42 q43) q53 (Cash.Proof.mulR _ _ _ _ _ _ q54 q55 q56)
   have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q27) (@Eq.refl Bool true)
   have q59 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
   let q61 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
   have q62 := Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@Cash.Proof.aj ℝ q4 q60 q61)
   have q63 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q57 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q62
   have q64 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast z|)) q64
   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q18
   have q67 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) q65 (@Cash.Proof.aj ℝ q4 q39 q66)
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q67 g
   have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Int.cast z)) q8 (@Cash.Proof.aj ℝ q4 q19 q10)
   have q71 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q71
   let q73 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)
   let q74 := Cash.Proof.node q73 q19
   have q75 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q19 q73) (@Cash.Proof.aj ℝ q4 q74 q10)
   have q77 := fun (q69 : |q2| = q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q70 q72 q75) q69
   have q79 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := Cash.Proof.both _ _ _ _ _ _ _ q15 q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q81 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
   let q82 := Cash.Proof.node q73 q81
   let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q84 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q81 q73) (@Cash.Proof.aj ℝ q4 q82 q83)
   have q85 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q70 q80) q72 q84
   have q87 := fun (q78 : |q2| = -q2) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q85 q78
   have q88 := And.right (And.right (@Cash.Rules.abs_rule ℝ q4 q2))
   have q90 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q83 _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast t|)) (@Cash.Proof.normNeg ℝ _ _ q10 q83 q8 q79) (@Cash.Proof.ajs ℝ _ _ q83)) (And.left (And.right q5))
   have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q81 _ (@Cash.Proof.normAtom ℝ q4 (|Int.cast z|)) q16 (@Cash.Proof.ajs ℝ _ _ q81)) (And.left q22)
   have q92 := Cash.Proof.hadd _ _ _ _ _ q91 q42 (@Cash.Proof.left1 ℝ _ q81 _ _ _ _ (@Cash.Proof.right1 ℝ _ q39 q40 _ _ _ (@Cash.Proof.ajs ℝ _ _ q40) (@Cash.Proof.aj ℝ _ q39 _)) (@Cash.Proof.aj ℝ _ q81 _))
   have q93 := @Cash.Proof.aLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q4 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := Cash.Proof.right1 _ _ _ _ _ q94 (@Cash.Proof.azr ℝ q4 q40)
   let q96 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q93 q95 (@Cash.Proof.aj ℝ q4 q96 q40)
   let q98 := Cash.Proof.node q96 q40
   have q99 := Cash.Proof.right1 _ _ _ _ _ q97 (@Cash.Proof.aj ℝ q4 q81 q98)
   have q100 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q68 q92 q99
   have q101 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q102 := Cash.Proof.right0 _ _ _ _ _ q101 (@Cash.Proof.azl ℝ q4 q40)
   let q103 := Cash.Proof.node q60 q40
   have q104 := @Cash.Proof.left1 ℝ _ q60 q61 q98 q40 q103 q102 (@Cash.Proof.aj ℝ q4 q60 q40)
   have q105 := Cash.Proof.right1 _ _ _ _ _ q104 (@Cash.Proof.aj ℝ q4 q81 q103)
   have q106 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q63 q100 q105
   have q113 := Cash.Proof.both _ _ _ _ _ _ _ q93 (@Cash.Proof.ajs ℝ q4 q66 q40) (@Cash.Proof.aj ℝ _ q96 _)
   let q114 := Cash.Proof.node q40 q66
   let q115 := Cash.Proof.node q96 q114
   have q116 := Cash.Proof.right1 _ _ _ _ _ q113 (@Cash.Proof.aj ℝ q4 q83 q115)
   have q117 := @Cash.Proof.aj ℝ q4 q82 (Cash.Proof.node q83 q115)
   have q119 := @Cash.Proof.right0 ℝ _ q96 q114 q61 Cash.Proof.z q114 q101 (@Cash.Proof.azl ℝ q4 q114)
   let q120 := Cash.Proof.node q83 q114
   have q121 := @Cash.Proof.right1 ℝ _ q83 q115 q61 q114 q120 q119 (@Cash.Proof.aj ℝ q4 q83 q114)
   have q122 := Cash.Proof.left1 _ _ _ _ _ q121 (@Cash.Proof.aj ℝ q4 q60 q120)
   have q123 := @Cash.Proof.aj ℝ q4 q82 (Cash.Proof.node q60 q120)
   have q127 := Cash.Proof.both _ _ _ _ _ _ _ q79 q36 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q129 := fun (q1 : ¬q3 ≤ rexp a * rexp 1) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 (Cash.Proof.negLE _ _ _ q1) :); have q107 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q30 q106
     (@Cash.Proof.both ℝ _ _ _ q81 q103 _ q40 _ (@Cash.Proof.aj ℝ _ _ q81) (@Cash.Proof.right0 ℝ _ q60 q40 _ _ q40 (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 q40)) (@Cash.Proof.aj ℝ _ _ q40)) :);
     have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q90 q107 (@Cash.Proof.right1 ℝ _ _ q40 _ q83 _ (@Cash.Proof.left1 ℝ _ q83 _ q40 _ q83 q36 (@Cash.Proof.azr ℝ _ q83)) (@Cash.Proof.aj ℝ _ _ q83)) :); have q110 := (fun
     (q89 : Cash.Proof.Holds Cash.Proof.Kind.eq (Cash.Proof.node q74 q10)) => have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q89 q108 (@Cash.Proof.both ℝ _ q74 q10 _ q83 _ _ _ (@Cash.Proof.both ℝ _ q73 q19 _ q81 _ _ _
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q15 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q79 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q109 :) :); have q111 := (Or.resolve_left (Or.imp q77 q87
     (And.right q88)) q110 :); have q112 := (Cash.Proof.hadd _ _ _ _ _ q111 q42 (@Cash.Proof.left1 ℝ _ q82 q83 _ _ _ (@Cash.Proof.aj ℝ _ q83 _) (@Cash.Proof.aj ℝ _ q82 _)) :);
     have q118 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q68 q112 (Cash.Proof.right1 _ _ _ _ _ q116 q117) :); have q124 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q63 q118
     (Cash.Proof.right1 _ _ _ _ _ q122 q123) :); have q125 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q30 q124 (@Cash.Proof.both ℝ _ _ _ q82 _ q81 q120 _ (@Cash.Proof.right0 ℝ _ q73 q81 _ _ q81 q71 (@Cash.Proof.azl ℝ _ q81))
     (@Cash.Proof.right0 ℝ _ q60 q120 _ _ q120 (@Cash.Proof.cLeaf ℝ _ q27 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ q120)) (@Cash.Proof.aj ℝ _ q81 q120)) :); have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q125
     (@Cash.Proof.both ℝ _ q19 _ q81 q120 _ _ _ q15 (@Cash.Proof.right1 ℝ _ q83 q114 _ q40 _ (@Cash.Proof.right1 ℝ _ q40 q66 _ _ q40 q64 (@Cash.Proof.azr ℝ q4 q40)) (@Cash.Proof.aj ℝ _ q83 q40)) (@Cash.Proof.azl ℝ _ _)) :);
     have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q13 q126 q127 :); (Cash.Proof.hfalse q128 :)
   exact Classical.byContradiction q129)

lemma mul (hx : Integer a x) (hy : Integer b y) : Integer (a+b) (x*y) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  obtain ⟨t,f,h⟩ := hy i
  refine ⟨z*t,by simp [e,f],?_⟩
  rw [Int.cast_mul,abs_mul,exp_add]
  exact mul_le_mul g h (abs_nonneg _) (exp_pos _).le

lemma sum {I : Type*} {s : Finset I} {x : I → Ω → K} (h : ∀ i ∈ s, Integer a (x i))
    (b : ℝ) (hs : s.card ≤ exp (b-a)) :
    Integer b (∑ i ∈ s, x i) := by
  intro j
  choose! z hz hw using fun i hi => h i hi j
  refine ⟨∑ i ∈ s, z i, ?_,?_⟩
  · rw [Int.cast_sum,Finset.sum_apply]; exact Finset.sum_congr rfl hz
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hw).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Finset.card s)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q9 := rexp (b - a)
   let q10 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q12 := Cash.Proof.node q8 q11
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q15 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) q14 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (And.left (Cash.L.Rules.exp a))
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps))
   let q20 := Cash.Proof.pre (rexp b) 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q4 q19)
   have q23 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) q14 q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (And.left (Cash.L.Rules.exp b))
   have q26 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q26) rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (rexp a)) q27
   have q29 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) q29
   have q31 := @Cash.Proof.aj ℝ q4 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q33 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) (@Cash.Proof.normAtom ℝ q4 (log (rexp b)))
   let q34 := Cash.Proof.pre (log (rexp b)) 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q36 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q38 := Cash.Proof.left1 _ _ _ _ _ q35 (@Cash.Proof.azr ℝ q4 q37)
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   let q40 := Cash.Proof.node q37 q39
   have q45 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q45
   have q47 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q9) q46 q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 hs
   have q50 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q55 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q61 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp b))) q61
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q62 (@Cash.Proof.aj ℝ q4 q60 q39)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 (And.right (Cash.L.Rules.exp b))
   have q65 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q64)) q68
   let q70 := Cash.Proof.pre (log (rexp a)) 1 Cash.Proof.eps
   have q71 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp a))) q71
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q72 (@Cash.Proof.aj ℝ q4 q73 q74)
   have q76 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 (And.right (Cash.L.Rules.exp a))
   have q77 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q77
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q78 (@Cash.Proof.aj ℝ q4 q60 q79)
   have q81 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q9)) q81
   let q83 := Cash.Proof.node q79 q11
   have q84 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q79 q11) (@Cash.Proof.aj ℝ q4 q60 q83)
   have q85 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q82 q84) (And.right (Cash.L.Rules.exp (b - a)))
   have q86 := @Cash.Proof.right0 ℝ _ q79 q11 q73 Cash.Proof.z q11 q77 (@Cash.Proof.azl ℝ q4 q11)
   let q87 := Cash.Proof.node q11 q74
   have q88 := @Cash.Proof.left0 ℝ _ q73 q74 q83 q11 q87 q86 (@Cash.Proof.aj ℝ q4 q11 q74)
   have q89 := Cash.Proof.right1 _ _ _ _ _ q88 (@Cash.Proof.aj ℝ q4 q60 q87)
   have q90 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q76)) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q85)) q89
   let q92 := Cash.Proof.node q58 q74
   let q93 := Cash.Proof.node q37 q92
   have q94 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) (@Cash.Proof.normAtom ℝ q4 (log (rexp a)))
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q96 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q99 := Cash.Proof.node q8 q95
   have q100 := @Cash.Proof.left1 ℝ _ q37 q92 q99 Cash.Proof.z q37 q98 (@Cash.Proof.azr ℝ q4 q37)
   have q101 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q94 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q27 (@Cash.Proof.aj ℝ q4 q8 q95) q100
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q36) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q70) rfl
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ q4 q8 q95)
   have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q99
   have q116 := @Cash.Proof.right0 ℝ _ q95 q39 q74 Cash.Proof.z q39 q97 (@Cash.Proof.azl ℝ q4 q39)
   let q117 := Cash.Proof.node q12 q39
   have q118 := @Cash.Proof.both ℝ _ q11 q74 q8 (Cash.Proof.node q95 q39) q12 q39 q117 (@Cash.Proof.ajs ℝ q4 q11 q8) q116 (@Cash.Proof.aj ℝ q4 q12 q39)
   have q119 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q4 q60 q117)
   have q123 := fun (q1 : ¬q2 * rexp a ≤ rexp b) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q30 q31) (Cash.Proof.negLE _ _ _ q1) :); have q42 := (fun (q18 : Cash.L.D q19 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q33 q22 q38 _ 1 1 _ q18 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q32) (@Cash.L.topD ℝ q4 q40) (@Eq.refl Bool true) :); have q44 := (fun
     (q13 : Cash.L.D q6 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q5 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _ q13 (Cash.L.packD _ _ q17) (Cash.L.refute _ _ q42) rfl :);
     have q54 := (fun (q3 : Cash.L.D q12 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ q9 _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) _ _ 6 _ (Cash.L.refute _ _ q44)
     (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q52 (Cash.L.packD _ _ q49)) q3 rfl :); have q59 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q58 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q57
     (Cash.L.refute _ _ q54)) :); have q102 := (@Cash.L.weaken ℝ _ q19 1 3 rfl (Cash.L.refute _ _ q42) :); have q103 := (fun (q91 : Cash.L.D q93 3) => Cash.L.orClash _ _ _ _ q101 q102 q91 :);
     have q104 := (@Cash.L.unpackD ℝ q4 q93 Cash.Proof.Kind.eq (Cash.L.refute _ _ q103) :); have q110 := (Cash.Proof.heqMul _ _ _ q104 (Cash.Proof.mulL _ _ _ _ _ _ q105 q108 q109) :); have q113 := (fun (q111 : Cash.L.D q40 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q33 q22 q38 _ 1 1 _ (@Cash.L.topD ℝ q4 q19) (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q32) q111 rfl :);
     have q114 := (@Cash.L.unpackD ℝ q4 q40 Cash.Proof.Kind.gt (Cash.L.refute _ _ q113) :); have q115 := (Cash.Proof.hadd _ _ _ _ _ q110 q114 (@Cash.Proof.both ℝ _ _ q99 q37 q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.left1 ℝ _ q8 q95 q39 _ _ (@Cash.Proof.aj ℝ _ q95 q39) (@Cash.Proof.aj ℝ _ q8 _)) (@Cash.Proof.azl ℝ _ _)) :); have q120 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q90 q115 q119 :);
     have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q120 (@Cash.Proof.both ℝ _ _ _ q60 q117 _ q12 q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ q12 q39 _ _ q12 q61 (@Cash.Proof.azr ℝ _ q12))
     (@Cash.Proof.azl ℝ _ q12)) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q121 (@Cash.Proof.both ℝ _ q58 _ q8 q11 _ _ _ q96 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q122 :)
   exact Classical.byContradiction q123)

lemma sum_bool {x : Bool → Ω → K} (h : ∀ i, Integer a (x i)) :
    Integer (a+1) (∑ i, x i) :=
  sum (fun i _ => h i) _ (by rw [Finset.card_univ,Fintype.card_bool]; (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 := a + 1 - a
                                                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                       let q5 := Cash.Proof.pre (log (rexp q2)) 1 Cash.Proof.eps
                                                                       have q6 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                                       have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                         (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q2))
                                                                       have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q9 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                       have q10 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q8 q9
                                                                       have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp q2)) q11
                                                                       have q13 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                                                       have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q12 q13
                                                                       have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q17 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps)
                                                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q17 (@Eq.refl Bool true)
                                                                       have q19 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                                                       have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                                                       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                       have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                                                       have q26 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp q2) 1 Cash.Proof.eps))
                                                                       have q30 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q31 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q32 := Cash.Proof.both _ _ _ _ _ _ _ q30 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                       have q34 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                                       have q35 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                                       have q36 := Cash.L.log2Upper _ _ q6 (Cash.Proof.left1 _ _ _ _ _ q31 q35)
                                                                       have q37 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q38 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q38 rfl
                                                                       have q40 := Cash.Proof.mulL _ _ _ _ _ _ q37 q39 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q41 := Cash.L.posScaleD _ _ _ 1 q34 q40 (Cash.L.packD _ _ q36)
                                                                       have q42 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q41
                                                                       have q43 := @Cash.Proof.hpos ℝ q4 (⟨1063470849632879, 0, 49999999⟩) rfl
                                                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q38 rfl
                                                                       have q46 := Cash.Proof.mulL _ _ _ _ _ _ q44 q45 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q47 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q47
                                                                       have q49 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                                       have q50 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q48
                                                                         (Cash.Proof.left1 _ _ _ _ _ q47 q49)
                                                                       have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp q2))) q30
                                                                       have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                                       have q53 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q50 q51 q52) (And.right (Cash.L.Rules.exp q2))
                                                                       have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                                       have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q57 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q53)) q56
                                                                       have q58 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) rfl
                                                                       have q59 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                       have q60 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1063470799632879, 0, 49999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) (Cash.Proof.leaf
                                                                         ⟨0, 30685282, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q61 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q58 q59) q60
                                                                       have q62 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q42 q43 q46) q57 q61
                                                                       have q63 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                                       have q64 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                       have q65 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q66 := Cash.L.log2Lower _ _ q6 (Cash.Proof.left0 _ _ _ _ _ q64 q65)
                                                                       have q67 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q68 := Cash.Proof.both _ _ _ _ _ _ _ q64 q67 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                       have q69 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q38 rfl
                                                                       have q71 := Cash.Proof.mulL _ _ _ _ _ _ q69 q70 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q72 := Cash.L.posScaleD _ _ _ 2 q63 q71 (Cash.L.negD _ _ 1 q68 (Cash.L.packD _ _ q66))
                                                                       have q73 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                         (⟨50000000, 0, 34657358⟩) rfl
                                                                       have q74 := Cash.Proof.both _ _ _ _ _ _ _ q21 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                                       have q75 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                         (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q74 q72)
                                                                       have q76 := @Cash.Proof.hpos ℝ q4 (⟨1063470799632879, 0, 49999999⟩) rfl
                                                                       have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                                       have q78 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q38 rfl
                                                                       have q79 := Cash.Proof.mulL _ _ _ _ _ _ q77 q78 (@Cash.Proof.aj ℝ _ _ _)
                                                                       have q80 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩)
                                                                         (⟨0, 1, 0⟩) rfl
                                                                       have q81 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) rfl
                                                                       have q82 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                                                                       have q83 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                       have q84 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q81 q82) q80 q83
                                                                       have q85 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q62 (Cash.Proof.hmul _ _ _ _ _ q75 q76 q79) q84
                                                                       have q87 := fun (q1 : ¬Nat.cast 2 ≤ rexp q2) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                                                         have q20 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q16 q18 q19) (Cash.L.packD _ _ q15) :);
                                                                         have q27 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q24 q25 q26) (Cash.L.negD _ _ _ q23 q20) :);
                                                                         have q29 := (fun (q3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                         (@Cash.Proof.normAtom ℝ _ _)) q6 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) 1 _ _ _ (Cash.L.packD _ _ q7) q10 q27 q3 rfl :); have q33 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node
                                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt
                                                                         (Cash.L.negD _ _ _ q32 (Cash.L.refute _ _ q29)) :); have q86 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q33 q85 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                         (@Cash.Proof.cLeaf ℝ _ q5 _ _ (@Eq.refl Bool true)) q67 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q86 :)
                                                                       exact Classical.byContradiction q87))

end Integer

/-- One-sided marker estimate at a test. -/
abbrev Watch.Slope (w : Watch K Ω) (l : Line) (a : ℝ) (x : Ω → K) :=
  w.R.Slope l a (w.e x)

namespace Game

/-- Primitive moves. -/
class Live (G : Game K) : Prop where
  compact {g : ℝ} {s : G.Signal} (hg : 1 ≤ g) (hs : Integer g s) (l : Line) :
    G.Get g (fun U => ∀ w ∈ U, w.Slope l (-exp (32*g)) s)
  split {g : ℝ} {s : G.Signal} (hg : 1 ≤ g) (hs : Integer g s) (l : Line) (t : ℝ) :
    G.Get g (fun U =>
      ∃ u v, u + v = s ∧
        Integer (32*g) u ∧ Integer (32*g) v ∧
        ∀ w ∈ U, w.Slope l (t + exp (-32*g)) u ∧ w.Slope (-l) (-t + exp (-32*g)) v)

end Game

end OAI.NumberTheory.RankCircuits.Sharp
