-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Virtual.Block
public import OAI.NumberTheory.RankCircuits.Virtual.InstallSensor

/-!
# Probe preparations and witnesses

Changed for OAI.NumberTheory.EllipticRank to accommodate seeded Job generalization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip

abbrev Test := ATest
variable {K α β : Type} [Field K] {v : K →+* L} {t : Test S L α}
  {z : Sig S L α} {f : β → α}

abbrev retarget (t : Test S L α) (h d : ℝ) := { t with h, d }

omit [NormedField L] in
lemma pull_pull {γ : Type} (t : Test S L α) (f : β → α) (g : γ → β) :
    (t.pull f).pull g = t.pull (f ∘ g) := by
  simp only [ATest.pull,Word.map_map]

omit [NormedField L] in
lemma pull_id (t : Test S L α) : t.pull id = t := by simp [ATest.pull]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

/-- Semantics of a prepared signal. Stable when changing the
depths of the test. -/
def Output (W : World S v α) (t : Test S L α) (z : Sig S L α) :=
  (∀ x, W.Eval x z) ∧
  W.val t.center z = W.e t.center t.F t.U (W.value t.center t.word) ∧
  ∃ s, Path t.U s ∧ W.Keeps z t.center s ∧ Away s

lemma Output.sub (o : W.Output t z) {V : Set t.F.M} (h : IsCell V) (sub : V ⊆ t.U) :
    W.e t.center t.F V (W.val t.center z) = W.value t.center (t.word.cut t.F V h) := by
  rw [o.2.1,e_smaller h t.window.cell sub,value_cut]

end World

/-- Preparation certificate. Parametricity in the label type and in
the world is key. -/
structure Prep (v : K →+* L) (t : Test S L α) (p : Tape S L α)
    (z : Sig S L α) : Prop where
  physical : Physical p
  owns : Own p z
  spec {β : Type} [Finite β] [Nonempty β] {f : β → α} (hf : Function.Surjective f)
    (W : World S v β) (h : (t.pull f).Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + copy f p) = W.eng.cost W.c W.tape) ∧
    (copy f p ≤ W.tape → W.Output (t.pull f) (signalPull f z))

variable {p : Tape S L α}

lemma Prep.retarget (P : Prep v t p z) (h d) : Prep v (retarget t h d) p z :=
  ⟨P.physical,P.owns,fun hf W g => P.spec hf W g⟩

lemma Prep.copy (P : Prep v t p z) (hf : Function.Surjective f) :
    Prep v (t.pull f) (copy f p) (signalPull f z) := by
  refine ⟨P.physical.copy hf,P.owns.copy hf,?_⟩
  intro γ _ _ g hg W h
  rw [pull_pull] at h
  rw [pull_pull,sig_comp,copy_comp,Apart,used_copy hf]
  exact P.spec (hf.comp hg) W h

open Fence World

lemma prepare [Finite α] [Nonempty α] (v : K →+* L) (t : Test S L α)
    {D} (d : Set.Finite D) :
    ∃ p z, Prep v t p z ∧ Disjoint D (used p) := by
  obtain ⟨i,hi⟩ := t.window.bounded
  obtain ⟨s,a⟩ := path t.window.cell
  have b := a.append (east t.F i.b) (fun k hk => (east_side _ _).mpr (hi hk).2)
  have c := b.append (west t.F i.a) (fun k hk => (west_side _ _).mpr (hi hk).1)
  let J : Job S v α := ⟨t.word,t.center,D,d,0⟩
  obtain ⟨A,-,y,o,h,r⟩ := (Block.first J physical_zero (by simp [J,used_zero])).compile t.word Trial.held
  have ax := Finset.mem_singleton_self (axis t.F t.center h)
  obtain ⟨B,e,z,oz,R⟩ := Block.project o (fun x g =>
    tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax c
  refine ⟨_,_,⟨B.physical,oz,?_⟩,B.fresh⟩
  intro β _ _ f hf W held
  let x : Trial J := ⟨β,f,hf,W,held⟩
  refine ⟨fun d => ?_,fun g => ?_⟩
  · simpa only [show J.seed = 0 by rfl, copy_zero,add_zero] using
      B.free x (Disjoint.mono_left sdiff_subset d)
  have g : x.Has B := g
  have run := R x g
  refine ⟨?_,?_,_,c, run.keeps,_, Finset.mem_insert_self .., neg_lt_zero.mpr i.pos⟩
  · have ev := (run.tapped.on_axis ax).eval
    obtain ⟨w,k⟩ := keeps_insert.mp run.keeps
    intro u
    rcases lt_trichotomy u t.center with h|h|h
    · exact w.left ev h
    · exact h ▸ ev
    · exact (keeps_insert.mp k).1.right ev h
  · exact (run.val ax).trans (congrArg _ (r x (g.down e)).2)

abbrev target (t : Test S L α) := rod (S.core (t.center + t.d)) t.h
abbrev finalTape (t : Test S L α) (z : Sig S L α) : Tape S L α := {Extra.tap z (target t)}

abbrev depth (t : Test S L α) (a b : ℝ) := fun r => (t.h-a)+(t.d-b)*r

abbrev Pass (N : ℝ → Word S L α → ℝ) (t : Test S L α) :=
  Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)

abbrev Near (N : ℝ → Word S L α → ℝ) (t : Test S L α) (a b) :=
  Meets (N t.center) t.word t.F t.U (depth t a b)

abbrev Accept (t : Test S L α) (a b : ℝ) := ∀ k ∈ t.U, 0 ≤ a + b*k.fst

variable [Finite α] [Nonempty α] {W : World S v α}

lemma Prep.here (P : Prep v t p z) (h : t.Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + p) = W.eng.cost W.c W.tape) ∧
    (p ≤ W.tape → W.Output t z) := by
  simpa only [sig_id,copy_id,pull_id] using P.spec Function.surjective_id W (by rwa [pull_id])

namespace World

lemma Output.pass (o : W.Output t z) (mem : finalTape t z ≤ W.tape) :
    Pass W.profile t := by
  intro V sub h b hb
  have tap := tap_mem (Multiset.mem_of_le mem (Multiset.mem_singleton_self _))
  rw [target,← site_core t.F] at tap
  rw [profile, ← o.sub h sub]
  refine tap.lower_bound h (o.1 _) b (fun k hk => ?_)
  rw [real_inner_smul_left,t.F.inner_H]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q3 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)
   have q4 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t.d _ _ _ 1 q3) rfl
   have q5 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.d) (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q4
   have q6 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.h) q5 (@Cash.Proof.ajs ℝ _ _ _)
   have q7 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q7
   have q9 := Cash.Proof.normSub _ _ _ _ _ q6 q8 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (hb _ hk)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t.center _ _ _ 1 q3) rfl
   have q12 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.center) (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q11
   have q13 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.center 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)))
   have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q12 q13
   have q15 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.h) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.center) (@Cash.Proof.normAtom ℝ q2 t.d)
     (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) (@Cash.Proof.mulL ℝ _ _ _ _ _ _ _ q4 q11 (@Cash.Proof.ajs ℝ _ _ _))) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q16 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.center 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.d 1 (Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q20 := Cash.Proof.both _ _ _ _ _ _ _ q16 q19 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q21 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q15 q20) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q16 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azl ℝ _ _))
   have q24 := fun (q1 : ¬b + t.center * WithLp.fst k ≤ t.h + (t.center + t.d) * WithLp.fst k) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q21 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q23 := (Cash.Proof.hadd _ _ _ _ _ q10 q22
     (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q18 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q23 :)
   exact Classical.byContradiction q24)

/-- Logic-to-price for one final tap. -/
lemma Output.buy (o : W.Output t z) (physical : vars z ⊆ rows S L)
    {a b} (g : Accept t a b) (near : Near W.profile t a b) :
    W.eng.cost W.c (W.tape + finalTape t z) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  obtain ⟨_,p,u,h⟩ := o.2.2
  have base : W.Weak z (S.core (t.center+t.d-b)) (t.h-a) := by
    apply (o.1 _).weak
    rw [← (e_fixed p.cell).mpr (u.band p (o.1 _))]
    refine recover (o.1 t.center) (o.1 _) t.window ?_
    intro V v sub l hl
    rw [o.sub v sub]
    exact near V sub v l fun k hk => by unfold depth; (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                       have q3 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.center 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.center) q3
                                                       have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 b) q5
                                                       let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.center 1 Cash.Proof.eps)
                                                       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.d 1 Cash.Proof.eps)
                                                       have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.center) (@Cash.Proof.normAtom ℝ q2 t.d) (@Cash.Proof.ajs ℝ q2 q7 q8)
                                                       let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
                                                       have q11 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q7 q10) (@Cash.Proof.aj ℝ q2 q8 (Cash.Proof.node q7 q10))
                                                       have q12 := Cash.Proof.left0 _ _ _ _ _ q3 (@Cash.Proof.azl ℝ q2 q10)
                                                       have q13 := Cash.Proof.left1 _ _ _ _ _ q12 (@Cash.Proof.aj ℝ q2 q8 q10)
                                                       have q14 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q9 q6 q11) q4 q13
                                                       let q15 := Cash.Proof.pre (WithLp.fst k) 1 Cash.Proof.eps
                                                       have q16 := Cash.Proof.preL t.d _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
                                                       have q17 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                       have q18 := Cash.Proof.preL b _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q15)
                                                       have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q18 rfl
                                                       have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q19 (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q21 := Cash.Proof.normMul _ _ _ _ _ q14 (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q20
                                                       have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q22
                                                       let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.h 1 Cash.Proof.eps)
                                                       let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
                                                       have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.h) q23 (@Cash.Proof.ajs ℝ q2 q24 q25)
                                                       let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 q15)
                                                       let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.d 1 q15)
                                                       have q29 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q25 q27) (Cash.Proof.node q28 q24)
                                                       have q30 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q25 q27) (@Cash.Proof.ajs ℝ q2 q24 q28) q29
                                                       have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre l 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 l) q31
                                                       have q33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q26 q21 q30) q32 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                       have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q33 (hl _ hk)
                                                       have q35 := Cash.Proof.normAdd _ _ _ _ _ q26 (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ b q8 q10 _ (@Cash.Proof.normAtom ℝ q2 t.d) q6 (@Cash.Proof.aj ℝ q2 q8 q10))
                                                         (@Cash.Proof.normAtom ℝ q2 (WithLp.fst k)) q20) q30
                                                       have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q37 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre b 1 q15) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q38 := Cash.Proof.both _ _ _ _ _ _ _ q36 q37 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       have q39 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.d 1 q15) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q40 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t.h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q41 := Cash.Proof.both _ _ _ _ _ _ _ q39 q40 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       have q42 := Cash.Proof.both _ _ _ _ _ _ _ q38 q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                       have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 l) (Cash.Proof.normNeg _ _ _ q35 q42) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                                         (@Cash.Proof.aj ℝ _ _ _))
                                                       have q46 := fun (q1 : ¬l ≤ t.h - a + (t.d - b) * WithLp.fst k) => have q44 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 (@Cash.Proof.negLE ℝ _ l _ q1) :);
                                                         have q45 := (Cash.Proof.hadd _ _ _ _ _ q34 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) q38
                                                         (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) q41 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) :); (Cash.Proof.hfalse q45 :)
                                                       exact Classical.byContradiction q46)
  obtain ⟨i,e⟩ := charge_info t.window a b
  rw [← site_core t.F] at base
  rw [← e]
  refine Can.install_tap (u.guard.improve (o.1 _) base base _ (.inl h) _ i (charge_nn g) ?_)
    physical
  rw [p.eq]
  intro k hk
  rw [charge,indicator_of_mem hk,real_inner_smul_left,t.F.inner_H,max_self]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := WithLp.fst k
   let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q4 := Cash.Proof.pre t.d 1 Cash.Proof.eps
   have q5 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q4)
   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
   let q7 := Cash.Proof.pre t.center 1 Cash.Proof.eps
   have q8 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q7)
   have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q4)
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q7)
   have q12 := Cash.Proof.mulL _ _ _ _ _ _ q6 q9 (@Cash.Proof.aj ℝ q3 q10 q11)
   have q13 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q3 q2) q12
   have q14 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t.h) q13 (@Cash.Proof.right1 ℝ _ q10 q11 _ _ _ (@Cash.Proof.ajs ℝ _ _ q11) (@Cash.Proof.aj ℝ _ q10 _))
   have q15 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL b _ _ _ 1 q15) rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 b) (@Cash.Proof.normAtom ℝ q3 q2) q16
   have q18 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q17 (@Cash.Proof.ajs ℝ _ _ _)
   have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre b 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 b) q19
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
   have q22 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) q21
   have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t.center) (@Cash.Proof.normAtom ℝ q3 t.d) q22
   have q24 := @Cash.Proof.aj ℝ q3 q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))
   have q25 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q21 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
   have q26 := Cash.Proof.normSub _ _ _ _ _ q23 q20 (Cash.Proof.left0 _ _ _ _ _ q24 q25)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL b _ _ _ 1 q15) rfl
   have q28 := Cash.Proof.mulL _ _ _ _ _ _ q6 q27 (@Cash.Proof.ajs ℝ _ q10 _)
   let q29 := Cash.Proof.pre b 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
   let q30 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
   let q31 := Cash.Proof.node q30 q10
   have q32 := Cash.Proof.mulL _ _ _ _ _ _ q28 q9 (@Cash.Proof.aj ℝ q3 q31 q11)
   have q33 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q3 q2) q32
   have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 a) q34
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.h 1 Cash.Proof.eps)
   have q37 := @Cash.Proof.ajs ℝ q3 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
   have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t.h) q35 q37
   let q39 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q36
   have q40 := @Cash.Proof.aj ℝ q3 q31 (Cash.Proof.node q11 q39)
   have q41 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q39 q11) q40
   have q42 := @Cash.Proof.cLeaf ℝ q3 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q43 := @Cash.Proof.right0 ℝ _ q30 q10 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) Cash.Proof.z q10 q42 (@Cash.Proof.azl ℝ q3 q10)
   have q44 := Cash.Proof.right0 _ _ _ _ _ q34 (@Cash.Proof.azl ℝ q3 q36)
   let q45 := Cash.Proof.node q11 q36
   have q46 := @Cash.Proof.right1 ℝ _ q11 q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)) q36 q45 q44 (@Cash.Proof.aj ℝ q3 q11 q36)
   have q47 := Cash.Proof.both _ _ _ _ _ _ _ q43 q46 (@Cash.Proof.aj ℝ q3 q10 q45)
   have q48 := Cash.Proof.normAdd _ _ _ _ _ q18 (Cash.Proof.normAdd _ _ _ _ _ q38 q33 q41) q47
   have q49 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 q4) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q50 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t.h 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre q2 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q50 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q53 := Cash.Proof.both _ _ _ _ _ _ _ q49 q52 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
   have q54 := Cash.Proof.normSub _ _ _ _ _ q14 (Cash.Proof.normNeg _ _ _ q48 q53) q53
   have q57 := fun (q1 : ¬t.h + (t.center + t.d) * q2 ≤ a + b * q2 + (t.h - a + (t.center + t.d - b) * q2)) => have q55 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q54 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q56 := (Cash.Proof.hadd _ _ _ _ _ q55 (@Cash.Proof.hz ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z) :); (Cash.Proof.hfalse q56 :)
   exact Classical.byContradiction q57)

end World
end OAI.NumberTheory.RankCircuits.Virtual
