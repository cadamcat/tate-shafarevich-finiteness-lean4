-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.PF.Penalty

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S K : Type} [Field K] {P : Market V S}

open Filter Topology

lemma max_two {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] [Nonempty A] [Nonempty B]
    (f : A → B → ℝ) (c : Continuous (Function.uncurry f)) :
    ∃ x y, ∀ a b, f a b ≤ f x y := by
  obtain ⟨⟨x,y⟩,_,h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.continuousOn
  exact ⟨x,y,fun a b => h (Set.mem_univ (a,b))⟩

structure Auction {A E : Type*} [TopologicalSpace A]
    (f : A → Stock E) (score : A → ℝ) : Prop where
  offers : Offers f
  nn : ∀ a, 0 ≤ f a
  cont : Continuous score
  mix : ∀ a b, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    ∃ c, f c = t • f a + (1-t) • f b ∧ t * score a + (1-t) * score b ≤ score c

namespace Session

variable (s : Session P K)

/-- An option to render a bundle into a mixture of two replacements
with minimum gain. -/
def Exchange (x y z : Stock (Goods S K)) (g : ℝ) : Prop :=
  ∀ b, 0 ≤ b → ∀ r : ℝ, 0 < r → ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    s.Q (b + r • x) + r * g ≤ s.Q (b + r • (t • y + (1-t) • z))

def Stable (p : (Goods S K) → ℝ) : Prop :=
  ∀ x y z g, s.Exchange x y z g →
    bill p x + g ≤ max (bill p y) (bill p z)


variable {A : Type*} [TopologicalSpace A] {f : A → Stock (Goods S K)} {score : A → ℝ}

private structure Best (f : A → Stock (Goods S K)) (score : A → ℝ) (p : Penalty (Goods S K))
    (a : A) (m : Stock (Goods S K)) : Prop where
  ok : p.Ok m
  top (b : A) (n : Stock (Goods S K)) (hn : p.Ok n) :
    s.Q (f b + n) + score b - p.cost n ≤
      s.Q (f a + m) + score a - p.cost m

variable {s} (h : Auction f score) {p : Penalty (Goods S K)} {a : A} {m : Stock (Goods S K)}

include h

private lemma clears (hb : s.Best f score p a m) (hi : p.Inside m)
    (hf : ∀ a, On p.s (f a)) (b : A) :
    bill (p.price m) (f b) + score b ≤ bill (p.price m) (f a) + score a := by
  by_contra! hh
  have hd : bill (p.price m) (f a - f b) < score b - score a := by
    rw [map_sub]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := DFunLike.coe (bill (Penalty.price p m)) (f a)
     let q3 := DFunLike.coe (bill (Penalty.price p m)) (f b)
     let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q5 := Cash.Proof.pre (score a) 1 Cash.Proof.eps
     have q6 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q7 := Cash.Proof.pre (score b) 1 Cash.Proof.eps
     have q8 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q9 := Cash.Proof.both _ _ _ _ _ _ _ q6 q8 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.ajs ℝ _ _ _)) q9
     let q11 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q12 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q12
     let q14 := Cash.Proof.pre q2 1 Cash.Proof.eps
     let q15 := Cash.Proof.leaf ⟨1, 0, 0⟩ q14
     let q16 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q13 (@Cash.Proof.aj ℝ q4 q15 q16)
     have q18 := @Cash.Proof.aj ℝ q4 q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
     have q19 := @Cash.Proof.ajs ℝ q4 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
     have q20 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q16)
     have q21 := Cash.Proof.normSub _ _ _ _ _ q17 q10 (Cash.Proof.both _ _ _ _ _ _ _ q18 q19 q20)
     have q23 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (score b)) (@Cash.Proof.ajs ℝ _ _ _)
     have q24 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (score a)) q18
     have q25 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q26 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q27 := @Cash.Proof.both ℝ _ q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) Cash.Proof.z Cash.Proof.z Cash.Proof.z q25 q26 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
     have q28 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ q11)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q14) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5))
     have q29 := Cash.Proof.normSub _ _ _ _ _ q23 (Cash.Proof.normNeg _ _ _ q24 q27) q28
     have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q29 hh
     have q32 := fun (q1 : ¬q2 - q3 < score b - score a) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q31 := (Cash.Proof.hadd _ _ _ _ _ q22 q30
       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q27 (@Cash.Proof.both ℝ _ _ q16 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ q11 _ _ rfl) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q31 :)
     exact Classical.byContradiction q32)
  have hon := (hf a).sub (hf b)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 :=
    Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,⟨⟨ht,ht'⟩,ho⟩,he⟩ :=
    ((hp.and (p.feasible hi hon)).and (p.expense m hon hd)).exists
  obtain ⟨c,hc,hs⟩ := h.mix b a t ht.le ht'
  have v := hb.top c _ ho
  rw [show f c + (m + t • (f a - f b)) = f a + m by rw [hc]; module] at v
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q3 := Q s (f a + m)
   have q4 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normAtom ℝ q2 (score c)) (@Cash.Proof.ajs ℝ _ _ _)
   let q5 := Penalty.cost p (m + t • (f a - f b))
   let q6 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q7 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 q5) q7
   let q9 := Cash.Proof.pre (score c) 1 Cash.Proof.eps
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q6
   let q12 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   have q14 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q11 q10) q13
   have q15 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q10 q11) q14
   have q16 := @Cash.Proof.cLeaf ℝ q2 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q18 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
   have q20 := @Cash.Proof.both ℝ _ q11 q10 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9) Cash.Proof.z Cash.Proof.z Cash.Proof.z q17 q18 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q21 := Cash.Proof.both _ _ _ _ _ _ _ q20 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q22 := @Cash.Proof.normNeg _ q2 _ _ _ (Cash.Proof.normSub _ _ _ _ _ q4 q8 q15) q21
   let q23 := Cash.Proof.pre (score a) 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   have q25 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q3) (@Cash.Proof.normAtom ℝ q2 (score a)) (@Cash.Proof.aj ℝ q2 q13 q24)
   let q26 := Cash.Proof.pre (Penalty.cost p m) 1 Cash.Proof.eps
   have q27 := @Cash.Proof.cLeaf ℝ q2 q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Penalty.cost p m)) q27
   have q29 := @Cash.Proof.aj ℝ q2 q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   let q30 := Cash.Proof.node q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26)
   have q31 := Cash.Proof.left1 _ _ _ _ _ q29 (@Cash.Proof.aj ℝ q2 q13 q30)
   have q32 := @Cash.Proof.left0 ℝ _ q13 q30 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) Cash.Proof.z q30 q16 (@Cash.Proof.azl ℝ q2 q30)
   have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) q30
   have q34 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q25 q28 q31) q22 (Cash.Proof.right1 _ _ _ _ _ q32 q33)
   have q35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 v
   have q36 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (score b) 1 Cash.Proof.eps)
   have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL t _ _ _ 1 q36) rfl
   have q38 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps)
   have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (score a) _ _ _ 1 q38) rfl
   have q40 := Cash.Proof.mulR _ _ _ _ _ _ q37 q39 (@Cash.Proof.ajs ℝ _ _ _)
   have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q24 _ (@Cash.Proof.normAtom ℝ q2 (score a))
     (@Cash.Proof.cLeaf ℝ _ q23 _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _)) q40
   have q42 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Penalty.cost p m)) q41 (@Cash.Proof.ajs ℝ _ _ _)
   have q43 := Cash.Proof.normSub _ _ _ _ _ q42 q8 (@Cash.Proof.ajs ℝ _ _ q11)
   have q44 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q43 he
   have q45 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t) q45
   have q47 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 Cash.Proof.eps))
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q46 q47
   have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q23) rfl
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR (score a) _ _ _ 1 q38) rfl
   have q51 := Cash.Proof.mulL _ _ _ _ _ _ q49 q50 (@Cash.Proof.ajs ℝ _ q24 _)
   have q52 := Cash.Proof.normMul _ _ _ _ _ q48 (@Cash.Proof.normAtom ℝ q2 (score a)) q51
   have q53 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normMul ℝ _ t _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t) (@Cash.Proof.normAtom ℝ _ _) q37) q52 (@Cash.Proof.right0 ℝ _ _ q24 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q24))
   have q54 := @Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q55 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (score a) 1 (Cash.Proof.pre t 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre t 1 (Cash.Proof.pre (score b) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q58 := Cash.Proof.both _ _ _ _ _ _ _ q57 q54 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
   have q59 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (score c)) (Cash.Proof.normNeg _ _ _ q53 q58) (@Cash.Proof.aj ℝ _ q10 _)
   have q60 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q59 hs
   have q61 := Cash.Proof.hadd _ _ _ _ _ q44 q60 (@Cash.Proof.both ℝ _ q11 _ q10 _ _ _ _ (@Cash.Proof.aj ℝ _ q11 q10) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q57 (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q62 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q35 q61 (@Cash.Proof.both ℝ _ _ q30 _ _ _ _ _ (@Cash.Proof.both ℝ _ q19 _ q11 q10 _ _ _ q7 (@Cash.Proof.cLeaf ℝ _ q9 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
     (@Cash.Proof.both ℝ _ q24 _ _ _ _ _ _ q54 (@Cash.Proof.cLeaf ℝ _ q26 _ _ rfl) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azl ℝ q2 Cash.Proof.z))
   exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q62))


private lemma obeys (hb : s.Best f score p a m) (hi : p.Inside m)
    {x y z g} (hx : On p.s x) (hy : On p.s y) (hz : On p.s z) (he : s.Exchange x y z g) :
    let q := bill (p.price m)
    q x + g ≤ max (q y) (q z) := by
  intro q
  by_contra! hh
  have h1 : q (y-x) < g := by rw [map_sub]; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qqi1 _
                                             let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have qq3 := @Cash.Rules.max_rule ℝ qq2 (DFunLike.coe q y) (DFunLike.coe q z)
                                             have qq4 := @Cash.Proof.normAtom ℝ qq2 (max (DFunLike.coe q y) (DFunLike.coe q z))
                                             have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (DFunLike.coe q y) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q y)) qq5
                                             have qq7 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q y) 1 Cash.Proof.eps))
                                             have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq4 qq6 qq7) (And.left qq3)
                                             have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 g) qq9
                                             have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q x)) qq11
                                             have qq13 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q y) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q x) 1 Cash.Proof.eps))
                                             have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q y)) qq12 qq13
                                             have qq15 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q y) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                             have qq17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q x)) (@Cash.Proof.normAtom ℝ qq2 g) (@Cash.Proof.aj ℝ _ _ _)
                                             have qq18 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq19 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y)
                                               (DFunLike.coe q z)) 1 Cash.Proof.eps))
                                             have qq20 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                               (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps)))
                                             have qq21 := Cash.Proof.normSub _ _ _ _ _ qq17 (Cash.Proof.normNeg _ _ _ qq4 qq18) (Cash.Proof.left1 _ _ _ _ _ qq19 qq20)
                                             have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 hh
                                             have qq25 := fun (qq1 : ¬DFunLike.coe q y - DFunLike.coe q x < g) => have qq16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq14 qq10 qq15)
                                               (Cash.Proof.negLT _ _ _ qq1) :); have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq16 qq22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                               have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq18 (@Cash.Proof.azl ℝ _ _)) :);
                                               (Cash.Proof.hfalse qq24 :)
                                             exact Classical.byContradiction qq25)
  have h2 : q (z-x) < g := by rw [map_sub]; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qqi1 _
                                             let qq2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                             have qq3 := @Cash.Rules.max_rule ℝ qq2 (DFunLike.coe q y) (DFunLike.coe q z)
                                             have qq4 := @Cash.Proof.normAtom ℝ qq2 (max (DFunLike.coe q y) (DFunLike.coe q z))
                                             have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (DFunLike.coe q z) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q z)) qq5
                                             have qq7 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q z) 1 Cash.Proof.eps))
                                             have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq4 qq6 qq7) (And.left (And.right qq3))
                                             have qq9 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 g) qq9
                                             have qq11 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q x)) qq11
                                             have qq13 := @Cash.Proof.ajs ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q z) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q x) 1 Cash.Proof.eps))
                                             have qq14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q z)) qq12 qq13
                                             have qq15 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                               (DFunLike.coe q z) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                             have qq17 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq2 (DFunLike.coe q x)) (@Cash.Proof.normAtom ℝ qq2 g) (@Cash.Proof.aj ℝ _ _ _)
                                             have qq18 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have qq19 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y)
                                               (DFunLike.coe q z)) 1 Cash.Proof.eps))
                                             have qq20 := @Cash.Proof.aj ℝ qq2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (DFunLike.coe q x) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps))
                                               (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (max (DFunLike.coe q y) (DFunLike.coe q z)) 1 Cash.Proof.eps)))
                                             have qq21 := Cash.Proof.normSub _ _ _ _ _ qq17 (Cash.Proof.normNeg _ _ _ qq4 qq18) (Cash.Proof.left1 _ _ _ _ _ qq19 qq20)
                                             have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 hh
                                             have qq25 := fun (qq1 : ¬DFunLike.coe q z - DFunLike.coe q x < g) => have qq16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq14 qq10 qq15)
                                               (Cash.Proof.negLT _ _ _ qq1) :); have qq23 := (Cash.Proof.hadd _ _ _ _ _ qq16 qq22 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                               have qq24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq8 qq23 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) qq18 (@Cash.Proof.azl ℝ _ _)) :);
                                               (Cash.Proof.hfalse qq24 :)
                                             exact Classical.byContradiction qq25)
  have hn : On p.s (-x) := by simpa using hx.smul (-1)
  obtain ⟨r,hr,hw,hY,hZ,eY,eZ⟩ :
      ∃ r : ℝ, 0 < r ∧ p.Ok (m + r • -x) ∧ p.Ok (m + r • (y-x)) ∧ p.Ok (m + r • (z-x)) ∧
        p.cost (m + r • (y-x)) < p.cost m + r*g ∧
        p.cost (m + r • (z-x)) < p.cost m + r*g := by
    apply Eventually.exists (f := 𝓝[>] (0:ℝ))
    filter_upwards [self_mem_nhdsWithin, p.feasible hi hn, p.feasible hi (hy.sub hx),
      p.feasible hi (hz.sub hx), p.expense m (hy.sub hx) h1, p.expense m (hz.sub hx) h2]
      with _ a b c d e f using ⟨a,b,c,d,e,f⟩
  obtain ⟨t,t0,t1,ht⟩ := he _ (add_nonneg (h.nn a) hw.lo) r hr

  let Y := m + r • (y-x)
  let Z := m + r • (z-x)
  rw [show f a + (m + r • -x) + r • x = f a + m by module,
      show f a + (m + r • -x) + r • (t • y + (1 - t) • z) =
        f a + (t • Y + (1-t) • Z) by dsimp [Y,Z]; module] at ht
  have htop := hb.top a _ (p.mix_ok hY hZ t0 t1)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 _
   let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let qq4 := Cash.Proof.pre t 1 Cash.Proof.eps
   have qq5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq3) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq6 := @Cash.Proof.azr ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4)
   have qq7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t) qq5 qq6
   have qq8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq7 t0
   have qq9 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre g 1 Cash.Proof.eps)
   have qq10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL r _ _ _ 1 qq9) rfl
   have qq11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 r) (@Cash.Proof.normAtom ℝ qq3 g) qq10
   have qq12 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p m)) qq11 (@Cash.Proof.aj ℝ _ _ _)
   let qq13 := m + r • (y - x)
   let qq14 := Cash.Proof.pre (Penalty.cost p qq13) 1 Cash.Proof.eps
   have qq15 := @Cash.Proof.cLeaf ℝ qq3 qq14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p qq13)) qq15
   let qq17 := Cash.Proof.pre (Penalty.cost p m) 1 Cash.Proof.eps
   let qq18 := Cash.Proof.pre r 1 (Cash.Proof.pre g 1 Cash.Proof.eps)
   let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq18
   let qq20 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq14
   have qq21 := @Cash.Proof.ajs ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) qq19) qq20
   have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq12 qq16 qq21) eY
   have qq23 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq17)
   have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq23 rfl
   have qq25 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq18)
   have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq25 rfl
   have qq27 := Cash.Proof.mulR _ _ _ _ _ _ qq24 qq26 (@Cash.Proof.ajs ℝ _ _ _)
   have qq28 := @Cash.Proof.preL ℝ _ t Cash.Proof.eps qq14 qq14 1 (@Cash.Proof.epsL ℝ qq3 qq14)
   have qq29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq28 (@Eq.refl Bool true)
   let qq30 := Cash.Proof.pre t 1 qq14
   let qq31 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq30
   have qq32 := @Cash.Proof.aj ℝ qq3 qq31 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 qq18)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t 1 qq17)))
   have qq33 := Cash.Proof.hmul _ _ _ _ _ qq8 qq22 (Cash.Proof.mulR _ _ _ _ _ _ qq29 qq27 qq32)
   let qq34 := m + r • (z - x)
   let qq35 := Cash.Proof.pre (Penalty.cost p qq34) 1 Cash.Proof.eps
   have qq36 := @Cash.Proof.cLeaf ℝ qq3 qq35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p qq34)) qq36
   let qq38 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq35
   have qq39 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) (Cash.Proof.node qq38 qq19)
   have qq40 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq19 qq38) qq39
   have qq41 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq12 qq37 qq40) eZ
   have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq17) rfl
   have qq43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq35) (@Eq.refl Bool true)
   have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq18) rfl
   have qq45 := @Cash.Proof.mulR ℝ _ qq38 qq19 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq38 qq19 (Cash.Proof.node qq38 qq19) qq43 qq44 (@Cash.Proof.aj ℝ qq3 qq38 qq19)
   have qq46 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq23 rfl
   have qq47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq25 rfl
   have qq48 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ qq3 qq35)
   have qq49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq48 rfl
   let qq50 := Cash.Proof.pre t 1 qq35
   let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq50
   let qq52 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 qq18)
   have qq53 := Cash.Proof.mulR _ _ _ _ _ _ qq49 qq47 (@Cash.Proof.ajs ℝ qq3 qq51 qq52)
   let qq54 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre t 1 qq17)
   have qq55 := @Cash.Proof.ajs ℝ qq3 qq54 (Cash.Proof.node qq52 qq51)
   have qq56 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ qq42 qq45 qq39) (Cash.Proof.mulR _ _ _ _ _ _ qq46 qq53 qq55) (@Cash.Proof.both ℝ _ _ _ _ qq54 _ _ _ (@Cash.Proof.right0 ℝ _ qq52 qq51 _ _ _
     (@Cash.Proof.ajs ℝ _ _ qq52) (@Cash.Proof.aj ℝ _ _ qq51)) (@Cash.Proof.ajs ℝ _ _ qq54) (@Cash.Proof.aj ℝ _ _ _))
   let qq57 := Q s (f a + (t • qq13 + (1 - t) • qq34))
   have qq58 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Q s (f a + m))) qq11 (@Cash.Proof.aj ℝ _ _ qq19)
   let qq59 := Cash.Proof.pre (Q s (f a + m)) 1 Cash.Proof.eps
   have qq60 := @Cash.Proof.cLeaf ℝ qq3 qq59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq61 := @Cash.Proof.cLeaf ℝ qq3 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq62 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq61 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   let qq63 := Cash.Proof.pre qq57 1 Cash.Proof.eps
   let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq63
   let qq65 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq18
   have qq66 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) (Cash.Proof.node qq64 qq65)
   have qq67 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq64 qq65) qq66
   have qq68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq57) (Cash.Proof.normNeg _ _ _ qq58 qq62) qq67
   have qq69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq68 ht
   have qq70 := @Cash.Proof.ajs ℝ qq3 qq64 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (score a) 1 Cash.Proof.eps))
   have qq71 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq57) (@Cash.Proof.normAtom ℝ qq3 (score a)) qq70
   let qq72 := Penalty.cost p (t • Y + (1 - t) • Z)
   let qq73 := Cash.Proof.pre qq72 1 Cash.Proof.eps
   have qq74 := @Cash.Proof.cLeaf ℝ qq3 qq73 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq75 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 qq72) qq74
   let qq76 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq73
   have qq77 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (score a) 1 Cash.Proof.eps)) (Cash.Proof.node qq76 qq64)
   have qq78 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq64 qq76) qq77
   have qq79 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (score a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq80 := @Cash.Proof.cLeaf ℝ qq3 qq73 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq81 := @Cash.Proof.cLeaf ℝ qq3 qq63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq82 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq63
   have qq83 := @Cash.Proof.both ℝ _ qq76 qq64 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq73) qq82 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq80 qq81 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq84 := Cash.Proof.both _ _ _ _ _ _ _ qq79 qq83 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq85 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq71 qq75 qq78) qq84
   have qq86 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Q s (f a + m))) (@Cash.Proof.normAtom ℝ qq3 (score a)) (@Cash.Proof.ajs ℝ _ _ _)
   have qq87 := @Cash.Proof.cLeaf ℝ qq3 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p m)) qq87
   let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq59
   let qq90 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
   have qq91 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (score a) 1 Cash.Proof.eps)) (Cash.Proof.node qq90 qq89)
   have qq92 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq3 qq89 qq90) qq91
   let qq93 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq73) qq82
   let qq94 := Cash.Proof.node qq89 qq93
   have qq95 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq89 qq93) (@Cash.Proof.aj ℝ qq3 qq90 qq94)
   have qq96 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.node qq90 qq94)
   have qq97 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq86 qq88 qq92) qq85 (Cash.Proof.both _ _ _ _ _ _ _ qq79 qq95 qq96)
   have qq98 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq97 htop
   have qq99 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq3 t) qq99
   have qq101 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4)
   have qq102 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq3) qq100 qq101
   have qq103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq35) rfl
   have qq104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq48 rfl
   let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq35
   let qq106 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq50
   have qq107 := Cash.Proof.mulL _ _ _ _ _ _ qq103 qq104 (@Cash.Proof.ajs ℝ qq3 qq105 qq106)
   have qq108 := Cash.Proof.normMul _ _ _ _ _ qq102 (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p qq34)) qq107
   have qq109 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq28 rfl
   let qq110 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq30
   have qq111 := @Cash.Proof.normMul ℝ _ t (Penalty.cost p qq13) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) qq110 (@Cash.Proof.normAtom ℝ qq3 t) (@Cash.Proof.normAtom ℝ qq3 (Penalty.cost p qq13)) qq109
   let qq112 := Cash.Proof.node qq106 qq105
   have qq113 := Cash.Proof.normAdd _ _ _ _ _ qq111 qq108 (@Cash.Proof.aj ℝ qq3 qq110 qq112)
   have qq114 := Cash.Proof.normSub _ _ _ _ _ qq113 qq75 (@Cash.Proof.left1 ℝ _ qq110 qq112 qq76 _ _ (@Cash.Proof.left1 ℝ _ qq106 qq105 qq76 _ _ (@Cash.Proof.ajs ℝ _ qq105 qq76) (@Cash.Proof.aj ℝ _ qq106 _)) (@Cash.Proof.aj ℝ _ qq110 _))
   have qq115 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq114 (@Penalty.convex (Goods S K) p _ t0 t1 Y Z)
   let qq116 := Cash.Proof.node qq105 qq82
   have qq117 := Cash.Proof.both _ _ _ _ _ _ _ qq74 (@Cash.Proof.ajs ℝ qq3 qq82 qq105) (@Cash.Proof.azl ℝ qq3 qq116)
   have qq118 := Cash.Proof.left1 _ _ _ _ _ qq117 (@Cash.Proof.aj ℝ qq3 qq89 qq116)
   let qq119 := Cash.Proof.node qq90 qq106
   let qq120 := Cash.Proof.node qq89 qq116
   have qq121 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq3 qq90 qq106) qq118 (@Cash.Proof.aj ℝ qq3 qq119 qq120)
   have qq122 := @Cash.Proof.aj ℝ qq3 qq110 (Cash.Proof.node qq119 qq120)
   have qq123 := Cash.Proof.hadd _ _ _ _ _ qq98 qq115 (Cash.Proof.right1 _ _ _ _ _ qq121 qq122)
   have qq124 := @Cash.Proof.cLeaf ℝ qq3 qq59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq125 := @Cash.Proof.right1 ℝ _ qq105 qq82 qq64 Cash.Proof.z qq105 qq81 (@Cash.Proof.azr ℝ qq3 qq105)
   let qq126 := Cash.Proof.node qq105 qq65
   have qq127 := @Cash.Proof.left0 ℝ _ qq64 qq65 qq116 qq105 qq126 qq125 (@Cash.Proof.aj ℝ qq3 qq105 qq65)
   have qq128 := Cash.Proof.both _ _ _ _ _ _ _ qq124 qq127 (@Cash.Proof.azl ℝ qq3 qq126)
   have qq129 := @Cash.Proof.right1 ℝ _ qq119 qq120 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) (Cash.Proof.node qq64 qq65)) qq126 (Cash.Proof.node qq119 qq126) qq128 (@Cash.Proof.aj ℝ qq3 qq119 qq126)
   have qq130 := @Cash.Proof.aj ℝ qq3 qq110 (Cash.Proof.node qq119 qq126)
   have qq131 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq69 qq123 (Cash.Proof.right1 _ _ _ _ _ qq129 qq130)
   have qq132 := @Cash.Proof.cLeaf ℝ qq3 qq50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq133 := @Cash.Proof.left1 ℝ _ qq52 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) qq90 Cash.Proof.z qq52 qq87 (@Cash.Proof.azr ℝ qq3 qq52)
   have qq134 := Cash.Proof.both _ _ _ _ _ _ _ qq133 qq132 (@Cash.Proof.azr ℝ qq3 qq52)
   have qq135 := @Cash.Proof.cLeaf ℝ qq3 qq35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq136 := @Cash.Proof.both ℝ _ qq38 qq19 qq105 qq65 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq135 qq61 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq137 := @Cash.Proof.left1 ℝ _ qq54 (Cash.Proof.node qq38 qq19) qq126 Cash.Proof.z qq54 qq136 (@Cash.Proof.azr ℝ qq3 qq54)
   have qq138 := Cash.Proof.both _ _ _ _ _ _ _ qq134 qq137 (@Cash.Proof.aj ℝ qq3 qq52 qq54)
   have qq139 := @Cash.Proof.aj ℝ qq3 qq110 (Cash.Proof.node qq52 qq54)
   have qq142 := fun (qq2 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq4))) => have qq140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
     (Cash.Proof.hmul _ _ _ _ _ qq2 qq41 qq56) qq131 (Cash.Proof.right1 _ _ _ _ _ qq138 qq139) :); have qq141 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq33 qq140 (@Cash.Proof.both ℝ _ qq31 _ qq110 _ _ _ _
     (@Cash.Proof.cLeaf ℝ _ qq30 _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ qq52 qq54 _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq3 Cash.Proof.z))
     (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)) :); (Cash.Proof.hfalse qq141 :)
   have qq145 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq50) (@Eq.refl Bool true)
   have qq146 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq3 qq35) (@Eq.refl Bool true)
   have qq147 := @Cash.Proof.mulL ℝ _ qq106 qq105 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq51 qq38 (Cash.Proof.node qq51 qq38) qq145 qq146 (@Cash.Proof.aj ℝ qq3 qq51 qq38)
   have qq148 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq149 := @Cash.Proof.cLeaf ℝ qq3 qq4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq150 := Cash.Proof.both _ _ _ _ _ _ _ qq148 qq149 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 qq14) rfl
   have qq153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq28 rfl
   have qq154 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) qq31
   have qq157 := Cash.Proof.hadd _ _ _ _ _ qq115 qq22 (@Cash.Proof.both ℝ _ qq110 _ qq20 _ _ _ _ (@Cash.Proof.ajs ℝ _ qq110 qq20) (@Cash.Proof.both ℝ _ qq106 _ _ qq19 _ _ _ (@Cash.Proof.ajs ℝ _ qq106 _) (@Cash.Proof.aj ℝ _ _ qq19)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq158 := @Cash.Proof.cLeaf ℝ qq3 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq159 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) qq106 qq90 Cash.Proof.z qq106 qq158 (@Cash.Proof.azl ℝ qq3 qq106)
   let qq160 := Cash.Proof.node qq116 qq19
   have qq161 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node qq76 qq105) qq19 qq93 qq116 qq160 qq117 (@Cash.Proof.aj ℝ qq3 qq116 qq19)
   have qq162 := Cash.Proof.left1 _ _ _ _ _ qq161 (@Cash.Proof.aj ℝ qq3 qq89 qq160)
   let qq163 := Cash.Proof.node qq89 qq160
   have qq164 := Cash.Proof.both _ _ _ _ _ _ _ qq159 qq162 (@Cash.Proof.aj ℝ qq3 qq106 qq163)
   have qq165 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.node qq20 qq110) (Cash.Proof.node qq106 qq163)
   have qq166 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq98 qq157 (Cash.Proof.right1 _ _ _ _ _ qq164 qq165)
   have qq167 := @Cash.Proof.cLeaf ℝ qq3 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq168 := Cash.Proof.both _ _ _ _ _ _ _ qq125 qq167 (@Cash.Proof.azr ℝ qq3 qq105)
   have qq169 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq59) (Cash.Proof.node qq64 qq65) qq89 qq160 Cash.Proof.z qq105 qq105 qq124 qq168 (@Cash.Proof.azl ℝ qq3 qq105)
   have qq170 := Cash.Proof.right1 _ _ _ _ _ qq169 (@Cash.Proof.aj ℝ qq3 qq106 qq105)
   have qq171 := @Cash.Proof.cLeaf ℝ qq3 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq172 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) qq31 qq20 qq110 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq15 qq171 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq173 := Cash.Proof.both _ _ _ _ _ _ _ qq172 qq170 (@Cash.Proof.azl ℝ qq3 qq112)
   have qq175 := Cash.Proof.both _ _ _ _ _ _ _ qq132 qq135 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
   have qq177 := fun (qq143 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq4))) => have qq144 := (Cash.Proof.heqMul _ _ _ (@Cash.Proof.heq ℝ _ _ _
     (@Cash.Proof.certify ℝ _ _ t _ _ qq102 t1) qq143 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ qq4 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ qq3 Cash.Proof.z))) qq107 :); have qq151 := (Cash.Proof.heq _ _ (@Cash.Proof.certify ℝ _ _ t _ _ qq102 t1) qq143 qq150 :); have qq155 := (Cash.Proof.heqMul _ _ _ qq151
     (Cash.Proof.mulL _ _ _ _ _ _ qq152 qq153 qq154) :); have qq156 := (Cash.Proof.hadd _ _ _ _ _ qq69 qq155 (@Cash.Proof.ajs ℝ _ _ _) :); have qq174 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq156 qq166 qq173 :);
     have qq176 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq144 qq147) qq174 qq175 :); (Cash.Proof.hfalse qq176 :)
   have qq178 := Or.elim (@Cash.Proof.branchStrong ℝ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))) qq142 qq177
   exact Classical.byContradiction (fun (qq1 : ¬False) => qq178))

omit h

private def weight (s : Session P K) (i : Goods S K) :=
  |s.k * s.high i| + P.spread * size i + 1

include h

variable [Fintype V] [Nonempty V]

private lemma inside (hb : s.Best f score p a m) (hw : p.w = s.weight) :
    p.Inside m := by
  refine ⟨hb.ok, fun i hi => ?_⟩
  let z := m + (p.δ - m i) • lot i
  obtain ⟨hz,e⟩ := p.reset hb.ok hi
  have ht : p.w i / p.δ * (m i - p.δ)^2 ≤ s.Q (f a + m) - s.Q (f a + z) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     let q2 := p.w i
     let q3 := DFunLike.coe m i
     let q4 := Q s (f a + m)
     let q5 := Q s (f a + z)
     let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q7 := p.δ⁻¹
     let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
     have q9 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q8)
     have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
     have q11 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q7) q10
     have q12 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre p.δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 p.δ) q12
     have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3) q13 (@Cash.Proof.aj ℝ _ _ _)
     have q15 := Cash.Proof.preB q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
     let q17 := Cash.Proof.pre q3 1 Cash.Proof.eps
     have q18 := Cash.Proof.preR p.δ _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q17)
     have q19 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q18 rfl
     let q20 := Cash.Proof.pre q3 2 Cash.Proof.eps
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
     let q22 := Cash.Proof.pre p.δ 1 q17
     let q23 := Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     have q24 := Cash.Proof.mulR _ _ _ _ _ _ q16 q19 (@Cash.Proof.aj ℝ q6 q21 q23)
     have q25 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
     have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
     have q27 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)
     have q30 := @Cash.Proof.mulR ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre p.δ 1 Cash.Proof.eps)) q23 q29
       (Cash.Proof.node q29 q23) q26 q28 (@Cash.Proof.ajs ℝ q6 q23 q29)
     have q31 := @Cash.Proof.aLeaf ℝ q6 q22 (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) rfl
     have q32 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q21 q29) (Cash.Proof.leaf ⟨0, 2, 0⟩ q22)
     have q33 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q21 q29) q31 q32
     have q34 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q14) (Cash.Proof.mulL _ _ _ _ _ _ q24 q30 q33)
     have q35 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q20)
     have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q35) (@Eq.refl Bool true)
     have q37 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q6 q8)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q37) (@Eq.refl Bool true)
     have q39 := Cash.Proof.mulR _ _ _ _ _ _ q36 q38 (@Cash.Proof.ajs ℝ _ _ _)
     have q40 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q17)
     have q41 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preR p.δ _ _ _ 1 q40)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q41 (@Eq.refl Bool true)
     have q43 := Cash.Proof.mulR _ _ _ _ _ _ q39 q42 (@Cash.Proof.ajs ℝ _ _ _)
     have q44 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.δ) q11) q34 q43
     let q45 := Penalty.cost p (m + (p.δ - q3) • lot i)
     let q46 := Cash.Proof.pre q45 1 Cash.Proof.eps
     have q47 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q45) q47
     let q49 := Cash.Proof.pre (Penalty.cost p m) 1 Cash.Proof.eps
     let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q46
     have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Penalty.cost p m)) q48 (@Cash.Proof.ajs ℝ q6 q50 q51)
     have q53 := @Cash.Proof.cLeaf ℝ q6 q46 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q54 := @Cash.Proof.cLeaf ℝ q6 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q46
     let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q49
     have q57 := @Cash.Proof.both ℝ _ q51 q50 q55 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q58 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q52 q57) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q59 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 e
     let q60 := Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 2 q8)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q60) (@Eq.refl Bool true)
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q46) (@Eq.refl Bool true)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q49) rfl
     let q64 := Cash.Proof.node q51 q50
     have q65 := @Cash.Proof.mulL ℝ _ q55 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q51 q50 q64 q62 q63 (@Cash.Proof.aj ℝ q6 q51 q50)
     let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
     have q67 := Cash.Proof.mulL _ _ _ _ _ _ q61 q65 (@Cash.Proof.aj ℝ q6 q66 q64)
     let q68 := Cash.Proof.pre q2 1 (Cash.Proof.pre q7 1 q20)
     have q69 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q68) (@Eq.refl Bool true)
     let q70 := Cash.Proof.node q66 q64
     let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
     have q72 := Cash.Proof.mulL _ _ _ _ _ _ q67 q69 (@Cash.Proof.aj ℝ q6 q70 q71)
     let q73 := Cash.Proof.pre q2 1 (Cash.Proof.pre p.δ 1 (Cash.Proof.pre q7 1 q17))
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q73) (@Eq.refl Bool true)
     let q75 := Cash.Proof.leaf ⟨2, 0, 0⟩ q73
     let q76 := Cash.Proof.node q70 q71
     have q77 := Cash.Proof.mulL _ _ _ _ _ _ q74 q72 (@Cash.Proof.aj ℝ q6 q75 q76)
     let q78 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q79 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q80 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) q79
     let q81 := Cash.Proof.pre q4 1 Cash.Proof.eps
     let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ q81
     let q83 := Cash.Proof.leaf ⟨0, 1, 0⟩ q78
     have q84 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q80 (@Cash.Proof.ajs ℝ q6 q82 q83)
     have q85 := @Cash.Proof.cLeaf ℝ q6 q78 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q86 := @Cash.Proof.cLeaf ℝ q6 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := Cash.Proof.both _ _ _ _ _ _ _ q85 q86 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q88 := Cash.Proof.normSub _ _ _ _ _ q44 (Cash.Proof.normNeg _ _ _ q84 q87) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q90 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q5) (@Cash.Proof.normAtom ℝ q6 (score a)) (@Cash.Proof.aj ℝ _ _ _)
     let q91 := Cash.Proof.pre (score a) 1 Cash.Proof.eps
     let q92 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
     let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q78
     let q94 := Cash.Proof.node q51 q92
     have q95 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q92 q51) (@Cash.Proof.aj ℝ q6 q93 q94)
     have q96 := @Cash.Proof.cLeaf ℝ q6 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q97 := Cash.Proof.both _ _ _ _ _ _ _ q53 q96 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q98 := @Cash.Proof.both ℝ _ q93 q94 q83 (Cash.Proof.node q55 (Cash.Proof.leaf ⟨0, 1, 0⟩ q91)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q79 q97 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q99 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normSub _ _ _ _ _ q90 q48 q95) q98
     have q100 := @Cash.Proof.left0 ℝ _ q92 q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ q91) Cash.Proof.z q82 q96 (@Cash.Proof.azl ℝ q6 q82)
     let q101 := Cash.Proof.node q55 q56
     have q102 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q56 q55) q100 (@Cash.Proof.aj ℝ q6 q101 q82)
     have q103 := @Cash.Proof.aj ℝ q6 q83 (Cash.Proof.node q101 q82)
     have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q56 _ (@Cash.Proof.normAdd ℝ _ q4 _ q82 _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.ajs ℝ _ q82 _))
       (@Cash.Proof.normNeg ℝ _ _ q50 q56 (@Cash.Proof.normAtom ℝ q6 (Penalty.cost p m)) q54) (@Cash.Proof.ajs ℝ _ _ q56)) q99 (Cash.Proof.right1 _ _ _ _ _ q102 q103)
     have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 (@Best.top V S K _ P s A f score p a m hb a _ hz)
     let q106 := Cash.Proof.leaf ⟨0, 2, 0⟩ q73
     have q107 := Cash.Proof.left1 _ _ _ _ _ q79 (@Cash.Proof.azr ℝ q6 q106)
     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     have q109 := @Cash.Proof.cLeaf ℝ q6 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
     have q111 := Cash.Proof.left0 _ _ _ _ _ q109 (@Cash.Proof.azl ℝ q6 q110)
     let q112 := Cash.Proof.node q108 q101
     have q113 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q108 q101) q111 (@Cash.Proof.aj ℝ q6 q112 q110)
     let q114 := Cash.Proof.node q112 q110
     have q115 := Cash.Proof.both _ _ _ _ _ _ _ q107 q113 (@Cash.Proof.aj ℝ q6 q106 q114)
     have q116 := @Cash.Proof.cLeaf ℝ q6 q73 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q117 := @Cash.Proof.cLeaf ℝ q6 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q118 := @Cash.Proof.both ℝ _ q66 q64 q108 q101 Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q57 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q119 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := @Cash.Proof.both ℝ _ q70 q71 q112 q110 Cash.Proof.z Cash.Proof.z Cash.Proof.z q118 q119 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q121 := @Cash.Proof.both ℝ _ q75 q76 q106 q114 Cash.Proof.z Cash.Proof.z Cash.Proof.z q116 q120 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
     have q123 := fun (q1 : ¬q2 / p.δ * (q3 - p.δ) ^ 2 ≤ q4 - q5) => have q89 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q88 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
       (Cash.Proof.heqMul _ _ _ q59 q77) (Cash.Proof.hadd _ _ _ _ _ q89 q105 q115) q121 :); (Cash.Proof.hfalse q122 :)
     exact Classical.byContradiction q123)
  have hd := smul_nonneg p.small.le (lot_nn i)
  have hsz := size_nonneg i
  have hsp := P.spread_pos
  have hp := p.small
  rw [hw, weight] at ht
  constructor

  · refine lt_of_le_of_ne (hb.ok.lo i) (fun h0 => ?_)
    have hi' : m i = 0 := h0.symm
    rw [hi'] at ht
    have h1 := (s.Q_inc (add_nonneg (h.nn a) hb.ok.lo) hd).1
    rw [map_smul, bill_lot, smul_eq_mul,
      show f a + m + p.δ • lot i = f a + z by simp [z,hi',add_assoc]] at h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q4 := Cash.Proof.pre p.δ 1 Cash.Proof.eps
     let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
     have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.δ) q3 (@Cash.Proof.azr ℝ q2 q5)
     have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 hp
     let q8 := Cash.Proof.pre (size i) 1 Cash.Proof.eps
     have q9 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q8)
     have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (size i)) q3 q9
     have q11 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 hsz
     have q12 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q3 (@Cash.Proof.azr ℝ _ _)) hsp
     have q13 := Cash.Proof.preL (Market.spread P) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q8)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Market.spread P) 1 q8)
     have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.δ _ _ _ 1 q15) (@Eq.refl Bool true)
     have q17 := Cash.Proof.hmul _ Cash.Proof.Kind.ge _ _ _ q7 (Cash.Proof.hmul _ _ _ _ _ q12 q11 q14) q16
     have q19 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p.δ) q19
     let q21 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
     have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 (@Cash.Proof.azl ℝ q2 q21)
     have q24 := fun (q18 : p.δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q22 q18
     let q26 := Cash.Proof.pre p.δ⁻¹ 1 Cash.Proof.eps
     have q27 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q26)
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 rfl
     have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.δ) (@Cash.Proof.normAtom ℝ q2 (p.δ⁻¹)) q28
     have q30 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.δ 1 q26) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (Cash.Proof.normNeg _ _ _ q29 q30) (@Cash.Proof.aj ℝ _ _ _)
     have q33 := fun (q25 : p.δ * p.δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q31 q25
     have q34 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 p.δ))
     have q36 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q38 := fun (q35 : Cash.Proof.Holds Cash.Proof.Kind.eq q21) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q35 q7 q36)
     have q39 := Or.resolve_left (Or.imp q24 q33 (And.right (And.right q34))) q38
     have q40 := Cash.Proof.preR (size i) _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q26)
     have q41 := Cash.Proof.preB p.δ _ _ _ 1 1 (Cash.Proof.preR (Market.spread P) _ _ _ 1 q40)
     have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q41 rfl
     have q43 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsR ℝ q2 q26)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q43 rfl
     let q45 := Cash.Proof.pre p.δ 2 q26
     let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     let q47 := Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (size i) 1 q26)
     let q48 := Cash.Proof.pre p.δ 2 q47
     let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q48
     have q50 := Cash.Proof.mulR _ _ _ _ _ _ q44 q42 (@Cash.Proof.ajs ℝ q2 q46 q49)
     have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q4) rfl
     let q52 := Cash.Proof.pre p.δ 1 (Cash.Proof.pre (Market.spread P) 1 q8)
     have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q52) (@Eq.refl Bool true)
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     have q55 := Cash.Proof.mulR _ _ _ _ _ _ q51 q53 (@Cash.Proof.aj ℝ q2 q5 q54)
     have q56 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q5 q49) (Cash.Proof.node q46 q54)
     have q57 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q5 q49) (@Cash.Proof.ajs ℝ q2 q54 q46) q56
     let q58 := |s.k * high s i|
     let q59 := Cash.Proof.pre q58 1 Cash.Proof.eps
     let q60 := Cash.Proof.pre p.δ 1 q59
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q60) (@Eq.refl Bool true)
     have q62 := Cash.Proof.preR q58 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q26)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB p.δ _ _ _ 1 1 q62) (@Eq.refl Bool true)
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
     let q65 := Cash.Proof.pre q58 1 q26
     let q66 := Cash.Proof.pre p.δ 2 q65
     let q67 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
     have q68 := Cash.Proof.mulL _ _ _ _ _ _ q61 q63 (@Cash.Proof.aj ℝ q2 q64 q67)
     have q69 := Cash.Proof.mulR _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q55 q50 q57) q68 (@Cash.Proof.aj ℝ _ _ _)
     have q70 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q4) rfl
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q48) (@Eq.refl Bool true)
     let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
     have q73 := Cash.Proof.mulL _ _ _ _ _ _ q70 q71 (@Cash.Proof.aj ℝ q2 q21 q72)
     have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q45) (@Eq.refl Bool true)
     have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q52) (@Eq.refl Bool true)
     let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q45
     let q77 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q78 := Cash.Proof.mulL _ _ _ _ _ _ q74 q75 (@Cash.Proof.aj ℝ q2 q76 q77)
     let q79 := Cash.Proof.node q21 q72
     let q80 := Cash.Proof.node q76 q77
     have q81 := Cash.Proof.mulL _ _ _ _ _ _ q73 q78 (@Cash.Proof.aj ℝ q2 q79 q80)
     have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q60) (@Eq.refl Bool true)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q66) (@Eq.refl Bool true)
     let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
     let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q66
     have q86 := Cash.Proof.mulL _ _ _ _ _ _ q82 q83 (@Cash.Proof.aj ℝ q2 q84 q85)
     let q87 := Cash.Proof.node q84 q85
     have q88 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q79 q80) q87
     have q89 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q39 q69) (Cash.Proof.mulL _ _ _ _ _ _ q81 q86 q88)
     have q90 := @Cash.Proof.right0 ℝ _ q21 q72 q5 Cash.Proof.z q72 q19 (@Cash.Proof.azl ℝ q2 q72)
     have q91 := @Cash.Proof.right0 ℝ _ q79 q80 q5 q72 (Cash.Proof.node q72 q80) q90 (@Cash.Proof.aj ℝ q2 q72 q80)
     have q92 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q72 q80) q87
     have q93 := Cash.Proof.hadd _ _ _ _ _ q7 q89 (Cash.Proof.right0 _ _ _ _ _ q91 q92)
     let q94 := Cash.Proof.pre (high s i) 1 Cash.Proof.eps
     have q95 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q94)
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q95 rfl
     have q97 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.δ) (@Cash.Proof.normAtom ℝ q2 (high s i)) q96
     let q98 := Cash.Proof.pre p.δ 1 q94
     have q99 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q98)
     have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q99 (@Eq.refl Bool true)
     have q101 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.k) q97 q100
     let q102 := Cash.Proof.pre s.k 1 q98
     have q103 := @Cash.Proof.cLeaf ℝ q2 q102 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q104 := Cash.Proof.pre (Q s (f a + m)) 1 Cash.Proof.eps
     have q105 := @Cash.Proof.cLeaf ℝ q2 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q106 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s (f a + m))) q105
     let q107 := Cash.Proof.pre (Q s (f a + z)) 1 Cash.Proof.eps
     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
     let q109 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
     have q110 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s (f a + z))) q106 (@Cash.Proof.aj ℝ q2 q108 q109)
     have q111 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q108 q109) (Cash.Proof.leaf ⟨0, 1, 0⟩ q102)
     have q112 := Cash.Proof.normSub _ _ _ _ _ q110 (Cash.Proof.normNeg _ _ _ q101 q103) q111
     have q113 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q112 h1
     have q114 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q94)
     have q115 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q114 rfl
     have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 s.k) (@Cash.Proof.normAtom ℝ q2 (high s i)) q115
     let q117 := Cash.Proof.pre s.k 1 q94
     have q118 := @Cash.Proof.cLeaf ℝ q2 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q119 := @Cash.Proof.cLeaf ℝ q2 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q120 := @Cash.Proof.normNeg ℝ _ (-(s.k * high s i)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q117) (Cash.Proof.leaf ⟨1, 0, 0⟩ q117) (Cash.Proof.normNeg _ _ _ q116 q118) q119
     have q121 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q58) q120 (@Cash.Proof.aj ℝ _ _ _)
     have q122 := And.right (@Cash.Rules.abs_rule ℝ q2 (s.k * high s i))
     have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q121 (And.left (And.right q122))
     have q124 := @Cash.Proof.preL ℝ _ p.δ Cash.Proof.eps q59 q59 1 (@Cash.Proof.epsL ℝ q2 q59)
     have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 (@Eq.refl Bool true)
     have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR s.k _ _ _ 1 q95) (@Eq.refl Bool true)
     let q127 := Cash.Proof.leaf ⟨1, 0, 0⟩ q102
     have q128 := Cash.Proof.mulR _ _ _ _ _ _ q125 q126 (@Cash.Proof.ajs ℝ q2 q64 q127)
     have q129 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ q58 _ _ _ _ (@Cash.Proof.normAtom ℝ q2 q58) (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q2 (size i)) q14)
       (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q26) rfl
     have q131 := Cash.Proof.preL (size i) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q26)
     have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q131) (@Eq.refl Bool true)
     let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
     have q134 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q133
     have q135 := Cash.Proof.preL q58 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q26)
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
     have q137 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q133) (Cash.Proof.leaf ⟨1, 0, 0⟩ q65)
     have q138 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q130 q132 q134) q136 q137
     have q139 := Cash.Proof.normMul _ _ _ _ _ q129 (@Cash.Proof.normAtom ℝ q2 (p.δ⁻¹)) q138
     have q140 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q20 (@Cash.Proof.azl ℝ q2 q21)
     have q141 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
     have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q141 rfl
     have q143 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.normPowOne _ _ q140) q142
     have q144 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q2 q26)
     have q145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 rfl
     have q146 := @Cash.Proof.preR ℝ _ p.δ q47 Cash.Proof.eps q47 2 (@Cash.Proof.epsR ℝ q2 q47)
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 (@Eq.refl Bool true)
     have q148 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) q133 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)) q76 q72 (Cash.Proof.node q72 q76) q145 q147 (@Cash.Proof.ajs ℝ q2 q76 q72)
     have q149 := @Cash.Proof.preR ℝ _ p.δ q65 Cash.Proof.eps q65 2 (@Cash.Proof.epsR ℝ q2 q65)
     have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q149 (@Eq.refl Bool true)
     have q151 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q72 q76) q85
     have q152 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q139) q143 (Cash.Proof.mulL _ _ _ _ _ _ q148 q150 q151)
     have q153 := @Cash.Proof.cLeaf ℝ q2 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q154 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q155 := @Cash.Proof.both ℝ _ q72 q76 q49 q46 Cash.Proof.z Cash.Proof.z Cash.Proof.z q153 q154 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q156 := @Cash.Proof.cLeaf ℝ q2 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q157 := Cash.Proof.node q49 q46
     have q158 := @Cash.Proof.both ℝ _ (Cash.Proof.node q72 q76) q85 q157 q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q155 q156 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q159 := @Cash.Proof.cLeaf ℝ q2 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q160 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s (f a + z))) q159
     let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
     let q162 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
     have q163 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Q s (f a + m))) q160 (@Cash.Proof.ajs ℝ q2 q161 q162)
     let q164 := Cash.Proof.node q162 q161
     have q165 := @Cash.Proof.aj ℝ q2 q157 (Cash.Proof.node q67 q164)
     have q166 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q164 q67) q165
     have q167 := Cash.Proof.normSub _ _ _ _ _ q163 (Cash.Proof.normNeg _ _ _ q152 q158) q166
     have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 ht
     let q169 := Cash.Proof.node q64 q67
     have q170 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q64 q67) (@Cash.Proof.aj ℝ q2 q169 q164)
     let q171 := Cash.Proof.node q169 q164
     have q172 := Cash.Proof.left1 _ _ _ _ _ q170 (@Cash.Proof.aj ℝ q2 q127 q171)
     have q173 := @Cash.Proof.aj ℝ q2 q157 (Cash.Proof.node q127 q171)
     have q174 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q7 q123 q128) q168 (Cash.Proof.right1 _ _ _ _ _ q172 q173)
     have q175 := @Cash.Proof.cLeaf ℝ q2 q102 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q176 := @Cash.Proof.cLeaf ℝ q2 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q177 := Cash.Proof.both _ _ _ _ _ _ _ q159 q176 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q178 := @Cash.Proof.right1 ℝ _ q169 q164 (Cash.Proof.node q108 q109) Cash.Proof.z q169 q177 (@Cash.Proof.azr ℝ q2 q169)
     have q179 := Cash.Proof.both _ _ _ _ _ _ _ q175 q178 (@Cash.Proof.azl ℝ q2 q169)
     have q180 := @Cash.Proof.right1 ℝ _ q157 (Cash.Proof.node q127 q171) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q102) (Cash.Proof.node q108 q109)) q169 (Cash.Proof.node q157 q169) q179 (@Cash.Proof.aj ℝ q2 q157 q169)
     have q181 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q113 q174 q180
     have q182 := @Cash.Proof.left0 ℝ _ q76 q77 q46 Cash.Proof.z q77 q154 (@Cash.Proof.azl ℝ q2 q77)
     have q183 := @Cash.Proof.both ℝ _ q72 q80 q49 q46 Cash.Proof.z q77 q77 q153 q182 (@Cash.Proof.azl ℝ q2 q77)
     have q184 := @Cash.Proof.cLeaf ℝ q2 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q185 := @Cash.Proof.both ℝ _ q84 q85 q64 q67 Cash.Proof.z Cash.Proof.z Cash.Proof.z q184 q156 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q186 := @Cash.Proof.both ℝ _ (Cash.Proof.node q72 q80) q87 q157 q169 q77 Cash.Proof.z q77 q183 q185 (@Cash.Proof.azr ℝ q2 q77)
     have q187 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q93 q181 q186
     have q188 := @Cash.Proof.cLeaf ℝ q2 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q189 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q17 q187 q188
     exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q189))
  · refine lt_of_le_of_ne (hb.ok.hi i) (fun hi' => ?_)
    rw [hi'] at ht
    have h0 : 0 ≤ f a + z := add_nonneg (h.nn a) hz.lo
    have h1 := (s.Q_inc h0 hd).2
    rw [show f a + z + p.δ • lot i = f a + m by unfold z; rw [hi']; module] at h1
    simp only [map_smul, bill_lot, smul_eq_mul] at h1
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     let q3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q4 := Cash.Proof.pre p.δ 1 Cash.Proof.eps
     have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 p.δ) q5
     let q7 := Cash.Proof.leaf ⟨0, 1, 0⟩ q4
     have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q6 (@Cash.Proof.azl ℝ q3 q7)
     have q10 := fun (q2 : p.δ = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q8 q2
     let q12 := Cash.Proof.pre p.δ⁻¹ 1 Cash.Proof.eps
     have q13 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
     have q15 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.δ) (@Cash.Proof.normAtom ℝ q3 (p.δ⁻¹)) q14
     have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre p.δ 1 q12) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) (Cash.Proof.normNeg _ _ _ q15 q16) (@Cash.Proof.aj ℝ _ _ _)
     have q19 := fun (q11 : p.δ * p.δ⁻¹ = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q11
     have q20 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 p.δ))
     have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
     have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.δ) q22 (@Cash.Proof.azr ℝ q3 q23)
     have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 hp
     have q26 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q28 := fun (q21 : Cash.Proof.Holds Cash.Proof.Kind.eq q7) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q21 q25 q26)
     have q29 := Or.resolve_left (Or.imp q10 q19 (And.right (And.right q20))) q28
     have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
     let q31 := |s.k * high s i|
     let q32 := Cash.Proof.pre q31 1 Cash.Proof.eps
     let q33 := Cash.Proof.pre p.δ 1 q32
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q33) (@Eq.refl Bool true)
     let q35 := Market.spread P
     let q36 := Cash.Proof.pre p.δ 1 (Cash.Proof.pre q35 1 (Cash.Proof.pre (size i) 1 Cash.Proof.eps))
     have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q36) (@Eq.refl Bool true)
     let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
     let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     have q40 := Cash.Proof.mulR _ _ _ _ _ _ q34 q37 (@Cash.Proof.aj ℝ q3 q38 q39)
     let q41 := Cash.Proof.node q38 q39
     have q42 := Cash.Proof.mulR _ _ _ _ _ _ q40 q30 (@Cash.Proof.aj ℝ q3 q41 q23)
     have q43 := Cash.Proof.preR q31 _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preB p.δ _ _ _ 1 1 q43) (@Eq.refl Bool true)
     have q45 := Cash.Proof.preR (size i) _ _ _ 1 (@Cash.Proof.epsR ℝ q3 q12)
     have q46 := Cash.Proof.preB p.δ _ _ _ 1 1 (Cash.Proof.preR q35 _ _ _ 1 q45)
     have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q46 (@Eq.refl Bool true)
     have q48 := Cash.Proof.mulR _ _ _ _ _ _ q44 q47 (@Cash.Proof.ajs ℝ _ _ _)
     have q49 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsR ℝ q3 q12)
     have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q49 rfl
     let q51 := Cash.Proof.pre q35 1 (Cash.Proof.pre (size i) 1 q12)
     let q52 := Cash.Proof.pre p.δ 2 q51
     let q53 := Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     let q54 := Cash.Proof.pre q31 1 q12
     let q55 := Cash.Proof.pre p.δ 2 q54
     let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
     let q57 := Cash.Proof.node q53 q56
     let q58 := Cash.Proof.pre p.δ 2 q12
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q58
     have q60 := Cash.Proof.mulR _ _ _ _ _ _ q48 q50 (@Cash.Proof.ajs ℝ q3 q57 q59)
     have q61 := Cash.Proof.mulL _ _ _ _ _ _ q42 q60 (@Cash.Proof.both ℝ _ q41 q23 q59 q57 _ _ _ (@Cash.Proof.ajs ℝ _ q41 q59) (@Cash.Proof.ajs ℝ _ q23 q57) (@Cash.Proof.aj ℝ _ _ _))
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q58) (@Eq.refl Bool true)
     have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q33) (@Eq.refl Bool true)
     have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q36) (@Eq.refl Bool true)
     let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
     let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
     have q67 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ q3 q65 q66)
     let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q58
     let q69 := Cash.Proof.node q65 q66
     have q70 := Cash.Proof.mulL _ _ _ _ _ _ q62 q67 (@Cash.Proof.aj ℝ q3 q68 q69)
     have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q4) rfl
     have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q52) (@Eq.refl Bool true)
     have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q55) (@Eq.refl Bool true)
     let q74 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
     have q76 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ q3 q74 q75)
     let q77 := Cash.Proof.node q74 q75
     have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q71 (@Cash.Proof.aj ℝ q3 q77 q7)
     have q79 := Cash.Proof.mulL _ _ _ _ _ _ q70 q78 (@Cash.Proof.aj ℝ _ _ _)
     have q80 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q29 q61) q79
     let q81 := Cash.Proof.pre (high s i) 1 Cash.Proof.eps
     have q82 := Cash.Proof.preL s.k _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q81)
     have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
     have q84 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) (@Cash.Proof.normAtom ℝ q3 (high s i)) q83
     have q85 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre s.k 1 q81) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q31) (Cash.Proof.normNeg _ _ _ q84 q85) (@Cash.Proof.aj ℝ _ _ _)
     have q87 := And.right (@Cash.Rules.abs_rule ℝ q3 (s.k * high s i))
     have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q86 (And.left q87)
     have q89 := @Cash.Proof.preL ℝ _ p.δ Cash.Proof.eps q32 q32 1 (@Cash.Proof.epsL ℝ q3 q32)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 (@Eq.refl Bool true)
     have q91 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q81)
     have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preR s.k _ _ _ 1 q91) (@Eq.refl Bool true)
     let q93 := Cash.Proof.pre p.δ 1 q81
     let q94 := Cash.Proof.pre s.k 1 q93
     let q95 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
     have q96 := Cash.Proof.mulR _ _ _ _ _ _ q90 q92 (@Cash.Proof.aj ℝ q3 q38 q95)
     have q97 := @Cash.Proof.epsL ℝ q3 (Cash.Proof.pre (size i) 1 Cash.Proof.eps)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q35 _ _ _ 1 q97) rfl
     have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q35) (@Cash.Proof.normAtom ℝ q3 (size i)) q98
     have q100 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q31) q99 (@Cash.Proof.ajs ℝ _ _ _)
     have q101 := Cash.Proof.normAdd _ _ _ _ _ q100 (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q12) rfl
     have q103 := Cash.Proof.preL q31 _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
     have q105 := Cash.Proof.preL (size i) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q12)
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q35 _ _ _ 1 q105) (@Eq.refl Bool true)
     let q107 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
     let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q54
     have q109 := Cash.Proof.mulL _ _ _ _ _ _ q106 q104 (@Cash.Proof.aj ℝ q3 q107 q108)
     have q110 := Cash.Proof.mulL _ _ _ _ _ _ q102 q109 (@Cash.Proof.aj ℝ _ _ _)
     have q111 := Cash.Proof.normMul _ _ _ _ _ q101 (@Cash.Proof.normAtom ℝ q3 (p.δ⁻¹)) q110
     have q112 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q4) rfl
     have q113 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 2) (@Cash.Proof.normAtom ℝ q3 p.δ) q112
     have q114 := @Cash.Proof.aLeaf ℝ q3 q4 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q115 := Cash.Proof.normPowOne _ _ (Cash.Proof.normSub _ _ _ _ _ q113 q6 q114)
     have q116 := Cash.Proof.preB p.δ _ _ _ 1 1 (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps)
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q116 rfl
     have q118 := Cash.Proof.preR p.δ _ _ _ 2 (@Cash.Proof.epsR ℝ q3 q12)
     have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q118 rfl
     have q120 := @Cash.Proof.preR ℝ _ p.δ q51 Cash.Proof.eps q51 2 (@Cash.Proof.epsR ℝ q3 q51)
     have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q120 (@Eq.refl Bool true)
     have q122 := @Cash.Proof.preR ℝ _ p.δ q54 Cash.Proof.eps q54 2 (@Cash.Proof.epsR ℝ q3 q54)
     have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q122 (@Eq.refl Bool true)
     have q124 := @Cash.Proof.mulL ℝ _ q107 q108 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)) q74 q75 q77 q121 q123 (@Cash.Proof.aj ℝ q3 q74 q75)
     let q125 := Cash.Proof.node q68 q77
     have q126 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) (Cash.Proof.node q107 q108) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.δ 2 Cash.Proof.eps)) q68 q77 q125 q119 q124 (@Cash.Proof.aj ℝ q3 q68 q77)
     have q127 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q111) (Cash.Proof.powDouble _ _ _ _ q115 q117) q126
     have q128 := @Cash.Proof.cLeaf ℝ q3 q58 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q129 := @Cash.Proof.cLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q130 := @Cash.Proof.cLeaf ℝ q3 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q131 := @Cash.Proof.both ℝ _ q74 q75 q53 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q129 q130 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q132 := @Cash.Proof.both ℝ _ q68 q77 q59 q57 Cash.Proof.z Cash.Proof.z Cash.Proof.z q128 q131 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q133 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q134 := @Cash.Proof.normNeg ℝ _ ((q31 + q35 * size i + 1) / p.δ * (2 * p.δ - p.δ) ^ 2) q125 (Cash.Proof.node q59 q57) q127 q132
     let q135 := Cash.Proof.pre (Q s (f a + z)) 1 Cash.Proof.eps
     have q136 := @Cash.Proof.cLeaf ℝ q3 q135 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q137 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Q s (f a + z))) q136
     let q138 := Cash.Proof.pre (Q s (f a + m)) 1 Cash.Proof.eps
     let q139 := Cash.Proof.leaf ⟨1, 0, 0⟩ q138
     let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q135
     have q141 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Q s (f a + m))) q137 (@Cash.Proof.ajs ℝ q3 q139 q140)
     have q142 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q59 q140) (Cash.Proof.node q57 q139)
     have q143 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q3 q140 q59) (@Cash.Proof.ajs ℝ q3 q139 q57) q142
     have q144 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q141 q134 q143) ht
     have q145 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q25 q88 q96) q144 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q38 q95 q59 q140 _ _ _ (@Cash.Proof.ajs ℝ _ q38 q59)
       (@Cash.Proof.aj ℝ _ q95 q140) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q146 := @Cash.Proof.preL ℝ _ s.k Cash.Proof.eps q93 q93 1 (@Cash.Proof.epsL ℝ q3 q93)
     have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q146 (@Eq.refl Bool true)
     have q148 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
     have q149 := @Cash.Proof.normMul ℝ _ p.δ (high s i) q23 (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (Cash.Proof.leaf ⟨1, 0, 0⟩ q93) (@Cash.Proof.normAtom ℝ q3 p.δ) (@Cash.Proof.normAtom ℝ q3 (high s i)) q148
     have q150 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 s.k) q149 q147
     have q151 := Cash.Proof.preR p.δ _ _ _ 1 (Cash.Proof.preL q35 _ _ _ 1 q97)
     have q152 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q151 (@Eq.refl Bool true)
     have q153 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.δ _ _ _ 1 q97) rfl
     have q154 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 p.δ) (@Cash.Proof.normAtom ℝ q3 (size i)) q153
     have q155 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 q35) q154 q152
     have q156 := Cash.Proof.normAdd _ _ _ _ _ q150 q155 (@Cash.Proof.ajs ℝ _ _ q39)
     have q157 := @Cash.Proof.cLeaf ℝ q3 q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q158 := @Cash.Proof.cLeaf ℝ q3 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q159 := Cash.Proof.both _ _ _ _ _ _ _ q157 q158 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q160 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
     let q161 := Cash.Proof.leaf ⟨1, 0, 0⟩ q135
     let q162 := Cash.Proof.node q160 q161
     have q163 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q3 q160 q161) (@Cash.Proof.aj ℝ q3 q39 q162)
     have q164 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node q39 q162) (Cash.Proof.leaf ⟨0, 1, 0⟩ q138)
     have q165 := Cash.Proof.normSub _ _ _ _ _ q156 (Cash.Proof.normNeg _ _ _ q141 q159) (Cash.Proof.right0 _ _ _ _ _ q163 q164)
     have q166 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q165 h1
     have q167 := Cash.Proof.hadd _ _ _ _ _ q166 q25 (@Cash.Proof.left1 ℝ _ _ _ q23 _ _ (@Cash.Proof.aj ℝ _ _ q23) (@Cash.Proof.aj ℝ _ _ _))
     have q168 := @Cash.Proof.cLeaf ℝ q3 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q169 := @Cash.Proof.both ℝ _ q95 q140 q160 q161 Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q157 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     let q170 := Cash.Proof.node q59 q41
     have q171 := @Cash.Proof.left1 ℝ _ q59 q38 q39 q41 q170 (@Cash.Proof.aj ℝ q3 q38 q39) (@Cash.Proof.aj ℝ q3 q59 q41)
     have q172 := Cash.Proof.both _ _ _ _ _ _ _ q171 q169 (@Cash.Proof.azr ℝ q3 q170)
     have q173 := Cash.Proof.right0 _ _ _ _ _ q158 (@Cash.Proof.azl ℝ q3 q23)
     have q174 := Cash.Proof.left1 _ _ _ _ _ q173 (@Cash.Proof.aj ℝ q3 q57 q23)
     have q175 := @Cash.Proof.aj ℝ q3 q170 (Cash.Proof.node q57 q23)
     have q176 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q145 q167 (Cash.Proof.both _ _ _ _ _ _ _ q172 q174 q175)
     have q177 := @Cash.Proof.cLeaf ℝ q3 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q178 := @Cash.Proof.cLeaf ℝ q3 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q179 := @Cash.Proof.both ℝ _ q65 q66 q38 q39 Cash.Proof.z Cash.Proof.z Cash.Proof.z q177 q178 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q180 := @Cash.Proof.both ℝ _ q68 q69 q59 q41 Cash.Proof.z Cash.Proof.z Cash.Proof.z q128 q179 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q181 := Cash.Proof.both _ _ _ _ _ _ _ q131 q26 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q182 := @Cash.Proof.both ℝ _ (Cash.Proof.node q68 q69) (Cash.Proof.node q77 q7) q170 (Cash.Proof.node q57 q23) Cash.Proof.z Cash.Proof.z Cash.Proof.z q180 q181 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
     have q183 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q176 q182
     exact Classical.byContradiction (fun (q1 : ¬False) => Cash.Proof.hfalse q183))

private lemma near (hb : s.Best f score p a m) (b : A) :
    s.Q (f b) + score b ≤ s.Q (f a) + score a + 2 * p.δ * (P.spread * ∑ i ∈ p.s, size i) := by
  have hsz : bill size m ≤ 2 * p.δ * ∑ i ∈ p.s, size i := by
    rw [hb.ok.on.cost, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hb.ok.hi i) (size_nonneg _))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Market.spread P
   let q4 := ∑ i ∈ p.s, size i
   let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q6 := @Cash.Proof.certify _ q5 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Market.spread_pos V S P)
   have q7 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre p.δ 1 Cash.Proof.eps)
   have q8 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q7 rfl
   have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) (@Cash.Proof.normAtom ℝ q5 p.δ) q8
   let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q11 := Cash.Proof.preL p.δ _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   have q12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q11 (@Eq.refl Bool true)
   have q13 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q5 q4) q12
   have q14 := @Cash.Proof.normAtom ℝ q5 (DFunLike.coe (bill size) m)
   let q15 := Cash.Proof.pre (DFunLike.coe (bill size) m) 1 Cash.Proof.eps
   have q16 := @Cash.Proof.cLeaf ℝ q5 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q17 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre p.δ 1 q10)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
   have q18 := Cash.Proof.normSub _ _ _ _ _ q13 (Cash.Proof.normNeg _ _ _ q14 q16) q17
   have q19 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 hsz
   have q20 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q15)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
   have q22 := Cash.Proof.preL q3 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q10)
   let q23 := Cash.Proof.pre q3 1 Cash.Proof.eps
   let q24 := Cash.Proof.pre q3 1 q10
   have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preR ℝ _ p.δ q23 q10 q24 1 q22) (@Eq.refl Bool true)
   let q26 := Cash.Proof.pre q3 1 q15
   let q27 := Cash.Proof.pre p.δ 1 q24
   let q28 := Cash.Proof.leaf ⟨2, 0, 0⟩ q27
   have q29 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q26) q28
   have q30 := Cash.Proof.hmul _ _ _ _ _ q6 q19 (Cash.Proof.mulR _ _ _ _ _ _ q21 q25 q29)
   let q31 := DFunLike.coe (bill (high s)) m
   have q32 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q31 1 Cash.Proof.eps)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL s.k _ _ _ 1 q32) (@Eq.refl Bool true)
   have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 s.k) (@Cash.Proof.normAtom ℝ q5 q31) q33
   let q35 := Cash.Proof.pre s.k 1 (Cash.Proof.pre q31 1 Cash.Proof.eps)
   have q36 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q37 := Cash.Proof.pre (Q s (f b)) 1 Cash.Proof.eps
   have q38 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f b))) q38
   let q40 := Cash.Proof.pre (Q s (f b + m)) 1 Cash.Proof.eps
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
   let q42 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
   have q43 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f b + m))) q39 (@Cash.Proof.aj ℝ q5 q41 q42)
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q45 := @Cash.Proof.aj ℝ q5 q41 (Cash.Proof.node q42 q44)
   have q46 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q42 q44) q45
   have q47 := Cash.Proof.normSub _ _ _ _ _ q43 (Cash.Proof.normNeg _ _ _ q34 q36) q46
   have q48 := @Q_inc _ _ _ _ P s _ _ _ qi4 (Auction.nn h b) (Penalty.Ok.lo (Best.ok hb))
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (And.left q48)
   have q50 := @Cash.Proof.preL ℝ _ p.δ Cash.Proof.eps q24 q24 1 (@Cash.Proof.epsL ℝ q5 q24)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q50 (@Eq.refl Bool true)
   have q52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
   have q53 := @Cash.Proof.normMul ℝ _ q3 q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q4) q52
   have q54 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f a))) (@Cash.Proof.normAtom ℝ q5 (score a)) (@Cash.Proof.ajs ℝ _ _ _)
   let q55 := Cash.Proof.pre (score a) 1 Cash.Proof.eps
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   let q57 := Cash.Proof.pre (Q s (f a)) 1 Cash.Proof.eps
   let q58 := Cash.Proof.leaf ⟨1, 0, 0⟩ q57
   have q59 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q28 q56) q58
   have q60 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q56 q28) q59
   have q61 := Cash.Proof.normAdd _ _ _ _ _ q54 (Cash.Proof.normMul _ _ _ _ _ q9 q53 q51) q60
   have q62 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf ℝ q5 q27 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q64 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q65 := Cash.Proof.leaf ⟨0, 2, 0⟩ q27
   let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
   have q67 := @Cash.Proof.both ℝ _ q28 q56 q65 q66 Cash.Proof.z Cash.Proof.z Cash.Proof.z q63 q64 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q68 := Cash.Proof.both _ _ _ _ _ _ _ q67 q62 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q69 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f b))) (@Cash.Proof.normAtom ℝ q5 (score b)) (@Cash.Proof.aj ℝ _ _ _)
   let q70 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q71 := Cash.Proof.node q70 q65
   have q72 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q5 q70 q65) (@Cash.Proof.aj ℝ q5 q71 q66)
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (score b) 1 Cash.Proof.eps)
   have q74 := @Cash.Proof.aj ℝ q5 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
   let q75 := Cash.Proof.node q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
   have q76 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q71 q66) q75
   have q77 := Cash.Proof.normSub _ _ _ _ _ q69 (Cash.Proof.normNeg _ _ _ q61 q68) (Cash.Proof.both _ _ _ _ _ _ _ q72 q74 q76)
   have q79 := @Cash.Proof.cLeaf ℝ q5 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.left0 ℝ _ q42 q44 q70 Cash.Proof.z q44 q79 (@Cash.Proof.azl ℝ q5 q44)
   let q81 := Cash.Proof.node q41 q44
   have q82 := @Cash.Proof.left1 ℝ _ q41 (Cash.Proof.node q42 q44) q70 q44 q81 q80 (@Cash.Proof.aj ℝ q5 q41 q44)
   have q83 := Cash.Proof.right0 _ _ _ _ _ q82 (@Cash.Proof.aj ℝ q5 q81 q65)
   let q84 := Cash.Proof.node q81 q65
   have q85 := Cash.Proof.right0 _ _ _ _ _ q83 (@Cash.Proof.aj ℝ q5 q84 q66)
   let q86 := Cash.Proof.node q84 q66
   have q87 := Cash.Proof.right0 _ _ _ _ _ q85 (@Cash.Proof.aj ℝ q5 q86 q75)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   let q89 := Cash.Proof.leaf ⟨1, 0, 0⟩ q26
   have q90 := @Cash.Proof.normMul ℝ _ q3 (DFunLike.coe (bill size) m) (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) (Cash.Proof.leaf ⟨1, 0, 0⟩ q15) q89 (@Cash.Proof.normAtom ℝ q5 q3) q14 q88
   let q91 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   have q92 := Cash.Proof.normAdd _ _ _ _ _ q34 q90 (@Cash.Proof.aj ℝ q5 q91 q89)
   have q93 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f a + m))) (@Cash.Proof.normNeg ℝ _ _ q58 _ (@Cash.Proof.normAtom ℝ q5 (Q s (f a))) q62) (@Cash.Proof.aj ℝ _ _ _)
   let q94 := Cash.Proof.pre (Q s (f a + m)) 1 Cash.Proof.eps
   have q95 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.cLeaf ℝ q5 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := Cash.Proof.both _ _ _ _ _ _ _ q95 q96 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q98 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
   let q99 := Cash.Proof.node q98 q89
   have q100 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q89 q98) (@Cash.Proof.aj ℝ q5 q99 q58)
   have q101 := @Cash.Proof.aj ℝ q5 q91 (Cash.Proof.node q99 q58)
   have q102 := Cash.Proof.normSub _ _ _ _ _ q92 (Cash.Proof.normNeg _ _ _ q93 q97) (Cash.Proof.left1 _ _ _ _ _ q100 q101)
   have q103 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q102 (@And.right _ _ (@Q_inc V S K _ P s _ m _ qi4 (@Auction.nn A _ _ f score h a) (Penalty.Ok.lo (Best.ok hb))))
   have q104 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Q s (f b + m))) (@Cash.Proof.normAtom ℝ q5 (score b)) (@Cash.Proof.aj ℝ q5 q41 q73)
   let q105 := Cash.Proof.pre (Penalty.cost p m) 1 Cash.Proof.eps
   have q106 := @Cash.Proof.cLeaf ℝ q5 q105 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (Penalty.cost p m)) q106
   have q108 := @Cash.Proof.aj ℝ q5 q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105)
   have q109 := @Cash.Proof.aj ℝ q5 q41 (Cash.Proof.node q73 (Cash.Proof.leaf ⟨0, 1, 0⟩ q105))
   have q110 := Cash.Proof.normSub _ _ _ _ _ q104 q107 (Cash.Proof.left1 _ _ _ _ _ q108 q109)
   have q111 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q112 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (score b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q113 := @Cash.Proof.cLeaf ℝ q5 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q114 := Cash.Proof.both _ _ _ _ _ _ _ q112 q113 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
   let q117 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (score b) 1 Cash.Proof.eps)
   have q118 := Cash.Proof.right1 _ _ _ _ _ q113 (@Cash.Proof.azr ℝ q5 q117)
   let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q120 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q5 q119 q117)
   have q121 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node q116 q56) (Cash.Proof.node q119 q117)
   have q122 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q56 q116) q120 q121
   have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ q119 q56 _ (@Cash.Proof.normAtom ℝ q5 (Q s (f a + m))) (@Cash.Proof.normAtom ℝ q5 (score a)) (@Cash.Proof.ajs ℝ _ q119 q56)) q107
     (@Cash.Proof.left1 ℝ _ q56 q119 _ _ _ (@Cash.Proof.aj ℝ _ q119 _) (@Cash.Proof.aj ℝ _ q56 _))
   have q124 := Cash.Proof.normSub _ _ _ _ _ q123 (Cash.Proof.normNeg _ _ _ q110 q115) q122
   have q125 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 (Best.top hb b _ (Best.ok hb))
   let q126 := Cash.Proof.node q116 q91
   have q127 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q5 q91 q116) (@Cash.Proof.aj ℝ q5 q126 q56)
   have q128 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q129 := @Cash.Proof.left0 ℝ _ q98 q89 q119 Cash.Proof.z q89 q128 (@Cash.Proof.azl ℝ q5 q89)
   let q130 := Cash.Proof.node q117 q58
   have q131 := Cash.Proof.both _ _ _ _ _ _ _ q129 (@Cash.Proof.ajs ℝ q5 q58 q117) (@Cash.Proof.aj ℝ q5 q89 q130)
   let q132 := Cash.Proof.node q126 q56
   let q133 := Cash.Proof.node q89 q130
   have q134 := Cash.Proof.both _ _ _ _ _ _ _ q127 q131 (@Cash.Proof.aj ℝ q5 q132 q133)
   have q135 := @Cash.Proof.cLeaf ℝ q5 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := @Cash.Proof.both ℝ _ q41 q44 q116 q91 Cash.Proof.z Cash.Proof.z Cash.Proof.z q111 q135 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q137 := @Cash.Proof.left0 ℝ _ q81 q65 q126 Cash.Proof.z q65 q136 (@Cash.Proof.azl ℝ q5 q65)
   have q138 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.both ℝ _ q84 q66 q126 q56 q65 Cash.Proof.z q65 q137 q138 (@Cash.Proof.azr ℝ q5 q65)
   have q140 := Cash.Proof.both _ _ _ _ _ _ _ q112 q96 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
   have q141 := Cash.Proof.right1 _ _ _ _ _ q140 (@Cash.Proof.azr ℝ q5 q89)
   have q142 := @Cash.Proof.both ℝ _ q86 q75 q132 q133 q65 q89 (Cash.Proof.node q65 q89) q139 q141 (@Cash.Proof.aj ℝ q5 q65 q89)
   have q145 := fun (q1 : ¬Q s (f b) + score b ≤ Q s (f a) + score a + 2 * p.δ * (q3 * q4)) => have q78 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q77 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
     have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hadd _ _ _ _ _ q49 q78 q87) (Cash.Proof.hadd _ _ _ _ _ q103 q125 q134) q142 :);
     have q144 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q30 q143 (@Cash.Proof.both ℝ _ q28 _ q65 q89 _ _ _ q63 (@Cash.Proof.cLeaf ℝ _ q26 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q144 :)
   exact Classical.byContradiction q145)


variable [CompactSpace A] [Nonempty A] (s)

private lemma exists_best (p : Penalty (Goods S K)) : ∃ a m, s.Best f score p a m := by
  have c : Continuous (fun w : A × p.Dom =>
      s.Q (f w.1 + p.stock w.2) + score w.1 - p.cost (p.stock w.2)) := by
    apply Continuous.sub _ (p.continuous.comp continuous_snd)
    apply Continuous.add _ (h.cont.comp continuous_fst)
    exact s.cont ((h.offers.comp continuous_fst).add (p.offers.comp continuous_snd))
      (fun w => add_nonneg (h.nn _) (p.stock_ok _).lo)
  obtain ⟨a,t,ht⟩ := max_two
    (fun a t => s.Q (f a + p.stock t) + score a - p.cost (p.stock t)) c
  refine ⟨a,p.stock t,p.stock_ok t, fun b n hn => ?_⟩
  obtain ⟨u,rfl⟩ := p.exists_stock hn
  exact ht b u

theorem tangent : ∃ (p : Goods S K → ℝ) (a : A), s.Stable p ∧
    (∀ b, s.Q (f b) + score b ≤ s.Q (f a) + score a) ∧
    (∀ b, bill p (f b) + score b ≤ bill p (f a) + score a) := by
  let I := Finset (Goods S K) × ℕ
  let d (i : I) := P.spread * ∑ j ∈ i.1, size j
  have hd i : 0 ≤ d i :=
    mul_nonneg P.spread_pos.le (Finset.sum_nonneg (fun _ _ => size_nonneg _))
  let ε (i : I) := 1 / ((i.2:ℝ)+1)
  have he i : 0 < ε i := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _ _ _ _ _
                             let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                             have q3 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q2 i.2)
                             let q5 : ℝ := Nat.cast i.2 + 1
                             have q7 := fun (q4 : 0 < q5⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q4
                             have q9 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast i.2)) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)
                             have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Nat.cast i.2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                             have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast i.2) 1 Cash.Proof.eps)))
                             have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q9 q12) q13
                             have q16 := fun (q8 : q5 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 q8
                             have q17 := And.right (And.right (@Cash.Rules.inv_rule ℝ q2 q5))
                             have q19 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps)
                             have q20 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 (@Eq.refl Bool true)
                             have q21 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.normAtom ℝ q2 (q5⁻¹)) q20
                             have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q23 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q2 1 q5) q21) q22
                             have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q23 (@Cash.Proof.azl ℝ _ _)
                             have q31 := fun (q1 : ¬0 < ε i) => have q25 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q24 (Cash.Proof.negLT _ _ _ q1) :); have q27 := (fun (q18 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf
                               ⟨1, 0, 0⟩ (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps))) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q18 q25 q22) :); have q28 := (Or.resolve_left (Or.imp q7 q16 (And.left q17)) q27 :);
                               have q29 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q28 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _)) :);
                               have q30 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q3 q29 q11 :); (Cash.Proof.hfalse q30 :)
                             exact Classical.byContradiction q31)

  let p (i : I) : Penalty (Goods S K) :=
    { s := i.1
      w := s.weight
      pos := fun e => by (set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 _ _ _ _ _
                          let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q3 := And.left (@Cash.Rules.abs_rule ℝ q2 (s.k * high s e))
                          have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) q3
                          have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (size e) 1 Cash.Proof.eps)
                          have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q5) rfl
                          have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Market.spread P)) (@Cash.Proof.normAtom ℝ q2 (size e)) q6
                          have q8 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (|s.k * high s e|)) q7 (@Cash.Proof.ajs ℝ _ _ _)
                          have q9 := Cash.Proof.normAdd _ _ _ _ _ q8 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                          have q10 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (size e) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |s.k * high s e| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q9 q14) (@Cash.Proof.azl ℝ _ _)
                          have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          have q19 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (size e) 1 Cash.Proof.eps))
                          have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (size e)) q18 q19
                          have q21 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q20 (@size_nonneg S K qi1 e)
                          have q22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Market.spread P)) q18 (@Cash.Proof.azr ℝ _ _)) (@Market.spread_pos V S P)
                          have q25 := fun (q1 : ¬0 < weight s e) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (Cash.Proof.negLT _ _ _ q1) :); have q17 := (Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2
                            (⟨1, 0, 0⟩) rfl) q16 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q10 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                            have q23 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q17 (Cash.Proof.hmul _ _ _ _ _ q22 q21 q6) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) :);
                            have q24 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q4 q23 q13 :); (Cash.Proof.hfalse q24 :)
                          exact Classical.byContradiction q25)
      δ := ε i / (2*(d i+1))
      small := by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 _ _ _ _ _
                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q3 := 2 * (d i + 1)
                   let q4 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                   have q5 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Nat.cast i.2 + 1)⁻¹ 1 Cash.Proof.eps)
                   have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 (@Eq.refl Bool true)
                   have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.normAtom ℝ q4 ((Nat.cast i.2 + 1)⁻¹)) q6
                   have q8 := Eq.trans (@Cash.Rules.div_rule ℝ q4 1 (Nat.cast i.2 + 1)) q7
                   have q9 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                   have q10 := Cash.Proof.preL ((Nat.cast i.2 + 1)⁻¹) _ _ _ 1 q9
                   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 (@Eq.refl Bool true)
                   have q12 := Cash.Proof.normMul _ _ _ _ _ q8 (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) q11
                   have q13 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (ε i) q3) q12
                   have q14 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast i.2 + 1)⁻¹ 1 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                   have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q13 q14) (@Cash.Proof.azl ℝ _ _)
                   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q8 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (he i)
                   have q20 := fun (q18 : 0 < q3⁻¹) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (q3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q18
                   have q22 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (∑ j ∈ i.1, size j) 1 Cash.Proof.eps)
                   have q23 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Market.spread P) _ _ _ 1 q22) (@Eq.refl Bool true)
                   have q24 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Market.spread P)) (@Cash.Proof.normAtom ℝ q4 (∑ j ∈ i.1, size j)) q23
                   have q25 := Cash.Proof.normAdd _ _ _ _ _ q24 (@Cash.Proof.normOne ℝ q4) (@Cash.Proof.ajs ℝ _ _ _)
                   have q26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                   have q27 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (∑ j ∈ i.1, size j) 1 Cash.Proof.eps))
                   have q28 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q27 (@Eq.refl Bool true)
                   have q29 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (∑ j ∈ i.1, size j) 1 Cash.Proof.eps)))
                   have q30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) q25 (Cash.Proof.mulR _ _ _ _ _ _ q26 q28 q29)
                   have q31 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (∑ j ∈ i.1, size j) 1 Cash.Proof.eps)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                   have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                   have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q30 q33) (@Cash.Proof.azl ℝ _ _)
                   have q36 := fun (q21 : q3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q34 q21
                   have q37 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q3))
                   have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q24 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _))
                     (hd i)
                   have q40 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl) q39 (@Cash.Proof.aj ℝ _ _ _)
                   have q41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                   have q42 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre (∑ j ∈ i.1, size j) 1 Cash.Proof.eps))
                   have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q42 (@Eq.refl Bool true)
                   have q44 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q40 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q29)
                   have q46 := fun (q38 : Cash.Proof.Holds Cash.Proof.Kind.ge (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Market.spread P) 1 (Cash.Proof.pre
                     (∑ j ∈ i.1, size j) 1 Cash.Proof.eps))))) => have q45 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q38 q44 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q45 :)
                   have q47 := Or.resolve_right (Or.imp q20 q36 (And.left q37)) q46
                   have q49 := fun (q1 : ¬0 < ε i / q3) => have q16 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q48 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16
                     (Cash.Proof.hmul _ _ _ _ _ q17 q47 q11) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) :); (Cash.Proof.hfalse q48 :)
                   exact Classical.byContradiction q49) }
  choose a m hb using fun i => exists_best s h (p i)
  have hi i := inside h (hb i) rfl
  let q i := (p i).price (m i)
  let l := (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ)
  let u := Ultrafilter.of l
  have le : ↑u ≤ (atTop : Filter (Finset (Goods S K))) ×ˢ (atTop : Filter ℕ) :=
    Ultrafilter.of_le l
  have hfst : Tendsto (Prod.fst : I → Finset (Goods S K)) u atTop :=
    tendsto_fst.mono_left le
  have hsnd : Tendsto (Prod.snd : I → ℕ) u atTop :=
    tendsto_snd.mono_left le
  have te : Tendsto ε u (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hsnd
  obtain ⟨a',_,hta⟩ := isCompact_univ.ultrafilter_le_nhds (u.map a) (by simp)
  change Tendsto a u (𝓝 a') at hta
  choose q' tq using fun j => limit_between (u := u) tendsto_const_nhds tendsto_const_nhds
    (f := fun i => q i j)
    (a := fun _ => -(2*s.weight j)) (b := fun _ => 2*s.weight j)
    (Eventually.of_forall (fun i => abs_le.mp ((p i).bound (hb i).ok j)))

  have tc x : Tendsto (fun i => bill (q i) x) u (𝓝 (bill q' x)) := by
    simp only [(on_support x).cost]
    exact tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul (tq j))
  have ts := (h.cont.tendsto a').comp hta
  refine ⟨q',a', ?_, fun b => ?_, fun b => ?_⟩
  · intro x y z g ex
    apply le_of_tendsto_of_tendsto ((tc x).add_const g) ((tc y).max (tc z))
    filter_upwards [hfst.eventually (eventually_on x), hfst.eventually (eventually_on y),
      hfst.eventually (eventually_on z)] with i hx hy hz using
        obeys h (hb i) (hi i) hx hy hz ex
  · have ht := ((((s.cont h.offers h.nn).tendsto a').comp hta).add ts).add te
    rw [add_zero] at ht
    apply ge_of_tendsto' ht
    intro i
    refine (near h (hb i) b).trans (add_le_add le_rfl ?_)
    change 2 * (ε i / (2*(d i+1))) * d i ≤ ε i
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq3 := 2 * (d i + 1)
     let qq4 := ε i / qq3
     let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq7 := Cash.Proof.pre (d i) 1 Cash.Proof.eps
     let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
     have qq9 := @Cash.Proof.ajs ℝ qq6 qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
     have qq10 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (d i)) (@Cash.Proof.normOne ℝ qq6) qq9
     have qq11 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq12 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq7) rfl
     have qq13 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)
     have qq14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq10 (Cash.Proof.mulR _ _ _ _ _ _ qq11 qq12 qq13)
     have qq15 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq16 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq15 qq16 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (Cash.Proof.normNeg _ _ _ qq14 qq17) (@Cash.Proof.azl ℝ _ _)
     have qq20 := fun (qq5 : qq3 = 0) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq18 qq5
     let qq22 := qq3⁻¹
     let qq23 := Cash.Proof.pre qq22 1 Cash.Proof.eps
     have qq24 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq23) (@Eq.refl Bool true)
     have qq25 := Cash.Proof.preL (d i) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq23)
     have qq26 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq25 (@Eq.refl Bool true)
     let qq27 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq23
     let qq28 := Cash.Proof.pre (d i) 1 qq23
     let qq29 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq28
     have qq30 := Cash.Proof.mulL _ _ _ _ _ _ qq24 qq26 (@Cash.Proof.aj ℝ qq6 qq27 qq29)
     have qq31 := Cash.Proof.normMul _ _ _ _ _ qq14 (@Cash.Proof.normAtom ℝ qq6 qq22) qq30
     have qq32 := @Cash.Proof.cLeaf ℝ qq6 qq23 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq33 := @Cash.Proof.cLeaf ℝ qq6 qq28 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have qq34 := @Cash.Proof.both ℝ _ qq27 qq29 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq23) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq28) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq32 qq33 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.normNeg _ _ _ qq31 qq34) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have qq37 := fun (qq21 : qq3 * qq22 = 1) => Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq35 qq21
     have qq38 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq3))
     let qq40 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq7)
     have qq41 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq42 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (d i)) qq41 (@Cash.Proof.azr ℝ qq6 qq8)
     have qq43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq42 (hd i)
     have qq44 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq8
     have qq45 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl) qq43 qq44
     have qq46 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
     have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
     have qq48 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq45 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq46 qq47 qq13)
     have qq49 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq50 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq51 := Cash.Proof.both _ _ _ _ _ _ _ qq49 qq50 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
     have qq53 := fun (qq39 : Cash.Proof.Holds Cash.Proof.Kind.eq qq40) => have qq52 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq39 qq48 qq51 :); (Cash.Proof.hfalse qq52 :)
     have qq54 := Or.resolve_left (Or.imp qq20 qq37 (And.right (And.right qq38))) qq53
     have qq55 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (ε i) 1 Cash.Proof.eps)
     have qq56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq55 rfl
     have qq57 := @Cash.Proof.preR ℝ _ (ε i) qq23 Cash.Proof.eps qq23 1 (@Cash.Proof.epsR ℝ qq6 qq23)
     have qq58 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq57 (@Eq.refl Bool true)
     let qq59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (ε i) 1 Cash.Proof.eps)
     let qq60 := Cash.Proof.pre (ε i) 1 qq23
     let qq61 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq60
     have qq62 := Cash.Proof.mulL _ _ _ _ _ _ qq56 qq58 (@Cash.Proof.ajs ℝ qq6 qq59 qq61)
     have qq63 := @Cash.Proof.preR ℝ _ (ε i) qq28 Cash.Proof.eps qq28 1 (@Cash.Proof.epsR ℝ qq6 qq28)
     have qq64 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq63 (@Eq.refl Bool true)
     have qq65 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.node qq61 qq59) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (ε i) 1 qq28))
     have qq66 := Cash.Proof.heqMul _ _ _ qq54 (Cash.Proof.mulL _ _ _ _ _ _ qq62 qq64 qq65)
     have qq67 := Cash.Proof.preL (ε i) _ _ _ 1 (@Cash.Proof.epsL ℝ qq6 qq23)
     have qq68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq67 (@Eq.refl Bool true)
     let qq69 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq60
     have qq70 := @Cash.Proof.normMul ℝ _ (ε i) qq22 qq59 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq23) qq69 (@Cash.Proof.normAtom ℝ qq6 (ε i)) (@Cash.Proof.normAtom ℝ qq6 qq22) qq68
     have qq71 := Eq.trans (@Cash.Rules.div_rule ℝ qq6 (ε i) qq3) qq70
     have qq72 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq60) (@Eq.refl Bool true)
     let qq73 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq60
     have qq74 := @Cash.Proof.normMul ℝ _ 2 qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq69 qq73 (@Cash.Proof.normNat ℝ qq6 2) qq71 qq72
     have qq75 := Cash.Proof.preR (d i) _ _ _ 1 (@Cash.Proof.epsR ℝ qq6 qq23)
     have qq76 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.preL ℝ _ (ε i) qq23 qq7 qq28 1 qq75) (@Eq.refl Bool true)
     have qq77 := Cash.Proof.normMul _ _ _ _ _ qq74 (@Cash.Proof.normAtom ℝ qq6 (d i)) qq76
     have qq78 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (ε i) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq79 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (ε i)) qq78
     have qq80 := Cash.Proof.normSub _ _ _ _ _ qq77 qq79 (@Cash.Proof.aj ℝ _ _ _)
     have qq82 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (ε i)) qq41 (@Cash.Proof.azr ℝ qq6 qq59)
     have qq83 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq82 (he i)
     have qq86 := fun (qq84 : 0 < qq22) => Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq22 _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq22) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6)
       (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq84
     have qq89 := fun (qq87 : qq3 ≤ 0) => Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq18 qq87
     have qq92 := fun (qq90 : Cash.Proof.Holds Cash.Proof.Kind.ge qq40) => Cash.Proof.hfalse (@Cash.Proof.hadd ℝ _ _ _ qq40 _ _ qq90 qq48 qq51)
     have qq93 := Or.resolve_right (Or.imp qq86 qq89 (And.left qq38)) qq92
     have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq60) (@Eq.refl Bool true)
     have qq95 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt qq69 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) qq73 (Cash.Proof.hmul _ _ _ _ _ qq83 qq93 qq68) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq94
     have qq98 := fun (qq1 : ¬2 * qq4 * d i ≤ ε i) => have qq81 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq80 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq96 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq81 qq95
       (@Cash.Proof.left1 ℝ _ _ _ qq73 _ _ (@Cash.Proof.ajs ℝ _ _ qq73) (@Cash.Proof.aj ℝ _ _ _)) :); have qq97 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq66 qq96 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
       (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ qq61 qq59 qq73 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq60 _ _ (@Eq.refl Bool true)) qq78 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq97 :)
     exact Classical.byContradiction qq98)
  · have ta : Tendsto (fun i => bill (q i) (f (a i))) u (𝓝 (bill q' (f a'))) := by
      obtain ⟨t,ht⟩ := h.offers.fin.exists
      simp only [(ht _).cost]
      exact tendsto_finsetSum _ (fun j _ => (((h.offers.cont j).tendsto a').comp hta).mul (tq j))
    apply le_of_tendsto_of_tendsto ((tc _).add_const _) (ta.add ts)
    exact (hfst.eventually h.offers.fin).mono (fun i hf => clears h (hb i) (hi i) hf b)

end Session
end OAI.NumberTheory.RankCircuits.PF
