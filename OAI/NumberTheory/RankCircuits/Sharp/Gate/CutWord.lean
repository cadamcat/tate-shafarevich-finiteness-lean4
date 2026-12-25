-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Selector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Encoder

variable {K : Type} [Field K] {R : Stage K} {l : Line}

/-- Instructions for successive cuts. -/
inductive Cuts
  | high (l : Line) (a : ℝ)
  | box (l : Line) (a b : ℝ)
  | thenDo (u v : Cuts)

namespace Cuts

def length : Cuts → ℕ
  | .thenDo u v => u.length + v.length
  | .high .. | .box .. => 1

lemma pos (u : Cuts) : 1 ≤ u.length := by
  induction u <;> unfold length <;> omega

def Over : Cuts → Axis → Prop
  | .high l _, i | .box l _ _, i => l.axis = i
  | .thenDo u v, i => u.Over i ∧ v.Over i

def act (R : Stage K) : Cuts → (R.A →ₗ[K] R.A)
  | .high l a => R.high l a
  | .box l a b => R.box l a b
  | .thenDo u v => (v.act R).comp (u.act R)

variable (u : Cuts) {x : R.A}

lemma lin : R.Lin (u.act R) := by
  induction u with
  | high => exact .high _ _
  | box => exact lin_box _ _ _
  | thenDo _ _ h g => exact g.comp h

lemma port {P : R.Port} (h : P.All) : ∀ {x}, P x → P (u.act R x) := by
  induction u with
  | high => exact fun hx => hx.high (h _) _
  | box => exact fun hx => hx.box (h _) _ _
  | thenDo _ _ f g => exact fun hx => g (f hx)

lemma rate {r} (hx : R.Rate r x) : R.Rate r (u.act R x) :=
  ⟨u.port ge_all hx.ge,u.port le_all hx.le⟩

variable {u : Cuts} {i : Axis}

lemma Over.mark (hu : u.Over i) (hi : l.axis ≠ i) {a} :
    ∀ {x}, R.Mark l a x → R.Mark l a (u.act R x) := by
  induction u with
  | high m a =>
    have hl : l.axis ≠ m.axis := fun e => hi (e.trans hu)
    exact fun {_} hx => hx.high (mark_safe (.diff hl)) _
  | box m a b =>
    have hl : l.axis ≠ m.axis := fun e => hi (e.trans hu)
    exact fun {_} hx => hx.box (mark_safe (.diff hl)) _ _
  | thenDo _ _ f g => exact fun hx => g hu.2 (f hu.1 hx)

lemma Over.comm (hu : u.Over i) (hi : l.axis ≠ i) (t) :
    Function.Commute (R.high l t) (u.act R) := by
  induction u with
  | high => exact R.high_high (.diff (fun e => hi (e.trans hu))) _ _
  | box m a b =>
    have h : l.Compatible m := .diff (fun e => hi (e.trans hu))
    intro x
    rw [act,box_def,box_def,map_sub,R.high_high h _ _ _,R.high_high h _ _ _]
  | thenDo _ _ f g => exact (g hu.2).comp_right (f hu.1)

lemma Over.comm_box (hu : u.Over i) (hi : l.axis ≠ i) (a b) :
    Function.Commute (R.box l a b) (u.act R) := by
  intro x
  rw [box_def,box_def,map_sub,hu.comm hi a _, hu.comm hi b _]

end Cuts

namespace Watch

variable {Ω : Type}

/-- Signal realization on positive slices. -/
abbrev Reads (w : Watch K Ω) (u : Cuts) (x y : Ω → K) :=
  w.R.Matches (u.act w.R) (w.e x) (w.e y)

variable {w : Watch K Ω} {u v : Cuts} {x y z : Ω → K}

lemma Reads.chain (h : w.Reads u x y) (g : w.Reads v y z) :
    w.Reads (.thenDo u v) x z :=
  fun p => (g p).trans (congrArg (v.act _) (h p))

lemma Reads.mark (h : w.Reads u x y) {i} (hu : u.Over i) (hi : l.axis ≠ i) {a}
    (hx : w.Slope l a x) : w.Slope l a y := by
  intro p; rw [h p]; exact hu.mark hi (hx p)

end Watch

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g a : ℝ} {x : G.Signal}

/-- Cut realization. -/
theorem read (hf : Fuel z C) (hg : 32 ≤ g) (hx : Width z a x) (u : Cuts) :
    G.Get g (fun U =>
      ∃ y : G.Signal, Width z (a + C*(g+u.length+1)*u.length) y ∧
        ∀ w ∈ U, w.Reads u x y) := by
  have hC := hf.big
  induction u generalizing g a x with
  | high l t =>
    refine (G.take hf hg hx l t).map ?_
    rintro U ⟨y,hy,h⟩
    exact ⟨y,hy.mono (by rw [Cuts.length]; (set_option backward.isDefEq.respectTransparency false in
                                            have q4 := fun (q1 : ¬a + C * g ≤ a + C * (g + Nat.cast 1 + 1) * Nat.cast 1) => have q2 : ((a + C * (g + Nat.cast 1 + 1) * Nat.cast 1) : ℝ) < (a + C * g) := ((not_le.mp q1) :);
                                              (lt_irrefl _ (by linear_combination hC + (1 / 2) * q2 : (0 : ℝ) < 0) :)
                                            exact Classical.byContradiction q4)),h⟩
  | box l s t =>
    have hg' : 32 ≤ g+1 := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                               have q5 := fun (q1 : ¬32 ≤ g + 1) => have q3 : ((g + 1) : ℝ) < 32 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + hg : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5)
    refine ((G.take hf hg' hx l s).both (G.take hf hg' hx l t) le_rfl le_rfl).map ?_
    rintro U ⟨⟨y,hy,h⟩,y',hy',h'⟩
    refine ⟨y-y',(hy.sub hy').mono (by rw [Cuts.length]; (set_option backward.isDefEq.respectTransparency false in
                                                          have q4 := fun (q1 : ¬a + C * (g + 1) + 1 ≤ a + C * (g + Nat.cast 1 + 1) * Nat.cast 1) =>
                                                            have q2 : ((a + C * (g + Nat.cast 1 + 1) * Nat.cast 1) : ℝ) < (a + C * (g + 1) + 1) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + hC : (0 : ℝ) < 0) :)
                                                          exact Classical.byContradiction q4)),?_⟩

    intro w hw
    rw [Watch.Reads,map_sub]; exact (h w hw).diff (h' w hw)
  | thenDo u v ih jh =>
    have hg' : 32 ≤ g+1 := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                               have q5 := fun (q1 : ¬32 ≤ g + 1) => have q3 : ((g + 1) : ℝ) < 32 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + hg : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5)
    refine (ih hg' hx).bind le_rfl ?_
    rintro U ⟨y,hy,h⟩
    refine (jh hg' hy).map ?_
    rintro V ⟨d,hd,t⟩ sub
    exact ⟨d,hd.mono (by rw [Cuts.length]; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                            have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q2) q3
                                            let q5 := Cash.Proof.pre C 1 Cash.Proof.eps
                                            let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                            have q7 := @Cash.Proof.ajs ℝ q2 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q4 q7
                                            have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 hC
                                            have q10 := Cash.Proof.right0 _ _ _ _ _ q3 (@Cash.Proof.azl ℝ q2 q6)
                                            have q11 := Cash.Proof.hadd _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) q9 q10
                                            have q12 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 (Cuts.length v) (Cuts.pos v)
                                            have q13 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q3) (@Cash.Proof.ajs ℝ _ _ _)) q12
                                            have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q5) rfl
                                            let q15 : ℝ := Nat.cast (Cuts.length v)
                                            let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
                                            have q17 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q16)
                                            have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                                            let q19 := Cash.Proof.pre C 1 q16
                                            let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ q19
                                            have q21 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q20
                                            have q22 := Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ q11 q13 (Cash.Proof.mulR _ _ _ _ _ _ q14 q18 q21)
                                            have q23 := @Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge 1 (Cuts.length u) (Cuts.pos u)
                                            have q24 := Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normNat ℝ _ 1) q3) (@Cash.Proof.ajs ℝ _ _ _)) q23
                                            have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q2 q5) rfl
                                            let q26 : ℝ := Nat.cast (Cuts.length u)
                                            let q27 := Cash.Proof.pre q26 1 Cash.Proof.eps
                                            have q28 := Cash.Proof.preR C _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q27)
                                            have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                            let q30 := Cash.Proof.pre C 1 q27
                                            let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ q30
                                            have q32 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q31
                                            have q33 := Cash.Proof.hmul _ Cash.Proof.Kind.gt _ _ _ q24 q11 (Cash.Proof.mulL _ _ _ _ _ _ q25 q29 q32)
                                            have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q30) (@Eq.refl Bool true)
                                            have q35 := Cash.Proof.preL q26 _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q16)
                                            have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q35) (@Eq.refl Bool true)
                                            let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
                                            let q38 := Cash.Proof.pre C 1 (Cash.Proof.pre q26 1 q16)
                                            let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
                                            have q40 := Cash.Proof.mulR _ _ _ _ _ _ q34 q36 (@Cash.Proof.ajs ℝ q2 q37 q39)
                                            have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q5) rfl
                                            have q42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q17 rfl
                                            let q43 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                                            have q44 := Cash.Proof.mulR _ _ _ _ _ _ q41 q42 (@Cash.Proof.aj ℝ q2 q6 q43)
                                            have q45 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q39 q6) (Cash.Proof.node q43 q37)
                                            have q46 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q6 q39) (@Cash.Proof.aj ℝ q2 q43 q37) q45
                                            have q47 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q33 q13 (Cash.Proof.mulL _ _ _ _ _ _ q44 q40 q46)
                                            have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q38) (@Eq.refl Bool true)
                                            have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q5) rfl
                                            let q50 := Cash.Proof.leaf ⟨2, 0, 0⟩ q38
                                            let q51 := Cash.Proof.leaf ⟨2, 0, 0⟩ q5
                                            have q52 := Cash.Proof.mulL _ _ _ _ _ _ q48 q49 (@Cash.Proof.aj ℝ q2 q50 q51)
                                            have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q19) (@Eq.refl Bool true)
                                            have q54 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q2 q30) rfl
                                            let q55 := Cash.Proof.leaf ⟨0, 2, 0⟩ q19
                                            let q56 := Cash.Proof.leaf ⟨0, 2, 0⟩ q30
                                            have q57 := Cash.Proof.mulL _ _ _ _ _ _ q53 q54 (@Cash.Proof.aj ℝ q2 q55 q56)
                                            have q58 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q50 q51) (Cash.Proof.node q55 q56)
                                            have q59 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ q47 (@Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q52 q57 q58)
                                            have q60 := @Cash.Proof.aLeaf ℝ q2 q5 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q61 := @Cash.Proof.left1 ℝ _ q50 q51 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q6 (Cash.Proof.node q50 q6) q60 (@Cash.Proof.aj ℝ q2 q50 q6)
                                            have q62 := @Cash.Proof.aLeaf ℝ q2 q30 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q63 := @Cash.Proof.left1 ℝ _ q55 q56 q31 q37 (Cash.Proof.node q55 q37) q62 (@Cash.Proof.aj ℝ q2 q55 q37)
                                            have q64 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q50 q6) (Cash.Proof.node q55 q37)
                                            have q65 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q59 q33 (Cash.Proof.both _ _ _ _ _ _ _ q61 q63 q64)
                                            have q66 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 q26)
                                              (@Cash.Proof.aj ℝ _ _ _)
                                            have q67 := @Cash.Proof.aLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                            let q68 := Cash.Proof.pre g 1 Cash.Proof.eps
                                            have q69 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                            let q70 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q68)
                                            have q71 := @Cash.Proof.aj ℝ q2 q70 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                            have q72 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q67 q69) q71
                                            have q73 := Cash.Proof.normAdd _ _ _ _ _ q66 (@Cash.Proof.normOne ℝ q2) q72
                                            have q74 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q68)
                                            have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
                                            have q76 := Cash.Proof.mulR _ _ _ _ _ _ q49 q75 (@Cash.Proof.ajs ℝ _ q51 _)
                                            have q77 := Cash.Proof.preL C _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q27)
                                            have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q77 rfl
                                            have q79 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 q68)) q51) q31
                                            have q80 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q73 (Cash.Proof.mulR _ _ _ _ _ _ q76 q78 q79)
                                            have q81 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q77 rfl
                                            have q82 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C q68 q27 _ 1 (@Cash.Proof.preL ℝ _ g _ q27 q27 1 (@Cash.Proof.epsL ℝ q2 q27))) rfl
                                            let q83 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 q27)
                                            let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                                            let q85 := Cash.Proof.leaf ⟨2, 0, 0⟩ q30
                                            have q86 := Cash.Proof.mulL _ _ _ _ _ _ q82 q81 (@Cash.Proof.aj ℝ q2 q84 q85)
                                            have q87 := Cash.Proof.preB q26 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                            have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q87) rfl
                                            have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.ajs ℝ _ _ _)
                                            have q90 := Cash.Proof.normMul _ _ _ _ _ q80 (@Cash.Proof.normAtom ℝ q2 q26) q89
                                            have q91 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q90 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q92 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normAtom ℝ q2 q15)
                                              (@Cash.Proof.aj ℝ _ _ _)
                                            have q93 := @Cash.Proof.aj ℝ q2 q70 (Cash.Proof.leaf ⟨1, 0, 0⟩ q16)
                                            have q94 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q67 q69) q93
                                            have q95 := Cash.Proof.normAdd _ _ _ _ _ q92 (@Cash.Proof.normOne ℝ q2) q94
                                            have q96 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q95 (@Cash.Proof.mulR ℝ _ q70 _ q6 _ q20 _ q76 q18 (@Cash.Proof.aj ℝ _ _ q20))
                                            have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q17 rfl
                                            have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ C q68 q16 _ 1 (@Cash.Proof.preL ℝ _ g _ q16 q16 1 (@Cash.Proof.epsL ℝ q2 q16))) rfl
                                            let q99 := Cash.Proof.pre C 1 (Cash.Proof.pre g 1 q16)
                                            let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                            let q101 := Cash.Proof.leaf ⟨2, 0, 0⟩ q19
                                            have q102 := Cash.Proof.mulL _ _ _ _ _ _ q98 q97 (@Cash.Proof.aj ℝ q2 q100 q101)
                                            have q103 := Cash.Proof.preB q15 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps)
                                            have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q103) rfl
                                            let q105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre q15 2 Cash.Proof.eps))
                                            have q106 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node q100 q101) q105
                                            have q107 := Cash.Proof.normMul _ _ _ _ _ q96 (@Cash.Proof.normAtom ℝ q2 q15) (Cash.Proof.mulL _ _ _ _ _ _ q102 q104 q106)
                                            let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 (Cash.Proof.pre q26 2 Cash.Proof.eps))
                                            let q109 := Cash.Proof.node q84 q100
                                            let q110 := Cash.Proof.node q101 q85
                                            have q111 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q84 q100) (@Cash.Proof.ajs ℝ q2 q85 q101) (@Cash.Proof.aj ℝ q2 q109 q110)
                                            let q112 := Cash.Proof.node q109 q110
                                            have q113 := @Cash.Proof.aj ℝ q2 q112 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                            let q114 := Cash.Proof.node q105 q108
                                            have q115 := @Cash.Proof.aj ℝ q2 q114 (Cash.Proof.node q112 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)))
                                            have q116 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q108 q105) (Cash.Proof.left0 _ _ _ _ _ q111 q113) q115
                                            have q117 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 g) (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ _) (@Cash.Proof.normAdd ℝ _ q26 q15 _ _ _ (@Cash.Proof.normAtom ℝ q2 q26)
                                              (@Cash.Proof.normAtom ℝ q2 q15) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.aj ℝ _ _ _)
                                            have q118 := Cash.Proof.normAdd _ _ _ _ _ q117 (@Cash.Proof.normOne ℝ q2) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q5) rfl
                                            have q120 := Cash.Proof.mulR _ _ _ _ _ _ q119 q75 (@Cash.Proof.ajs ℝ _ q6 _)
                                            have q121 := Cash.Proof.mulR _ _ _ _ _ _ q78 q18 (@Cash.Proof.ajs ℝ q2 q31 q20)
                                            let q122 := Cash.Proof.node q20 q31
                                            have q123 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre C 1 q68)) q6) q122
                                            have q124 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 C) q118 (Cash.Proof.mulR _ _ _ _ _ _ q120 q121 q123)
                                            have q125 := Cash.Proof.preR q26 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q16)
                                            have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL C _ _ _ 1 q125) (@Eq.refl Bool true)
                                            have q127 := Cash.Proof.mulR _ _ _ _ _ _ q126 q104 (@Cash.Proof.ajs ℝ q2 q39 q105)
                                            have q128 := Cash.Proof.mulR _ _ _ _ _ _ q88 q36 (@Cash.Proof.aj ℝ q2 q108 q39)
                                            have q129 := @Cash.Proof.aLeaf ℝ q2 q38 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                            have q130 := @Cash.Proof.both ℝ _ q105 q39 q108 q39 q114 q50 (Cash.Proof.node q114 q50) (@Cash.Proof.aj ℝ q2 q105 q108) q129 (@Cash.Proof.aj ℝ q2 q114 q50)
                                            have q131 := Cash.Proof.mulL _ _ _ _ _ _ (@Cash.Proof.mulL ℝ _ _ q6 _ q109 q122 _ (@Cash.Proof.mulR ℝ _ _ _ _ q84 q100 q109 q82 q98 (@Cash.Proof.aj ℝ q2 q84 q100)) q121
                                              (@Cash.Proof.aj ℝ _ q109 q122)) (Cash.Proof.mulL _ _ _ _ _ _ q127 q128 q130) (@Cash.Proof.ajs ℝ _ _ _)
                                            have q132 := Cash.Proof.normMul _ _ _ _ _ q124 (@Eq.trans ℝ _ _ _ (@Cash.Rules.castNatAdd ℝ _ _ _) (@Cash.Proof.normAdd ℝ _ q26 q15 _ _ _ (@Cash.Proof.normAtom ℝ q2 q26)
                                              (@Cash.Proof.normAtom ℝ q2 q15) (@Cash.Proof.aj ℝ _ _ _))) q131
                                            have q133 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 a) q132 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                            have q134 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q135 := @Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q136 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q137 := @Cash.Proof.both ℝ _ q20 q31 q43 q37 Cash.Proof.z Cash.Proof.z Cash.Proof.z q135 q136 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q138 := @Cash.Proof.cLeaf ℝ q2 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q139 := @Cash.Proof.cLeaf ℝ q2 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q140 := @Cash.Proof.both ℝ _ q84 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99) Cash.Proof.z Cash.Proof.z Cash.Proof.z q138 q139 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q141 := Cash.Proof.both _ _ _ _ _ _ _ q140 q137 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q142 := Cash.Proof.both _ _ _ _ _ _ _ q141 q134 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q143 := @Cash.Proof.cLeaf ℝ q2 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                            have q144 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre q15 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q145 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre C 1 (Cash.Proof.pre q26 2 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q146 := Cash.Proof.both _ _ _ _ _ _ _ q144 q145 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q147 := Cash.Proof.both _ _ _ _ _ _ _ q146 q143 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q148 := Cash.Proof.both _ _ _ _ _ _ _ q147 q142 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q149 := @Cash.Proof.aLeaf ℝ q2 q19 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q150 := @Cash.Proof.aLeaf ℝ q2 q30 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q151 := @Cash.Proof.both ℝ _ q101 q85 q43 q37 q20 q31 q122 q149 q150 (@Cash.Proof.aj ℝ q2 q20 q31)
                                            have q152 := @Cash.Proof.both ℝ _ q109 q110 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨0, 1, 0⟩ q99)) (Cash.Proof.node q43 q37) Cash.Proof.z q122 q122 q140 q151
                                              (@Cash.Proof.azl ℝ q2 q122)
                                            have q153 := Cash.Proof.both _ _ _ _ _ _ _ q152 q134 (@Cash.Proof.azr ℝ q2 q122)
                                            let q154 := Cash.Proof.leaf ⟨0, 2, 0⟩ q38
                                            have q155 := Cash.Proof.right0 _ _ _ _ _ q146 (@Cash.Proof.azl ℝ q2 q154)
                                            have q156 := Cash.Proof.both _ _ _ _ _ _ _ q155 q153 (@Cash.Proof.aj ℝ q2 q154 q122)
                                            have q157 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q91 q107 q116) (Cash.Proof.normNeg _ _ _ q133 q148) q156
                                            have q159 := Cash.Proof.left0 _ _ _ _ _ q143 (@Cash.Proof.azl ℝ q2 q6)
                                            have q160 := @Cash.Proof.aLeaf ℝ q2 q19 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q161 := @Cash.Proof.cLeaf ℝ q2 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q162 := @Cash.Proof.both ℝ _ q55 q37 q20 q31 q43 Cash.Proof.z q43 q160 q161 (@Cash.Proof.azr ℝ q2 q43)
                                            have q163 := @Cash.Proof.both ℝ _ (Cash.Proof.node q50 q6) (Cash.Proof.node q55 q37) q154 q122 q6 q43 (Cash.Proof.node q6 q43) q159 q162 (@Cash.Proof.aj ℝ q2 q6 q43)
                                            have q165 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q166 := Cash.Proof.both _ _ _ _ _ _ _ q165 q135 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                            have q168 := fun (q1 : ¬a + C * (g + 1 + Nat.cast (Cuts.length u) + 1) * Nat.cast (Cuts.length u) + C * (g + 1 + Nat.cast (Cuts.length v) + 1) * Nat.cast (Cuts.length v) ≤ a + C * (g + Nat.cast
                                              (Cuts.length u + Cuts.length v) + 1) * Nat.cast (Cuts.length u + Cuts.length v)) => have q158 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q157 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                              have q164 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q65 q158 q163 :); have q167 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q22 q164 q166 :); (Cash.Proof.hfalse q167 :)
                                            exact Classical.byContradiction q168)),
      fun w hw => (h w (sub hw)).chain (t w hw)⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
