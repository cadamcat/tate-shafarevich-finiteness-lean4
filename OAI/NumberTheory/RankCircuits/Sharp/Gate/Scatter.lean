-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

variable {K : Type} [Field K] {Ω : Type}

/-- Cut relation on a watch. -/
abbrev Watch.Take (w : Watch K Ω) (l : Line) (a : ℝ) (x y : Ω → K) :=
  w.R.Matches (w.R.high l a) (w.e x) (w.e y)

/-- Box relation on a watch. -/
abbrev Watch.Box (w : Watch K Ω) (l : Line) (a b : ℝ) (x y : Ω → K) :=
  w.R.Matches (w.R.box l a b) (w.e x) (w.e y)

namespace Game

open Real

variable (G : Game K) [G.Live] {g : ℝ} {x : G.Signal}

/-- Take a slope cut. -/
theorem take_int (hg : 1 ≤ g) (hx : Integer g x) (l : Line) (t : ℝ) :
    G.Get g (fun U => ∃ y, Integer (32*g) y ∧ ∀ w ∈ U, w.Take l t x y) := by
  refine (Live.split (G := G) hg hx l t).map ?_
  rintro U ⟨u,v,rfl,hu,_,h⟩
  refine ⟨u,hu,?_⟩
  intro w hw
  unfold Watch.Take
  rw [map_add]
  exact Stage.matches_split (h w hw).1 (h w hw).2 (by (set_option backward.isDefEq.respectTransparency false in
                                                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                       let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-32 * g)))
                                                       have q5 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (@Cash.Proof.normAtom ℝ q3 (rexp (-32 * g))) (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q8 := Cash.Proof.both _ _ _ _ _ _ _ q7 q6 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                       have q9 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps))
                                                       have q10 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 t) (Cash.Proof.normNeg _ _ _ q5 q8) (Cash.Proof.right1 _ _ _ _ _ q6 q9)
                                                       have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q14 := fun (q1 : ¬t < t + rexp (-32 * g)) => have q11 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q10 (Cash.Proof.negLT _ _ _ q1) :); have q13 := (Cash.L.intersect _ 1 6
                                                         (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q12 (Cash.L.packD _ _ q11)) :); (Cash.L.botD _ q13 :)
                                                       exact Classical.byContradiction q14)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                  have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                    (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp
                                                                                                    (-32 * g)))
                                                                                                  have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 t) q5
                                                                                                  have q7 := Cash.Proof.normAdd _ _ _ _ _ q6 (@Cash.Proof.normAtom ℝ q3 (rexp (-32 * g))) (@Cash.Proof.ajs ℝ _ _ _)
                                                                                                  have q8 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre t 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q9 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                  have q10 := Cash.Proof.both _ _ _ _ _ _ _ q9 q8 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                  have q11 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q7 q10) q6 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q5 (@Cash.Proof.azr ℝ _ _))
                                                                                                  have q13 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                  have q15 := fun (q1 : ¬-(-t + rexp (-32 * g)) < t) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11
                                                                                                    (@Cash.Proof.negLT ℝ _ _ t q1) :); have q14 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q13
                                                                                                    (Cash.L.packD _ _ q12)) :); (Cash.L.botD _ q14 :)
                                                                                                  exact Classical.byContradiction q15))

/-- Split at zero, with oriented branch. -/
theorem scatter (hg : 1 ≤ g) (hx : Integer g x) (l : Line) :
    G.Get g (fun U => ∃ f : Bool → G.Signal, (∑ u, f u) = x ∧
      (∀ u, Integer (32*g) (f u)) ∧
      ∀ w ∈ U, ∀ u, w.Take (l.turn u) 0 x (f u) ∧
        w.Slope (l.turn u) (exp (-32*g)) (f u)) := by
  refine (Live.split (G := G) hg hx l 0).map ?_
  rintro U ⟨u,v,rfl,hu,hv,h⟩
  simp only [neg_zero,zero_add] at h
  refine ⟨fun a => if a then v else u, by simp [add_comm], ?_, ?_⟩
  · rintro (_|_)
    · exact hu
    · exact hv
  intro w hw
  obtain ⟨hu,hv⟩ := h w hw
  unfold Watch.Take
  rw [map_add]
  rintro (_|_)
  · exact ⟨Stage.matches_split hu hv (exp_pos _) (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                      let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                        (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-32 * g)))
                                                      have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                      have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-32 * g))) q6
                                                      have q8 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps))
                                                      have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q12 := fun (q1 : ¬-rexp (-32 * g) < 0) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q7 q5 q8) (Cash.Proof.negLT _ _ _ q1) :);
                                                        have q11 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q10 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q11 :)
                                                      exact Classical.byContradiction q12)),hu⟩
  · rw [add_comm]
    exact ⟨Stage.matches_split (b := exp (-32*g)) hv (by rwa [Line.turn_true,neg_neg]) (exp_pos _) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                                                                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                        have q4 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left
                                                                                                          (Cash.L.Rules.exp (-32 * g)))
                                                                                                        have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                                                                        have q6 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                        have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-32 * g))) q6
                                                                                                        have q8 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps))
                                                                                                        have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-32 * g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                        have q12 := fun (q1 : ¬-rexp (-32 * g) < 0) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _
                                                                                                          (Cash.Proof.normSub _ _ _ _ _ q7 q5 q8) (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q4)
                                                                                                          (Cash.L.negD _ _ 5 q10 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q11 :)
                                                                                                        exact Classical.byContradiction q12)),hv⟩



lemma telescope {A : Type*} [AddCommGroup A] (f : ℤ → A) {a b : ℤ} (h : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k+1)) = f a - f b := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have e : Finset.Ico a (b+1) = insert b (Finset.Ico a b) := by
      ext; simp; omega
    rw [e,Finset.sum_insert (by simp),ih,add_comm,sub_add_sub_cancel]

/-- Bin a small integer signal, with box property at tests seeing
strictly tighter slope bounds. -/
lemma bin (hg : 1 ≤ g) (hx : Integer g x) (l : Line)
    (t : ℤ → ℝ) (ht : Monotone t) (a b : ℤ) (e : a < b)
    (cnt : (b:ℝ)-a ≤ exp g) :
    G.Get g (fun U =>
      ∃ f : ℤ → G.Signal,
        (∑ k ∈ Finset.Ico a b, f k) = x ∧
        (∀ k, k ∉ Finset.Ico a b → f k = 0) ∧
        (∀ k, Integer (65*g) (f k)) ∧
        ∀ w ∈ U, ∀ s r, t a < s → -r < t b →
          w.Slope l s x → w.Slope (-l) r x →
          ∀ k, w.Box l (t k) (t (k+1)) x (f k)) := by
  refine (Get.batchOn (s := Finset.Ico a b)
    (fun k _ => G.take_int (show 1 ≤ 2*g by (set_option backward.isDefEq.respectTransparency false in
                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                             have q5 := fun (q1 : ¬1 ≤ 2 * g) => have q3 : ((2 * g) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 2 * hg : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q5)) (hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                have q5 := fun (q1 : ¬g ≤ 2 * g) => have q3 : ((2 * g) : ℝ) < g := ((not_le.mp q1) :);
                                                                                                  (lt_irrefl _ (by linear_combination hg + q3 : (0 : ℝ) < 0) :)
                                                                                                exact Classical.byContradiction q5))) l (t k))
    g ?_).map ?_

  · rw [Int.card_Ico]; (set_option backward.isDefEq.respectTransparency false in
                        let q2 := b - a
                        have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q4 := 2 * g - g
                        let q5 := rexp q4
                        let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        let q8 := Cash.Proof.pre (log (rexp g)) 1 Cash.Proof.eps
                        let q9 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Int.cast b) 1 Cash.Proof.eps)
                        let q10 : ℝ := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Int.cast a) 1 Cash.Proof.eps)
                        let q11 := Cash.Proof.node q9 q10
                        let q12 := Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps
                        let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                        let q14 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13
                        have q16 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                        have q17 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q18 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Int.cast a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q20 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast a) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q19
                        have q21 := @Cash.Proof.ajs ℝ q7 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                        have q22 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q9) q10
                        have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast b)) q20 (Cash.Proof.right0 _ _ _ _ _ q21 q22)
                        have q24 := @Cash.Proof.sendGap ℝ q7 ℤ (Cash.embeddingInt ℝ) a b rfl e
                        have q25 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q23 q24)
                        have q26 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q27 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Int.cast b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q28 := Cash.Proof.both _ _ _ _ _ _ _ q26 q27 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q29 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Int.cast a) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q31 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Int.cast b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q32 := Cash.Proof.both _ _ _ _ _ _ _ q17 q31 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q33 := Cash.Proof.both _ _ _ _ _ _ _ q32 q18 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q34 := Cash.L.negD _ _ 6 q33 (Cash.L.negD _ _ 5 q30 q25)
                        have q36 := fun (q15 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ q10 _ q9 q11
                          (@Cash.Proof.left0 ℝ _ _ q9 _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q9)) (@Cash.Proof.aj ℝ _ q9 q10)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q15 q16 q34 (@Cash.L.topD ℝ _ _) rfl
                        have q37 := @Cash.L.topD ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps))
                        have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast a)) q18
                        have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Int.cast b)) q38 (@Cash.Proof.aj ℝ q7 q9 q10)
                        have q40 := Cash.Proof.both _ _ _ _ _ _ _ q27 q29 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q41 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp g)) (Cash.Proof.normNeg _ _ _ q39 q40) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q42 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q41 cnt
                        have q43 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q44 := Cash.Proof.both _ _ _ _ _ _ _ q18 q43 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q45 := Cash.Proof.both _ _ _ _ _ _ _ q31 q44 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q46 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp g)) (@Cash.Proof.normAtom ℝ q7 (log (rexp g)))
                        have q47 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp g) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q48 := Cash.Proof.left1 _ _ _ _ _ q47 (@Cash.Proof.azr ℝ q7 q10)
                        have q49 := Cash.Proof.left1 _ _ _ _ _ q48 (@Cash.Proof.aj ℝ q7 q9 q10)
                        have q50 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q51 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                        have q52 := Cash.Proof.left0 _ _ _ _ _ q50 (@Cash.Proof.azl ℝ q7 q51)
                        have q53 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q54 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q55 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q53 q54 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q57 := fun (q6 : Cash.L.D q14 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) q46 q49 q52 _ _ 6 1 (Cash.L.refute _ _ q36) q37 (Cash.L.negD _ _ 5 q45
                          (Cash.L.packD _ _ q42)) (Cash.L.negD _ _ _ q55 q6) (@Eq.refl Bool true)
                        have q58 := @Cash.L.unpackD ℝ q7 q14 Cash.Proof.Kind.ge (Cash.L.refute _ _ q57)
                        let q60 : ℝ := Cash.Proof.pre (max (Int.cast q2) 0) 1 Cash.Proof.eps
                        let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
                        let q62 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
                        let q63 := Cash.Proof.leaf ⟨1, 0, 0⟩ q62
                        let q64 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                        let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q64
                        let q66 := Cash.Proof.node q63 q65
                        have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
                          (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q4))
                        have q68 := Eq.trans (@Cash.Rules.castIntToNat ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (max (Int.cast q2) 0))
                        let q69 := Cash.Proof.pre q5 1 Cash.Proof.eps
                        have q70 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q70
                        have q72 := @Cash.Proof.aj ℝ q7 q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69)
                        have q74 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 (log q5))
                        have q75 := @Cash.Proof.cLeaf ℝ q7 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q76 := @Cash.Proof.left1 ℝ _ q61 (Cash.Proof.leaf ⟨0, 1, 0⟩ q69) (Cash.Proof.leaf ⟨1, 0, 0⟩ q69) Cash.Proof.z q61 q75 (@Cash.Proof.azr ℝ q7 q61)
                        have q77 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q78 := @Cash.Proof.left1 ℝ _ q63 q65 (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) Cash.Proof.z q63 q77 (@Cash.Proof.azr ℝ q7 q63)
                        have q82 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ g _ _ _ _ (@Cash.Proof.normAtom ℝ _ g) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (log (rexp g))) q53)
                          (@Cash.Proof.aj ℝ _ _ _)) (And.right (Cash.L.Rules.exp g))
                        let q83 := Cash.Proof.pre g 1 Cash.Proof.eps
                        have q84 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q83) rfl
                        have q85 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 g) q84
                        have q86 := @Cash.Proof.cLeaf ℝ q7 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 g) q86
                        have q88 := @Cash.Proof.aLeaf ℝ q7 q83 (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q89 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q83) q65
                        have q90 := @Cash.Proof.cLeaf ℝ q7 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q91 := @Cash.Proof.normNeg ℝ _ (log q5) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64) q65 (@Cash.Proof.normAtom ℝ q7 (log q5)) q90
                        have q92 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normSub _ _ _ _ _ q85 q87 q88) q91 q89
                        have q93 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q92 (And.right (Cash.L.Rules.exp q4))
                        have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q83) rfl
                        have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q64) (@Eq.refl Bool true)
                        have q96 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q83) (Cash.Proof.leaf ⟨1, 0, 0⟩ q64)
                        have q97 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q93)) (Cash.Proof.mulL _ _ _ _ _ _ q94 q95 q96)
                        let q99 := Cash.Proof.node q63 q13
                        have q100 := Eq.trans (@Cash.Rules.castIntToNat ℝ q7 q2) (@Cash.Proof.normAtom ℝ q7 (max (Int.cast q2) 0))
                        have q101 := Eq.trans (@Cash.Rules.castIntNat ℝ q7 (Int.toNat q2)) q100
                        have q102 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let q103 := Cash.Proof.leaf ⟨0, 1, 0⟩ q60
                        have q104 := @Cash.Proof.normNeg ℝ _ (Int.cast (Nat.cast (Int.toNat q2))) q61 q103 q101 q102
                        have q105 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q9 q103) q10
                        have q106 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q9 q103) q105
                        have q107 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntSub ℝ q7 b a) q39) q104 q106
                        have q109 := Decidable.byContradiction (fun (q108 : ¬0 ≤ q2) => (by omega : False))
                        have q110 := @Cash.Proof.sendCmp ℝ q7 ℤ (Cash.embeddingInt ℝ) Cash.Proof.Kind.eq (Nat.cast (Int.toNat q2)) q2 (Int.toNat_of_nonneg q109)
                        have q111 := Cash.L.packD _ _ (Cash.Proof.certify _ _ _ _ q107 q110)
                        have q112 := @Cash.Proof.cLeaf ℝ q7 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q113 := @Cash.Proof.left1 ℝ _ q9 q103 q61 Cash.Proof.z q9 q112 (@Cash.Proof.azr ℝ q7 q9)
                        have q114 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q9 q103) q10 q61 q9 q11 q113 (@Cash.Proof.aj ℝ q7 q9 q10)
                        have q115 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q116 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q51 q63 Cash.Proof.z q51 q115 (@Cash.Proof.azl ℝ q7 q51)
                        have q117 := @Cash.Proof.cLeaf ℝ q7 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q118 := @Cash.Proof.both ℝ _ q63 q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q51 Cash.Proof.z Cash.Proof.z Cash.Proof.z q117 q54 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                        have q120 := fun (q98 : Cash.L.D q99 3) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q61) q114 q116 _ _ 4 3
                          (@Cash.L.topD ℝ q7 q11) (@Cash.L.topD ℝ q7 q61) q111 (Cash.L.negD _ _ _ q118 q98) (@Eq.refl Bool true)
                        have q121 := @Cash.L.unpackD ℝ q7 q99 Cash.Proof.Kind.eq (Cash.L.refute _ _ q120)
                        have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q62) (@Eq.refl Bool true)
                        have q123 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) (@Eq.refl Bool true)
                        have q124 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q51
                        have q125 := Cash.Proof.heqMul _ _ _ q121 (Cash.Proof.mulL _ _ _ _ _ _ q122 q123 q124)
                        have q126 := Cash.Proof.hadd _ _ _ _ _ q97 q125 (@Cash.Proof.both ℝ _ _ _ _ q51 _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q51) (@Cash.Proof.aj ℝ _ _ _))
                        have q127 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q82)) q126 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q86 (@Cash.Proof.azr ℝ _ _))
                          (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                        have q130 := fun (q1 : ¬Nat.cast (Int.toNat q2) ≤ q5) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q68 q71 q72) (Cash.Proof.negLE _ _ _ q1) :); have q80 := (fun
                          (q59 : Cash.L.D q66 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q61) q74 q76 q78 _ 1 1 _ (@Cash.L.topD ℝ q7 q61) (Cash.L.packD _ _ q67) (Cash.L.packD _ _ q73) q59
                          (@Eq.refl Bool true) :); have q81 := (@Cash.L.unpackD ℝ q7 q66 Cash.Proof.Kind.gt (Cash.L.refute _ _ q80) :); have q128 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q81 q127
                          (@Cash.Proof.both ℝ _ q63 q65 _ _ _ _ _ q117 (@Cash.Proof.right1 ℝ _ _ _ q65 q51 _ (@Cash.Proof.right0 ℝ _ _ q51 q65 _ q51 q77 (@Cash.Proof.azl ℝ q7 q51)) (@Cash.Proof.aj ℝ _ _ q51)) (@Cash.Proof.azl ℝ _ _)) :);
                          have q129 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q58 q128 q55 :); (Cash.Proof.hfalse q129 :)
                        exact Classical.byContradiction q130)
  intro U h
  choose! y hy cut using h
  let z k := if k ≤ a then x else if b ≤ k then 0 else y k
  refine ⟨fun k => z k - z (k+1), ?_, ?_, ?_, ?_⟩
  · simpa [z,e.not_ge] using telescope z e.le
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    apply sub_eq_zero.mpr
    dsimp [z]
    split_ifs <;> first | rfl | omega
  · have hz k : Integer (32*(2*g)) (z k) := by
      dsimp [z]
      split_ifs
      · exact hx.mono (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                           have q6 := fun (q1 : ¬g ≤ 32 * (2 * g)) => have q4 : ((32 * (2 * g)) : ℝ) < g := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination hg + (1 / 63) * q4 : (0 : ℝ) < 0) :)
                           exact Classical.byContradiction q6))
      · exact .zero
      exact hy k (Finset.mem_Ico.mpr (by omega))
    exact fun k => ((hz _).sub (hz _)).mono (by (set_option backward.isDefEq.respectTransparency false in
                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 30)
                                                 have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 63)
                                                 have q7 := fun (q1 : ¬32 * (2 * g) + 1 ≤ 65 * g) => have q5 : ((65 * g) : ℝ) < (32 * (2 * g) + 1) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q5 + hg : (0 : ℝ) < 0) :)
                                                 exact Classical.byContradiction q7))
  · intro w hw s r hs hr hl hu
    have hz k : w.Take l (t k) x (z k) := by
      dsimp [z]
      split_ifs with ha hb
      · exact hl.all ((ht ha).trans_lt hs)
      · unfold Watch.Take
        rw [map_zero]
        exact hu.none (hr.trans_le (ht hb))
      exact cut k (Finset.mem_Ico.mpr (by omega)) w hw
    intro k
    change w.Box _ _ _ _ (_ - _)
    unfold Watch.Box
    rw [map_sub]
    exact (hz k).diff (hz (k+1))

end Game
end OAI.NumberTheory.RankCircuits.Sharp
