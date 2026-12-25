-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Simplex

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Resolution Stage Real Filter

variable {K : Type} [Field K] {Ω : Type} {r : Resolution}

/-- Approximate rate shares for one patch. -/
abbrev Share := { v // Interior v }

/-- A child signal for each slot, depending on the share triple. -/
abbrev Children (α : Type*) := Share → Trio α

/-- Leave almost-zero-share slots unchanged. -/
def Spare (p : ℝ) {α : Type*} (v : α) (x : Children α) :=
  ∀ (s : Share) (j), s.val j ≤ exp (-p) → x s j = v

/-- A patch. -/
structure Patch (K Ω : Type) [Field K] (r : Resolution) where
  tile : r.Tile K Ω
  box : r.Pair
  share : Share
  near u : tile.t.Compatible box u → ∀ j, |u j - share.val j| ≤ exp (-r.p)

namespace Patch

variable (a : Patch K Ω r)

abbrev post := a.tile.t.post a.box

def value (w : Watch K Ω) (n : ℕ) (p : w.R.Point) (Z : Trio (Ω → K)) :=
  a.post.act _ (w.tri n p Z)

/-- Replacement of tile inputs for the given children. -/
structure Replaces (w : Watch K Ω) (x : Children (Ω → K)) (Z : Trio (Ω → K)) : Prop where
  read j : w.Reads (a.tile.cut j) (x a.share j) (Z j)
  spare j : a.share.val j ≤ exp (-r.p) → Z j = a.tile.x j

variable {a : Patch K Ω r} {w : Watch K Ω}
    {x y : Children (Ω → K)} {Z Z' : Trio (Ω → K)}

lemma reference {v} (h : a.tile.Sound w v) :
    a.Replaces w (fun _ _ => v) a.tile.x :=
  ⟨h.read, fun _ _ => rfl⟩

lemma Replaces.fits (h : a.Replaces w x Z) : a.tile.t.Fits w Z :=
  Tile.fits h.read

variable (n : ℕ) (p : w.R.Point)

lemma triple (a : Patch K Ω r) (Z) :
    w.R.Triple (fun i => a.post.act _ (tri n p (diced i (w.triple Z))))
      (a.value w n p Z) :=
  (tri.triple ..).map a.post.lin.tot

lemma Replaces.ink (h : a.Replaces w x Z) (h' : a.Replaces w y Z') {c : w.R.Hue}
    (like : ∀ s j, c.Like (w.e (x s j)) (w.e (y s j))) :
    c.ink (a.value w n p Z - a.value w n p Z') := by
  refine ((a.triple n p Z).sub (a.triple n p Z')).port (fun i => ?_)
  by_cases bad : ¬ ∃ u, a.tile.t.Compatible a.box u ∧ ∀ j, w.R.At (i j) (u j * p.r)
  · have z := not_ne_iff.mp (mt (h.fits.compatible n p) bad)
    have z' := not_ne_iff.mp (mt (h'.fits.compatible n p) bad)
    rw [z,z',sub_self]; exact c.ink.zero
  obtain ⟨u,hu,hi⟩ := not_not.mp bad
  rw [← map_sub]
  apply a.post.port c.all
  apply tri.ink
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · have e : a.share.val j ≤ exp (-r.p) := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                               have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u j) 1 Cash.Proof.eps))
                                               have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) q3 q4
                                               have q6 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps)
                                               have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q6 rfl
                                               have q8 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q5 z) q7
                                               have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-r.p))) q9
                                               have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps))
                                               have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (a.share.val j)) q10 q11
                                               have q14 := @Cash.Proof.normAtom ℝ q2 (|u j - a.share.val j|)
                                               have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (a.share.val j)) q15
                                               have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps))
                                               have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) q16 q17
                                               have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                               have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q23 := Cash.Proof.both _ _ _ _ _ _ _ q15 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                               have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q18 q21) q23
                                               have q25 := Cash.Proof.normSub _ _ _ _ _ q14 q24 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have q26 := And.right (@Cash.Rules.abs_rule ℝ q2 (u j - a.share.val j))
                                               have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left (And.right q26))
                                               have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |u j - a.share.val j| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q29 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |u j - a.share.val j| 1 Cash.Proof.eps))
                                               have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-r.p))) (Cash.Proof.normNeg _ _ _ q14 q28) q29
                                               have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (near _ _ hu j)
                                               have q32 := Cash.Proof.hadd _ _ _ _ _ q27 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q28 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ _)
                                                 (@Cash.Proof.aj ℝ _ _ _))
                                               have q35 := fun (q1 : ¬a.share.val j ≤ rexp (-r.p)) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :);
                                                 have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q13 q32 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q33 q22 :); (Cash.Proof.hfalse q34 :)
                                               exact Classical.byContradiction q35)
    simp only [diced,Watch.triple,h.spare j e,h'.spare j e,sub_self]
    exact c.ink.zero
  · let q : w.R.Point := ⟨i j, _, mul_pos pos p.pos, hi j⟩
    change c.ink (q.e (w.e (Z j)) - q.e (w.e (Z' j)))
    rw [h.read j q,h'.read j q, ← map_sub]
    exact (a.tile.cut j).port c.all ((like _ _).dif q)

end Patch

/-- Tracking hypotheses at children for one output point p.
We must choose counts totaling `k`, never allocating to potentially
zero shares; and at the resulting positive rates the children must
be tracked for those counts. -/
def Funded (prec : ℝ) (w : Watch K Ω) (T : w.R.Track) (x : Children (Ω → K))
    (p : w.R.Point) (k : ℕ) :=
  ∀ s : Share, ∃ m : Trio ℕ, m.total = k ∧
    (∀ j, s.val j ≤ exp (-prec) → m j = 0) ∧
    ∀ (j) (q : w.R.Point), |q.r / p.r - s.val j| ≤ exp (-prec) →
      T.port (m j) q.r (q.e (w.e (x s j)))

lemma Patch.Replaces.track {a : Patch K Ω r} {w : Watch K Ω}
    {x : Children (Ω → K)} {Z} {T : w.R.Track} {p : w.R.Point} {k} (n : ℕ)
    (h : a.Replaces w x Z) (hx : Funded r.p w T x p k) :
    T.port k p.r (a.value w n p Z) := by
  obtain ⟨m,mk,small,paid⟩ := hx a.share
  refine (a.triple n p Z).port (fun i => ?_)
  by_cases zero : a.post.act _ (tri n p (diced i (w.triple Z))) = 0
  · rw [zero]; exact Port.zero _
  obtain ⟨u,hu,hi⟩ := h.fits.compatible n p zero
  apply a.post.port (T.all _ _)
  let d : Trio ℝ := fun j => u j * p.r
  have e : d.total = p.r := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1
                                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                have q3 := @Cash.Proof.normAtom ℝ q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 0))))
                                have q4 := @Cash.Proof.normAtom ℝ q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 1))))
                                have q5 := @Cash.Proof.normAtom ℝ q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2))))
                                have q6 := Cash.Proof.normAdd _ _ _ _ _ q4 q5 (@Cash.Proof.aj ℝ _ _ _)
                                let q7 := @Cash.Proof.pre Real q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (nat_lit 1) (@Cash.Proof.eps Real q2)
                                let q8 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q7
                                let q9 := @Cash.Proof.pre Real q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))) (nat_lit 1) (@Cash.Proof.eps Real q2)
                                let q10 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q9
                                let q11 := @Cash.Proof.pre Real q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) (nat_lit 1) (@Cash.Proof.eps Real q2)
                                have q12 := @Cash.Proof.aj ℝ q2 (@Cash.Proof.leaf Real q2 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11) (@Cash.Proof.node Real q2 q8 q10)
                                have q13 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q2 q8 q10) q12
                                have q14 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q15 := @Cash.Proof.cLeaf ℝ q2 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q16 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q18 := Cash.Proof.both _ _ _ _ _ _ _ q14 q17 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q19 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q3 q6 q13) q18
                                have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q2) q19 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                have q21 := Interior.total (Triangle.Compatible.toInterior hu)
                                have q22 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q20 q21
                                let q23 := Cash.Proof.pre p.r 1 Cash.Proof.eps
                                have q24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 q23) rfl
                                have q25 := Cash.Proof.preR p.r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q11)
                                have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q25 rfl
                                let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                let q28 := Cash.Proof.pre p.r (nat_lit 1) q11
                                let q29 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q28
                                have q30 := Cash.Proof.mulL _ _ _ _ _ _ q24 q26 (@Cash.Proof.ajs ℝ q2 q27 q29)
                                have q31 := Cash.Proof.preL (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) _ _ _ 1 (@Cash.Proof.epsL ℝ q2 q23)
                                have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q31 rfl
                                have q33 := Cash.Proof.preR p.r _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q9)
                                have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q33 rfl
                                let q35 := @Cash.Proof.pre Real q2 (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) (nat_lit 1) q23
                                let q36 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q35
                                let q37 := Cash.Proof.pre p.r (nat_lit 1) q9
                                let q38 := Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q37
                                have q39 := Cash.Proof.mulL _ _ _ _ _ _ q32 q34 (@Cash.Proof.ajs ℝ q2 q36 q38)
                                have q40 := Cash.Proof.mulL _ _ _ _ _ _ q30 q39 (@Cash.Proof.aj ℝ _ _ _)
                                have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                let q43 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q35
                                have q44 := @Cash.Proof.normMul ℝ _ (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 0)))) p.r q8 q27 q43 q3 (@Cash.Proof.normAtom ℝ q2 p.r) q42
                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                let q46 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q28
                                have q47 := @Cash.Proof.normMul ℝ _ (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 1) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 1)))) p.r (@Cash.Proof.leaf Real q2 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q11) q27 q46 q4 (@Cash.Proof.normAtom ℝ q2 p.r) q45
                                have q48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                let q49 := Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q37
                                have q50 := @Cash.Proof.normMul ℝ _ (u (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (nat_lit 2) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat
                                  (nat_lit 3))) Trio.total._proof_1 (nat_lit 2)))) p.r q10 q27 q49 q5 (@Cash.Proof.normAtom ℝ q2 p.r) q48
                                have q51 := Cash.Proof.normAdd _ _ _ _ _ q47 q50 (@Cash.Proof.aj ℝ q2 q46 q49)
                                let q52 := Cash.Proof.node q49 q43
                                have q53 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q2 q43 q49) (@Cash.Proof.aj ℝ q2 q46 q52)
                                have q54 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q55 := @Cash.Proof.cLeaf ℝ q2 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q56 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q57 := @Cash.Proof.both ℝ _ q49 q43 q38 q36 Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                let q58 := Cash.Proof.node q38 q36
                                have q59 := @Cash.Proof.both ℝ _ q46 q52 q29 q58 Cash.Proof.z Cash.Proof.z Cash.Proof.z q54 q57 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q60 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q44 q51 q53) q59
                                have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q60 (@Cash.Proof.right0 ℝ _ q29 q58 q27 _ _ (@Cash.Proof.ajs ℝ q2 q27 q29) (@Cash.Proof.aj ℝ _ _ q58))
                                have q62 := fun (q41 : Cash.Proof.cmp Cash.Proof.Kind.gt (Trio.total d) p.r) => Cash.Proof.certify _ _ _ _ q61 q41
                                have q64 := @Cash.Proof.cLeaf ℝ q2 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p.r) q64
                                have q66 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q44 q51 q53) q65 (@Cash.Proof.left0 ℝ _ q46 q52 _ _ _ (@Cash.Proof.aj ℝ _ q46 _) (@Cash.Proof.aj ℝ _ _ q52))
                                have q67 := fun (q63 : Cash.Proof.cmp Cash.Proof.Kind.gt p.r (Trio.total d)) => Cash.Proof.certify _ _ _ _ q66 q63
                                let q69 := Cash.Proof.node q29 q27
                                let q70 := Cash.Proof.node q69 q58
                                have q71 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q37) (@Eq.refl Bool true)
                                have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q35) (@Eq.refl Bool true)
                                have q73 := @Cash.Proof.mulL ℝ _ q38 q36 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q49 q43 q52 q71 q72 (@Cash.Proof.aj ℝ q2 q49 q43)
                                have q74 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) (@Eq.refl Bool true)
                                have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q23) rfl
                                let q76 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
                                let q77 := Cash.Proof.node q46 q76
                                have q78 := @Cash.Proof.mulL ℝ _ q29 q27 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q46 q76 q77 q74 q75 (@Cash.Proof.aj ℝ q2 q46 q76)
                                have q79 := Cash.Proof.mulL _ _ _ _ _ _ q78 q73 (@Cash.Proof.aj ℝ q2 q77 q52)
                                have q80 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q22 q40) q79
                                have q81 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q28) rfl
                                have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q23) rfl
                                have q83 := @Cash.Proof.mulL ℝ _ q46 q76 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q29 q27 q69 q81 q82 (@Cash.Proof.aj ℝ q2 q29 q27)
                                have q84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q37) rfl
                                have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q35) rfl
                                have q86 := @Cash.Proof.mulL ℝ _ q49 q43 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 q36 q58 q84 q85 (@Cash.Proof.aj ℝ q2 q38 q36)
                                have q87 := @Cash.Proof.mulL ℝ _ q77 q52 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q69 q58 q70 q83 q86 (@Cash.Proof.aj ℝ q2 q69 q58)
                                have q88 := @Cash.Proof.heqMul ℝ _ (Cash.Proof.node q77 q52) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q70 q80 q87
                                have q89 := @Cash.Proof.cLeaf ℝ q2 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q90 := Cash.Proof.both _ _ _ _ _ _ _ q89 q64 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q91 := @Cash.Proof.cLeaf ℝ q2 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q92 := @Cash.Proof.cLeaf ℝ q2 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q93 := Cash.Proof.both _ _ _ _ _ _ _ q91 q92 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q94 := Cash.Proof.both _ _ _ _ _ _ _ q90 q93 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                have q96 := fun (q68 : @Cash.Proof.Holds Real q2 Cash.Proof.Kind.gt q70) => have q95 := (Cash.Proof.hadd _ _ _ _ _ q68 (Cash.Proof.heqMul _ _ _ q88 q79) q94 :); (Cash.Proof.hfalse q95 :)
                                have q99 := fun (q1 : ¬Trio.total d = p.r) => have q97 := (Or.resolve_left (Or.imp q62 q67 (Cash.Proof.neCases _ _ _ q1)) q96 :); have q98 := (Cash.Proof.hadd _ _ _ _ _
                                  (Cash.Proof.heqMul _ _ _ q22 q40) q97 q94 :); (Cash.Proof.hfalse q98 :)
                                exact Classical.byContradiction q99)
  rw [← mk, ← e]
  apply tri.track
  intro j
  rcases (hu.nonneg j).eq_or_lt with z|pos
  · rw [small j (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                     have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u j) 1 Cash.Proof.eps))
                     have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) q3 q4
                     have q6 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps)
                     have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q6 rfl
                     have q8 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q5 z) q7
                     have q9 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-r.p))) q9
                     have q11 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps))
                     have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (a.share.val j)) q10 q11
                     have q14 := @Cash.Proof.normAtom ℝ q2 (|u j - a.share.val j|)
                     have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (a.share.val j)) q15
                     have q17 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u j) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps))
                     have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) q16 q17
                     have q19 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (a.share.val j) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q20 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (u j) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                     have q23 := Cash.Proof.both _ _ _ _ _ _ _ q15 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                     have q24 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normNeg _ _ _ q18 q21) q23
                     have q25 := Cash.Proof.normSub _ _ _ _ _ q14 q24 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                     have q26 := And.right (@Cash.Rules.abs_rule ℝ q2 (u j - a.share.val j))
                     have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q25 (And.left (And.right q26))
                     have q28 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre |u j - a.share.val j| 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                     have q29 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-r.p)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre |u j - a.share.val j| 1 Cash.Proof.eps))
                     have q30 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-r.p))) (Cash.Proof.normNeg _ _ _ q14 q28) q29
                     have q31 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q30 (near _ _ hu j)
                     have q32 := Cash.Proof.hadd _ _ _ _ _ q27 q31 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q28 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                     have q35 := fun (q1 : ¬a.share.val j ≤ rexp (-r.p)) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q33 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q13 q32
                       (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q15 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                       have q34 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q33 q22 :); (Cash.Proof.hfalse q34 :)
                     exact Classical.byContradiction q35)), show d j = 0 by (set_option backward.isDefEq.respectTransparency false in
                                                                             rename_i qi1
                                                                             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                             have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                             have q4 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (u j) 1 Cash.Proof.eps))
                                                                             have q5 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) q3 q4
                                                                             have q6 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre p.r 1 Cash.Proof.eps)
                                                                             have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (u j) _ _ _ 1 q6) rfl
                                                                             have q8 := Cash.Proof.heqMul _ _ _ (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q5 z) q7
                                                                             let q9 := Cash.Proof.pre (u j) 1 (Cash.Proof.pre p.r 1 Cash.Proof.eps)
                                                                             have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                                                                             have q12 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                             have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) (@Cash.Proof.normAtom ℝ _ _) q7) q12
                                                                             have q14 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                                             have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q13 q14
                                                                             have q16 := fun (q11 : Cash.Proof.cmp Cash.Proof.Kind.gt (d j) 0) => Cash.Proof.certify _ _ _ _ q15 q11
                                                                             have q19 := fun (q17 : Cash.Proof.cmp Cash.Proof.Kind.gt 0 (d j)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                               (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (u j)) (@Cash.Proof.normAtom ℝ _ _) q7) q3 (@Cash.Proof.azr ℝ _ _)) q17
                                                                             have q21 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                             have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) rfl
                                                                             have q23 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q8 q10) q22
                                                                             have q25 := fun (q20 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q20 q23 q21)
                                                                             have q28 := fun (q1 : ¬d j = 0) => have q26 := (Or.resolve_left (Or.imp q16 q19 (Cash.Proof.neCases _ _ _ q1)) q25 :); have q27 := (Cash.Proof.hadd _ _ _ _ _
                                                                               (Cash.Proof.heqMul _ _ _ q8 q10) q26 q21 :); (Cash.Proof.hfalse q27 :)
                                                                             exact Classical.byContradiction q28)]
    exact T.free _
  · let q : w.R.Point := ⟨i j, _, mul_pos pos p.pos, hi j⟩
    have g : q.r / p.r = u j := mul_div_cancel_right₀ _ p.pos.ne'
    change T.port (m j) q.r (q.e (w.e (Z j)))
    rw [h.read j q]
    exact (a.tile.cut j).port (T.all _ _) (paid j q (by rw [g]; exact a.near u hu j))

namespace Resolution

abbrev Pages (r : Resolution) := r.Index × r.Pair

lemma pages_size : Fintype.card r.Pages ≤ exp (10^12*r.p) := by
  rw [Fintype.card_prod]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Fintype.card (Pair r)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q4 := rexp (10 ^ 12 * r.p)
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 : ℝ := Nat.cast (Fintype.card (Index r))
   let q8 := Cash.Proof.pre q7 1 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := 2 * 10 ^ 11 * r.p
   let q14 := rexp q13
   let q15 := log q14
   let q16 := Cash.Proof.pre q15 1 Cash.Proof.eps
   let q17 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
   let q18 := Cash.Proof.node q11 q17
   have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Rules.natNonneg ℝ q6 q2)
   let q22 : ℝ := Nat.cast q2
   let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 q23)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (Cash.L.Rules.exp (10 ^ 12 * r.p)))
   have q26 := @Cash.Rules.castNatMul ℝ q6 (Fintype.card (Index r)) q2
   have q27 := @Cash.Proof.preL ℝ _ q7 Cash.Proof.eps q23 q23 1 (@Cash.Proof.epsL ℝ q6 q23)
   have q28 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q27 (@Eq.refl Bool true)
   have q29 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) (@Cash.Proof.normAtom ℝ q6 q22) q28
   let q30 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q31 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q31
   let q33 := Cash.Proof.leaf ⟨0, 1, 0⟩ q30
   have q34 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q26 q29) q32 (@Cash.Proof.aj ℝ q6 q24 q33)
   have q36 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ _ _)
   have q37 := @Cash.Proof.cLeaf ℝ q6 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q38 := @Cash.Proof.left1 ℝ _ q24 q33 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30) Cash.Proof.z q24 q37 (@Cash.Proof.azr ℝ q6 q24)
   let q39 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
   have q40 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q41 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
   let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q41
   have q43 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.azr ℝ q6 q42)
   let q44 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q45 := Cash.Proof.node q42 q44
   have q50 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q51 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q52 := @Cash.Proof.normNeg ℝ _ q7 q9 q51 (@Cash.Proof.normAtom ℝ q6 q7) q50
   let q53 := Cash.Proof.pre q14 1 Cash.Proof.eps
   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q14) q52 (@Cash.Proof.ajs ℝ q6 q54 q51)
   have q56 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 (@index_size r)
   have q57 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := @Cash.Proof.cLeaf ℝ q6 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @Cash.Proof.both ℝ _ q51 q54 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q53) Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q58 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q62 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q64 := Cash.Proof.both _ _ _ _ _ _ _ q62 q63 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q65 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
   have q68 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q69 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q70 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q71 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q72 := Cash.L.log2Upper _ _ q69 (Cash.Proof.left1 _ _ _ _ _ q70 q71)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q74 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q74 rfl
   have q76 := Cash.Proof.mulL _ _ _ _ _ _ q73 q75 (@Cash.Proof.aj ℝ _ _ _)
   have q77 := Cash.L.posScaleD _ _ _ 1 q68 q76 (Cash.L.packD _ _ q72)
   have q78 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q77
   have q79 := @Cash.Proof.hpos ℝ q6 (⟨1730095386240000000000, 0, 0⟩) rfl
   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1730095386240000000000, 0, 0⟩) (⟨1730095386240000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1730095386240000000000, 0, 0⟩) (⟨0, 2496000000000000000000, 0⟩) q74 rfl
   have q82 := Cash.Proof.mulL _ _ _ _ _ _ q80 q81 (@Cash.Proof.aj ℝ _ _ _)
   have q83 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q84 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q85 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q86 := Cash.L.log2Lower _ _ q69 (Cash.Proof.left0 _ _ _ _ _ q84 q85)
   have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := Cash.Proof.both _ _ _ _ _ _ _ q84 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q89 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q74 rfl
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q89 q90 (@Cash.Proof.aj ℝ _ _ _)
   have q92 := Cash.L.posScaleD _ _ _ 2 q83 q91 (Cash.L.negD _ _ 1 q88 (Cash.L.packD _ _ q86))
   have q93 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q94 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ q93 q94 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q96 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q95 q92)
   have q97 := @Cash.Proof.hpos ℝ q6 (⟨1730095361280000000000, 0, 0⟩) rfl
   have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1730095361280000000000, 0, 0⟩) (⟨0, 1730095361280000000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q99 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1730095361280000000000, 0, 0⟩) (⟨2496000000000000000000, 0, 0⟩) q74 rfl
   have q100 := Cash.Proof.mulL _ _ _ _ _ _ q98 q99 (@Cash.Proof.aj ℝ _ _ _)
   let q106 := 2 * 10 ^ 10 * r.p
   let q107 := rexp q106
   let q108 := log q107
   let q109 := Cash.Proof.pre q108 1 Cash.Proof.eps
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   let q111 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q112 := Cash.Proof.pre (Cash.L.Lg q111) 1 Cash.Proof.eps
   let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
   let q114 := Cash.Proof.node q110 q113
   have q118 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q119 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   have q120 := @Cash.Proof.normNeg ℝ _ q22 q111 q119 (@Cash.Proof.normAtom ℝ q6 q22) q118
   let q121 := Cash.Proof.pre q107 1 Cash.Proof.eps
   let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q121
   have q123 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q107) q120 (@Cash.Proof.ajs ℝ q6 q122 q119)
   have q124 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q123 (@pair_size r)
   have q125 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.cLeaf ℝ q6 q121 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q127 := Cash.Proof.leaf ⟨0, 1, 0⟩ q121
   have q128 := @Cash.Proof.both ℝ _ q119 q122 q111 q127 Cash.Proof.z Cash.Proof.z Cash.Proof.z q125 q126 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q129 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q107) (@Cash.Proof.normAtom ℝ q6 q108)
   have q130 := @Cash.Proof.cLeaf ℝ q6 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q131 := @Cash.Proof.left1 ℝ _ q111 q127 q122 Cash.Proof.z q111 q130 (@Cash.Proof.azr ℝ q6 q111)
   have q132 := @Cash.Proof.cLeaf ℝ q6 q109 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
   have q134 := Cash.Proof.left0 _ _ _ _ _ q132 (@Cash.Proof.azl ℝ q6 q133)
   have q135 := @Cash.Proof.cLeaf ℝ q6 q109 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q136 := @Cash.Proof.cLeaf ℝ q6 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q137 := Cash.Proof.leaf ⟨0, 1, 0⟩ q109
   have q138 := @Cash.Proof.both ℝ _ q110 q113 q137 q133 Cash.Proof.z Cash.Proof.z Cash.Proof.z q135 q136 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q144 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1730095386240000000000, 0, 0⟩) (⟨0, 1730095361280000000000, 0⟩) (⟨24960000000000, 0, 0⟩) rfl
   have q145 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨24960000000000, 0, 0⟩ Cash.Proof.eps) q42
   have q146 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2496000000000000000000, 0⟩) (⟨2496000000000000000000, 0, 0⟩) rfl
   have q147 := Cash.Proof.right0 _ _ _ _ _ q146 (@Cash.Proof.azl ℝ q6 q42)
   let q148 := Cash.Proof.node (Cash.Proof.leaf ⟨24960000000000, 0, 0⟩ Cash.Proof.eps) q42
   let q149 := Cash.Proof.node q44 q113
   let q150 := Cash.Proof.node q110 q149
   have q151 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q144 q147 q145) (@Cash.Proof.aj ℝ q6 q148 q150)
   have q153 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q6 10)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q155 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q156 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q153 q154) q155
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q158 := Cash.Proof.powSucc _ _ _ _ _ q156 (@Cash.Proof.normNat ℝ q6 10) q157
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨100000, 0, 0⟩) (⟨100000, 0, 0⟩) (⟨10000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q160 := Cash.Proof.mLeaf _ _ _ (⟨10000000000, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q161 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q158 q159) (@Cash.Proof.normNat ℝ q6 10) q160
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨100000000000, 0, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q163 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) q161 q162
   let q164 := Cash.Proof.pre r.p 1 Cash.Proof.eps
   have q165 := Cash.Proof.mLeaf _ _ _ (⟨200000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q164) rfl
   have q166 := Cash.Proof.normMul _ _ _ _ _ q163 (@Cash.Proof.normAtom ℝ q6 r.p) q165
   have q167 := @Cash.Proof.cLeaf ℝ q6 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q168 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q15) q167
   have q169 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨200000000000, 0, 0⟩ q164) q17
   have q170 := @And.right (0 < q14) (q15 = q13) (Cash.L.Rules.exp q13)
   have q171 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q166 q168 q169) q170
   have q172 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨200000000000, 0, 0⟩) (⟨0, 200000000000, 0⟩) rfl
   have q173 := Cash.Proof.both _ _ _ _ _ _ _ q63 q172 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q174 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q66 (Cash.Proof.leaf ⟨0, 200000000000, 0⟩ q164)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q173 (Cash.L.packD _ _ q171))
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q16) rfl
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 200000000000, 0⟩) (⟨0, 1, 0⟩) (⟨200000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
   have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ q17 _)
   have q178 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q108) q135
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨10000000000, 0, 0⟩) (⟨20000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q180 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (Cash.Proof.powDouble _ _ _ _ q158 q159) q179
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨20000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q164) rfl
   have q182 := Cash.Proof.normMul _ _ _ _ _ q180 (@Cash.Proof.normAtom ℝ q6 r.p) q181
   let q183 := Cash.Proof.leaf ⟨20000000000, 0, 0⟩ q164
   have q184 := Cash.Proof.normSub _ _ _ _ _ q182 q178 (@Cash.Proof.ajs ℝ q6 q183 q137)
   have q185 := @And.right (0 < q107) (q108 = q106) (Cash.L.Rules.exp q106)
   have q186 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q184 q185
   have q187 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨20000000000, 0, 0⟩) (⟨0, 20000000000, 0⟩) rfl
   have q188 := Cash.Proof.both _ _ _ _ _ _ _ q132 q187 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q189 := Cash.Proof.leaf ⟨0, 20000000000, 0⟩ q164
   have q190 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q110 q189) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q188 (Cash.L.packD _ _ q186))
   have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q109) (@Eq.refl Bool true)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 20000000000, 0⟩) (⟨0, 1, 0⟩) (⟨20000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
   have q193 := @Cash.Proof.mulL ℝ _ q110 q189 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q137 q183 (Cash.Proof.node q137 q183) q191 q192 (@Cash.Proof.aj ℝ q6 q137 q183)
   have q194 := @Cash.Proof.aLeaf ℝ q6 q164 (⟨200000000000, 0, 0⟩) (⟨20000000000, 0, 0⟩) (⟨220000000000, 0, 0⟩) rfl
   let q195 := Cash.Proof.node q17 q137
   have q196 := @Cash.Proof.aj ℝ q6 q195 (Cash.Proof.leaf ⟨220000000000, 0, 0⟩ q164)
   have q197 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q17 q137) q194 q196
   have q198 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q174 q177) (Cash.Proof.heqMul _ _ _ q190 q193) q197
   have q199 := Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q200 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q153 q154) (@Cash.Proof.normNat ℝ q6 10) q199
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q202 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q203 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q200 q201) q202
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨1000000000000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q164) rfl
   have q205 := Cash.Proof.normMul _ _ _ _ _ q203 (@Cash.Proof.normAtom ℝ q6 r.p) q204
   have q206 := @Cash.Proof.cLeaf ℝ q6 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q207 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q206
   have q208 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ q164) q44
   have q209 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q205 q207 q208) (And.right (Cash.L.Rules.exp (10 ^ 12 * r.p)))
   have q210 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
   have q211 := Cash.Proof.both _ _ _ _ _ _ _ q40 q210 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q212 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q213 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q212 (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ q164)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q211 (Cash.L.packD _ _ q209))
   have q214 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
   have q215 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q216 := Cash.Proof.both _ _ _ _ _ _ _ q214 q215 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q217 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q218 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 32) q217
   have q219 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q164) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
   have q220 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 r.p) q218 q219
   have q221 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q220 (big r)
   have q222 := Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨1, 0, 31⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 31⟩) (⟨0, 1, 31⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
   have q224 := Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@Cash.Proof.aj ℝ _ _ _)
   have q225 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 31⟩) rfl) q224 (Cash.L.negD _ _ 5 q216 (Cash.L.packD _ _ q221))
   have q226 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨0, 1, 31⟩) (⟨1, 0, 31⟩) rfl
   have q227 := Cash.Proof.both _ _ _ _ _ _ _ q93 q226 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q228 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 31⟩ q164)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q227 q225)
   have q229 := @Cash.Proof.hpos ℝ q6 (⟨24960000000000, 0, 0⟩) rfl
   have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨24960000000000, 0, 0⟩) (⟨0, 24960000000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 31⟩) (⟨24960000000000, 0, 0⟩) (⟨780000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q164) rfl
   have q232 := Cash.Proof.mulL _ _ _ _ _ _ q230 q231 (@Cash.Proof.aj ℝ _ _ _)
   let q234 := Cash.Proof.node (Cash.Proof.node q42 q65) q113
   have q235 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q111) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) q28 (@Cash.Proof.aj ℝ q6 q11 q133)
     (@Cash.Proof.both ℝ _ _ q113 q11 q133 q42 _ q42 (@Cash.Proof.left1 ℝ _ q42 q65 q11 _ q42 (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q6 q42)) q136 (@Cash.Proof.azr ℝ q6 q42))
   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q112) (@Eq.refl Bool true)
   have q240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q41) (@Eq.refl Bool true)
   have q241 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
   let q242 := Cash.Proof.leaf ⟨0, 1, 0⟩ q41
   have q243 := Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@Cash.Proof.aj ℝ q6 q242 q11)
   let q244 := Cash.Proof.node q242 q11
   have q245 := Cash.Proof.mulL _ _ _ _ _ _ q243 q239 (@Cash.Proof.aj ℝ q6 q244 q133)
   have q247 := @Cash.Proof.aLeaf ℝ q6 q164 (⟨0, 1000000000000, 0⟩) (⟨780000000000, 0, 0⟩) (⟨0, 220000000000, 0⟩) rfl
   let q248 := Cash.Proof.leaf ⟨0, 220000000000, 0⟩ q164
   have q249 := Cash.Proof.right0 _ _ _ _ _ q247 (@Cash.Proof.aj ℝ q6 q248 q133)
   let q250 := Cash.Proof.node q248 q133
   have q251 := Cash.Proof.left1 _ _ _ _ _ q249 (@Cash.Proof.aj ℝ q6 q212 q250)
   let q252 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 24960000000000, 0⟩ Cash.Proof.eps) q244
   have q253 := @Cash.Proof.aj ℝ q6 q252 (Cash.Proof.node q212 q250)
   have q255 := @Cash.Proof.cLeaf ℝ q6 q164 (⟨220000000000, 0, 0⟩) (⟨0, 220000000000, 0⟩) rfl
   have q256 := Cash.Proof.right0 _ _ _ _ _ q255 (@Cash.Proof.azl ℝ q6 q133)
   have q257 := Cash.Proof.right1 _ _ _ _ _ q256 (@Cash.Proof.aj ℝ q6 q212 q133)
   let q258 := Cash.Proof.node q212 q133
   have q259 := Cash.Proof.left1 _ _ _ _ _ q257 (@Cash.Proof.aj ℝ q6 q195 q258)
   let q260 := Cash.Proof.node q195 q258
   have q261 := Cash.Proof.right1 _ _ _ _ _ q259 (@Cash.Proof.aj ℝ q6 q252 q260)
   have q263 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨24960000000000, 0, 0⟩) (⟨0, 24960000000000, 0⟩) rfl
   have q264 := @Cash.Proof.cLeaf ℝ q6 q41 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q265 := @Cash.Proof.right0 ℝ _ q242 q11 q42 Cash.Proof.z q11 q264 (@Cash.Proof.azl ℝ q6 q11)
   have q266 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨24960000000000, 0, 0⟩ Cash.Proof.eps) q42 (Cash.Proof.leaf ⟨0, 24960000000000, 0⟩ Cash.Proof.eps) q244 Cash.Proof.z q11 q11 q263 q265 (@Cash.Proof.azl ℝ q6 q11)
   have q267 := @Cash.Proof.right1 ℝ _ q17 q137 q110 Cash.Proof.z q17 q135 (@Cash.Proof.azr ℝ q6 q17)
   have q268 := Cash.Proof.both _ _ _ _ _ _ _ q40 q136 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q269 := @Cash.Proof.both ℝ _ q110 q149 q195 q258 q17 Cash.Proof.z q17 q267 q268 (@Cash.Proof.azr ℝ q6 q17)
   have q270 := @Cash.Proof.both ℝ _ q148 q150 q252 q260 q11 q17 q18 q266 q269 (@Cash.Proof.aj ℝ q6 q11 q17)
   have q272 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q273 := Cash.Proof.both _ _ _ _ _ _ _ q272 q167 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q275 := fun (q1 : ¬Nat.cast (Fintype.card (Index r) * q2) ≤ q4) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q47 := (fun (q21 : Cash.L.D q24 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) q36 q38 q43 _ 1 1 _ q21 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q35) (@Cash.L.topD ℝ q6 q45) (@Eq.refl Bool true) :); have q49 := (fun
     (q19 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q8 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q7 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ q19 (Cash.L.packD _ _ q20) (Cash.L.refute _ _ q47) rfl :);
     have q61 := (fun (q5 : Cash.L.D q18 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) (@Cash.L.linkGiven ℝ _ _ q14 _ _ (@Cash.Proof.normAtom ℝ _ q14) (@Cash.Proof.normAtom ℝ _ q15))
     (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.left1 ℝ _ q11 q17 _ _ q11 (@Cash.Proof.cLeaf ℝ _ q16 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) _ _ 6 _ (Cash.L.refute _ _ q49)
     (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q59 (Cash.L.packD _ _ q56)) q5 rfl :); have q67 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q65 q66) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q64 (Cash.L.refute _ _ q61)) :); have q103 := (fun
     (q101 : Cash.L.D q45 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q24) q36 q38 q43 _ 1 1 _ (@Cash.L.topD ℝ q6 q24) (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q35) q101 rfl :);
     have q104 := (@Cash.L.unpackD ℝ q6 q45 Cash.Proof.Kind.gt (Cash.L.refute _ _ q103) :); have q117 := (fun (q115 : Cash.L.D q111 6) => Cash.L.Product.conflict _ _ _ q28 _ _ _ (Cash.L.refute _ _ q49) q115 (Cash.L.refute _ _ q47) rfl :);
     have q140 := (fun (q105 : Cash.L.D q114 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q111) q129 q131 q134 _ _ 6 1 (Cash.L.refute _ _ q117) (@Cash.L.topD ℝ q6 q122) (Cash.L.negD _ _ 5 q128
     (Cash.L.packD _ _ q124)) (Cash.L.negD _ _ _ q138 q105) (@Eq.refl Bool true) :); have q141 := (@Cash.L.unpackD ℝ q6 q114 Cash.Proof.Kind.ge (Cash.L.refute _ _ q140) :); have q142 := (Cash.Proof.hadd _ _ _ _ _ q104 q141
     (@Cash.Proof.left1 ℝ _ q42 q44 q114 _ _ (@Cash.Proof.right1 ℝ _ q110 q113 q44 _ _ (@Cash.Proof.aj ℝ _ q44 q113) (@Cash.Proof.aj ℝ _ q110 _)) (@Cash.Proof.aj ℝ _ q42 _)) :);
     have q143 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q96 q97 q100) q142 (@Cash.Proof.right0 ℝ _ q42 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q42 _ _ (@Cash.Proof.aj ℝ _ _ q42)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q152 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q78 q79 q82) q143 q151 :); have q236 := (@Cash.L.weaken ℝ _ q24 1 3 rfl
     (Cash.L.refute _ _ q47) :); have q237 := (fun (q233 : Cash.L.D q234 3) => Cash.L.orClash _ _ _ _ q235 q236 q233 :); have q238 := (@Cash.L.unpackD ℝ q6 q234 Cash.Proof.Kind.eq (Cash.L.refute _ _ q237) :);
     have q246 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q228 q229 q232) (Cash.Proof.heqMul _ _ _ q238 q245) (@Cash.Proof.both ℝ _ _ _ q244 q133 _ _ _ (@Cash.Proof.aj ℝ _ _ q244) (@Cash.Proof.aj ℝ _ _ q133)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q254 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q213 q246 (Cash.Proof.right1 _ _ _ _ _ q251 q253) :); have q262 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q198 q254 q261 :);
     have q271 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q152 q262 q270 :); have q274 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q67 q271 q273 :); (Cash.Proof.hfalse q274 :)
   exact Classical.byContradiction q275)

abbrev Folio (r : Resolution) (K Ω : Type) [Field K] :=
  r.Pages → Patch K Ω r

namespace Folio

/-- Decomposition of v over the folio, on original tile inputs. -/
structure Sound (f : r.Folio K Ω) (w : Watch K Ω) (v : Ω → K) : Prop where
  sound i : (f i).tile.Sound w v
  decomp n (p : w.R.Point) : p.e (w.e v) = ((-2 : K)⁻¹) •
    ∑ i, (f i).value w n p (f i).tile.x

/-- Spectral evaluation of a replacement. -/
def Eval (f : r.Folio K Ω) (w : Watch K Ω) (x : Children (Ω → K)) (v : Ω → K) :=
  ∃ Z : _ → _, (∀ i, (f i).Replaces w x (Z i)) ∧
    ∀ᶠ n in atTop, ∀ p : w.R.Point, p.e (w.e v) = ((-2 : K)⁻¹) •
      ∑ i, (f i).value w n p (Z i)

variable {f : r.Folio K Ω} {w : Watch K Ω} {x y : Children (Ω → K)} {u v : Ω → K}

lemma Sound.eval (h : f.Sound w v) : f.Eval w (fun _ _ => v) v :=
  ⟨_, fun i => Patch.reference (h.sound i), Eventually.of_forall h.decomp⟩

lemma Eval.like (h : f.Eval w x u) (h' : f.Eval w y v) {c : w.R.Hue}
    (g : ∀ s j, c.Like (w.e (x s j)) (w.e (y s j))) :
    c.Like (w.e u) (w.e v) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨_,b,e'⟩ := h'
  obtain ⟨n,hn,hn'⟩ := (e.and e').exists
  intro p
  rw [map_sub,hn p,hn' p, ← smul_sub, ← Finset.sum_sub_distrib]
  exact c.ideal.scalar (c.ink.sum fun i _ => (a i).ink n p (b i) g) _

lemma Eval.track (h : f.Eval w x u) {T : w.R.Track} {p : w.R.Point} {k}
    (hx : Funded r.p w T x p k) :
    T.port k p.r (p.e (w.e u)) := by
  obtain ⟨_,a,e⟩ := h
  obtain ⟨n,hn⟩ := e.exists
  rw [hn p]
  exact T.scalar _ _ (Port.sum _ (fun i _ => (a i).track n hx)) _

end Folio
end Resolution

/-- A ±1 signal. -/
def Sign (x : Ω → K) := ∀ i, x i = 1 ∨ x i = -1

lemma Sign.int {x : Ω → K} (h : Sign x) : Integer 0 x := by
  intro i
  rcases h i with a|a
  · exact ⟨1,by simp [a],by simp⟩
  · exact ⟨-1,by simp [a],by simp⟩

lemma Sign.sq {x : Ω → K} (h : Sign x) : x*x = 1 := by
  funext i
  rcases h i with a|a <;> simp [a]

/-- Purchase of a reference folio for a sign signal. -/
theorem Game.folio [CharZero K] (G : Game K) [G.Live] (r : Resolution)
    {v : G.Signal} (hv : Sign v) :
    G.Get (r.p+1) (fun U => ∃ f : r.Folio K G.Ω, ∀ w ∈ U, f.Sound w v) := by
  refine (decompose G r (hv.int.mono (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          have q3 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
                                          have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q2 32) q3
                                          let q5 := Cash.Proof.pre r.p 1 Cash.Proof.eps
                                          have q6 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5) (Cash.Proof.leaf ⟨0, 32, 0⟩ Cash.Proof.eps)
                                          have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 r.p) q4 q6
                                          have q8 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.ge _ _ _ q7 (big r)
                                          have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsL ℝ q2 Cash.Proof.eps) rfl
                                          have q10 := Cash.Proof.hmul _ _ _ _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl) q9
                                          have q11 := @Cash.Proof.cLeaf ℝ q2 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 r.p) q11
                                          have q13 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                          have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q12 q13
                                          have q16 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨32, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                          have q18 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                          have q19 := Cash.Proof.both _ _ _ _ _ _ _ q18 q11 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                          have q21 := fun (q1 : ¬0 ≤ r.p) => have q15 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q14 (Cash.Proof.negLE _ _ _ q1) :);
                                            have q17 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q10 q15 q16 :); have q20 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q8 q17 q19 :); (Cash.Proof.hfalse q20 :)
                                          exact Classical.byContradiction q21)))).map ?_
  rintro U ⟨e,total,h⟩
  choose u hu g using fun i b => (e i).t.anchor b
  let f : r.Folio K G.Ω :=
    fun (i,b) => ⟨e i,b,⟨u i b,hu i b⟩,g i b⟩
  refine ⟨f, fun w hw => ⟨fun _ => h w hw _,fun n p => ?_⟩⟩
  have sum i : ∑ b, (f (i,b)).value w n p (f (i,b)).tile.x = w.tri n p (e i).x :=
    (h w hw i).fits.sum n p
  have sq : w.e v * w.e v = 1 := by rw [← map_mul,hv.sq,map_one]
  have tri : w.tri n p (fun _ => v) = (-2 : K) • p.e (w.e v) :=
    Stage.tri.sign n p (w.pos v) sq
  rw [Fintype.sum_prod_type]
  simp_rw [sum]
  rw [total w n p,tri,inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)]

end OAI.NumberTheory.RankCircuits.Sharp
