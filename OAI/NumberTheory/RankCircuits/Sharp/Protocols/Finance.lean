-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Trial
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Margin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

theorem refocus {I : Type} [Fintype I] (mail : α → A)
    (r s : I → α → B) {D : ℝ} {d : I → ℝ} (h : ∀ i, d i ≤ D)
    (e : ∀ i a b, mail a = mail b → s i a = s i b → r i a = r i b) :
    (Test.exact D mail + ∑ i, Test.exact (d i) (r i) : Exact α) ≤
      Test.exact D mail + ∑ i, Test.exact (d i) (s i) :=
  Test.add_le.mpr ⟨Test.fst_le,Test.sum_le.mpr fun i hi => Test.exact_le.mpr fun _ _ t =>
    e i _ _ (t.eq ((Test.exact_mono (h i)).trans Test.fst_le))
      (t.eq ((Test.le_sum (T := fun j => Test.exact (d j) (s j)) hi).trans Test.snd_le))⟩

namespace Plan
variable (p : Plan K)

def toll := p.C + 10
def readDepth (i) := p.toll - p.price i
def quote := if p.soft then p.t.q + p.eps else p.toll
def charge (extra) := 100 * p.C * p.eps + p.eps + extra

theorem depth_le (i) : p.readDepth i ≤ p.toll := by unfold readDepth; (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2
                                                                       have q5 := fun (q1 : ¬toll p - price p i ≤ toll p) => have q2 : (0 : ℝ) < (price p i) := ((And.left (@price_bound _ _ qi2 p i)) :);
                                                                         have q3 : ((toll p) : ℝ) < (toll p - price p i) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                                                                       exact Classical.byContradiction q5)
theorem safe (i) : p.price i ≤ p.toll := by unfold toll; (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          have q6 := fun (q1 : ¬price p i ≤ p.C + 10) => have q3 : ((price p i) : ℝ) ≤ p.C := ((And.right (@price_bound _ _ qi2 p i)) :);
                                                            have q4 : ((p.C + 10) : ℝ) < (price p i) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                                          exact Classical.byContradiction q6)

namespace Trial

variable {p} [Laws P] {ι : K →+* F} [Fintype N]
variable (s : p.Trial P ι N)


theorem shift (i a b) (m : s.msg a = s.msg b) :
    s.read i a = s.read i b ↔ s.rig.sensor i a = s.rig.sensor i b := by
  have e : s.center i a = s.center i b := by unfold center; rw [m]
  rw [s.add,Pi.add_apply,Pi.add_apply,e]
  exact add_right_inj _

theorem free (h : p.soft = true) :
    Encoder.Free s.rig.y (s.rig.test p.toll p.readDepth) s.rig.Y (p.toll - p.quote) := by
  rw [quote,if_pos h]
  intro γ z f c u b
  apply s.run.free h z f c u
  refine le_trans (Test.pull_mono ?_ f) b
  rw [Encoder.Design.sends,Test.add_pull,Test.sum_pull]
  simp_rw [Test.exact_pull]
  exact refocus s.msg s.read s.rig.sensor p.depth_le fun i a b m => (s.shift i a b m).mpr

variable [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K] (c : p.Comfortable P ι)
include c

theorem cold_estimate (h : p.soft = true) :
    p.t.eu K N * cold s.rig.y (s.rig.test p.toll p.readDepth) ≤
    p.toll * p.cap + ∑ i, p.readDepth i * p.limit i :=
  cold_cap (by unfold toll; (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _ _ _ _ _
                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                             have q6 := fun (q1 : ¬0 ≤ p.C + 10) => have q3 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q4 : ((p.C + 10) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                             exact Classical.byContradiction q6)) (fun i => sub_nonneg.mpr (p.safe i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            rename_i qi1 qi2 _ qi3 qi4 _ _
                                                                                                            let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                            have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                                              (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
                                                                                                              (@Wing.eu_pos p.t _ _ qi2 _ _ qi4)
                                                                                                            have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu p.t K N)) q5
                                                                                                            have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps))
                                                                                                            have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                                                            have q11 := fun (q1 : ¬0 ≤ Wing.eu p.t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q8
                                                                                                              (Cash.Proof.negLE _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 1 q4
                                                                                                              (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                                                            exact Classical.byContradiction q11))
    s.mail (fun i => c.cap (s.soft h i) (s.marked i))
    (refocus s.msg s.rig.sensor s.read p.depth_le fun i a b m => (s.shift i a b m).mp)

variable {extra : ℝ} (m : p.Margin P ι extra)

def bid : Bid s.rig (p.t.eu K N) (p.t.hu N) p.quote p.toll p.spread (10*p.eps)
    (p.charge extra) where
  M := p.cap
  v := p.limit
  θ := p.θ
  p := p.price
  r := m.r
  units := ⟨by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 _ qi3 qi4 _ _
                let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                  (@Cash.Proof.azr ℝ _ _)) (@Wing.eu_pos p.t _ _ qi2 _ _ qi4)
                have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.eu p.t K N)) q5
                have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.eu p.t K N) 1 Cash.Proof.eps))
                have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                have q11 := fun (q1 : ¬0 < Wing.eu p.t K N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 5 q4
                  (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                exact Classical.byContradiction q11), by (set_option backward.isDefEq.respectTransparency false in
                                                          rename_i qi1 qi2 _ qi3 qi4 _ _
                                                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Wing.hu_pos p.t _ _ qi4)
                                                          have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.hu p.t N)) q5
                                                          have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.hu p.t N) 1 Cash.Proof.eps))
                                                          have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                          have q11 := fun (q1 : ¬0 < Wing.hu p.t N) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :); have q10 := (Cash.L.intersect _ 1 6
                                                            (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                          exact Classical.byContradiction q11), by unfold toll; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                 rename_i qi1 qi2 _ _ _ _ _
                                                                                                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                                                 have q6 := fun (q1 : ¬0 ≤ p.C + 10) => have q3 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :);
                                                                                                                   have q4 : ((p.C + 10) : ℝ) < 0 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + q4 : (0 : ℝ) < 0) :)
                                                                                                                 exact Classical.byContradiction q6), by
                                                                                                   unfold spread; (set_option backward.isDefEq.respectTransparency false in
                                                                                                                   rename_i qi1 qi2 _ _ _ _ _
                                                                                                                   have q6 := fun (q1 : ¬0 ≤ θ p + eps p) => have q2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
                                                                                                                     have q3 : ((θ p + eps p) : ℝ) < 0 := ((not_le.mp q1) :); have q4 : (0 : ℝ) < (θ p) := ((@θ_pos _ _ qi2 p) :);
                                                                                                                     (lt_irrefl _ (by linear_combination q2 + q3 + q4 : (0 : ℝ) < 0) :)
                                                                                                                   exact Classical.byContradiction q6)⟩
  postage := p.postage_units
  spread := by unfold spread; (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 qi2 _ _ _ _ _
                               have q5 := fun (q1 : ¬θ p ≤ θ p + eps p) => have q2 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :); have q3 : ((θ p + eps p) : ℝ) < (θ p) := ((not_le.mp q1) :);
                                 (lt_irrefl _ (by linear_combination q2 + q3 : (0 : ℝ) < 0) :)
                               exact Classical.byContradiction q5)
  prices := p.safe
  mail := s.mail
  sensors i _ _ f h := c.cap ((s.noise i).comp f).fits (s.gone i h)
  entropy := s.entropy
  liquid := by
    apply s.liquid.trans
    have b := m.cost
    rw [Finset.sum_sub_distrib] at b
    rw [charge,Finset.sum_add_distrib,Finset.sum_add_distrib]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ _ _
     let q2 := ∑ x, price p x * limit p x
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q6 := fun (q1 : ¬θ p * cap p + (∑ x, refCost p x + q2) + 100 * p.C * eps p ≤ θ p * cap p + (∑ x, m.r x + q2) + (100 * p.C * eps p + eps p + extra)) =>
       have q4 : ((θ p * cap p + (∑ x, m.r x + q2) + (100 * p.C * eps p + eps p + extra)) : ℝ) < (θ p * cap p + (∑ x, refCost p x + q2) + 100 * p.C * eps p) := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination b + q4 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q6)
  free := by
    by_cases h : p.soft = true
    · refine .inr ⟨?_,s.free h,s.cold_estimate c h⟩
      rw [quote,if_pos h,toll]
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _ _ _ _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q10 := fun (q1 : ¬Wing.q p.t + eps p ≤ p.C + 10) => have q3 : ((eps p) : ℝ) ≤ 1 := ((And.right (@eps_pos _ _ qi2 p)) :); have q5 : ((Wing.p p.t) : ℝ) ≤ 2 := ((And.left (And.right (Protocols.price p.t))) :);
         have q6 : ((p.C + 10) : ℝ) < (Wing.q p.t + eps p) := ((not_le.mp q1) :); have q7 : (1 : ℝ) ≤ p.C := ((@abs _ _ qi2 p) :); have q8 : ((Wing.q p.t) : ℝ) ≤ (Wing.p p.t) := ((And.right (Protocols.rate p.t)) :);
         (lt_irrefl _ (by linear_combination q3 + q5 + q6 + q7 + q8 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q10)
    · exact .inl (if_neg h)

theorem settled : (s.bid c m).Settled := by
  intro i γ f t h
  have n := (s.noise i).comp f
  have tag := s.gone i h
  exact m.withdraw i tag n (c.cap n.fits tag) t.reveal

end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
