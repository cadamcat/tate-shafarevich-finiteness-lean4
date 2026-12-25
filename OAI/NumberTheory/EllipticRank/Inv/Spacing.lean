-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Scale
public import OAI.NumberTheory.EllipticRank.Inv.Grains

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Scale
open Grains

variable (s : Scale)

/-- Primary internal working scale: e.g. trade rounding, route workload, execution radii. -/
def T : ℕ := s.M ^ s.J

/-- Room for one stabilization layer. -/
def F : ℕ := s.T ^ s.J

/-- Room for `J` layers. -/
def R : ℕ := s.F ^ s.J

theorem H_eq : s.H = (s.R : ℝ)^s.J := by
  simp [H,R,F,T, ← pow_mul, show s.J^4 = s.J*s.J*s.J*s.J by simp [pow_succ]]

theorem grain0 : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64)] := by
  simp only [Grain,Gaps,pow_one]
  exact ⟨Nat.cast_le.mpr s.large,Nat.cast_le.mpr s.J_le,s.l_le,s.L_le,s.G_le,trivial⟩

/-- Scale chain used by `pay`. -/
theorem grain : Grain 1000000 [(s.J,1),(s.l,1),(s.L,32),(s.G,32),(s.M,64),
    (s.T,1000000),(s.F,1000000),(s.R,1000000),(s.H,1000000)] := by
  have h := s.grain0
  simp only [Grain,Gaps] at h ⊢
  obtain ⟨a,b,c,d,e,_⟩ := h
  have mup {x : ℕ} (hx : 1 ≤ x) : (x : ℝ)^1000000 ≤ ((x ^ s.J : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hx) s.large
  have m : 1 ≤ s.M := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := Proof.lower _ _ _ (Proof.b_one 1000000 rfl) (@Proof.head _ _ 1 _ (@Proof.unpack 1000000 _ (@grain0 s)))
                          have q3 := Proof.head _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain0 s)))
                          have q4 := Proof.tail _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain0 s)))
                          have q5 := Proof.lower _ _ _ (Proof.lower _ _ _ q2 q3) (Proof.head _ _ _ _ q4)
                          have q6 := Proof.lower _ _ _ q5 (@Proof.head _ _ 32 _ (@Proof.tail _ _ 32 _ q4))
                          have q7 := Proof.head _ _ _ _ (@Proof.tail _ _ 32 _ (@Proof.tail _ _ 32 _ q4))
                          have q8 := Proof.pre_pos _ 1 _ (Proof.lower _ _ _ q6 q7) Proof.eps_pos
                          let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q10 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Nat.cast s.M)
                          have q11 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ q10 (@RankCircuits.Cash.Proof.normOne ℝ q9) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                          have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q14 := @RankCircuits.Cash.Proof.azl ℝ q9 RankCircuits.Cash.Proof.z
                          have q15 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q12 q13 q14
                          have q16 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast s.M) RankCircuits.Cash.Proof.eps) _ _ q11 q15
                          have q17 := @RankCircuits.Cash.Proof.azl ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps))
                          have q18 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q9 1) q16 (RankCircuits.Cash.Proof.right0 _ _ _ _ _ q12 q17)
                          have q20 := @RankCircuits.Cash.Proof.epsR ℝ q9 (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps)
                          have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q20 rfl
                          have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q25 := fun (q1 : ¬1 ≤ s.M) => have q19 := (@RankCircuits.Cash.Proof.sendGap ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) s.M 1 rfl (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q22 := (Proof.reduce _ _ _ _
                            (Proof.pos (⟨1, 0, 0⟩) _ q8 rfl) (RankCircuits.Cash.Proof.certify _ _ _ _ q18 q19) q21 :); have q24 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q22 (Proof.pos (⟨1, 0, 0⟩) _ Proof.eps_pos rfl) q23 :);
                            (RankCircuits.Cash.Proof.hfalse q24 :)
                          exact Classical.byContradiction q25)
  have t : 1 ≤ s.T := one_le_pow₀ m
  have f : 1 ≤ s.F := one_le_pow₀ t

  refine ⟨a,b,c,d,e,mup m,mup t,mup f,?_,trivial⟩
  simpa [H_eq] using mup (show 1 ≤ s.R from one_le_pow₀ f)

theorem H_pos : 0 < s.H := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := Proof.lower _ _ _ (Proof.b_one 1000000 rfl) (@Proof.head _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q3 := Proof.head _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q4 := Proof.tail _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q5 := Proof.lower _ _ _ (Proof.lower _ _ _ q2 q3) (Proof.head _ _ _ _ q4)
                               have q6 := Proof.lower _ _ _ q5 (@Proof.head _ _ 32 _ (@Proof.tail _ _ 32 _ q4))
                               have q7 := Proof.lower _ _ _ q6 (@Proof.head _ _ 64 _ (@Proof.tail _ _ 32 _ (@Proof.tail _ _ 32 _ q4)))
                               have q8 := Proof.head _ _ _ _ (@Proof.tail _ _ 64 _ (@Proof.tail _ _ 32 _ (@Proof.tail _ _ 32 _ q4)))
                               have q9 := Proof.tail _ _ _ _ (@Proof.tail _ _ 64 _ (@Proof.tail _ _ 32 _ (@Proof.tail _ _ 32 _ q4)))
                               have q10 := Proof.lower _ _ _ (Proof.lower _ _ _ q7 q8) (Proof.head _ _ _ _ q9)
                               have q11 := Proof.head _ _ _ _ (@Proof.tail _ _ 1000000 _ q9)
                               have q12 := Proof.tail _ _ _ _ (@Proof.tail _ _ 1000000 _ q9)
                               have q13 := Proof.lower _ _ _ (Proof.lower _ _ _ q10 q11) (Proof.head _ _ _ _ q12)
                               have q14 := Proof.pos (⟨1, 0, 0⟩) _ (Proof.pre_pos _ 1 _ q13 Proof.eps_pos) rfl
                               let q15 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 (RankCircuits.Cash.Proof.pre (H s) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q15 (H s)) q16
                               have q18 := @RankCircuits.Cash.Proof.azl ℝ q15 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (H s) 1 RankCircuits.Cash.Proof.eps))
                               have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q15) q17 q18
                               have q21 := @RankCircuits.Cash.Proof.epsR ℝ q15 (RankCircuits.Cash.Proof.pre (H s) 1 RankCircuits.Cash.Proof.eps)
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q21 rfl
                               have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q15 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q25 := fun (q1 : ¬0 < H s) => have q20 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q19 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q24 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Proof.reduce _ _ _ _ q14 q20 q22) (Proof.pos (⟨1, 0, 0⟩) _ Proof.eps_pos rfl) q23 :); (RankCircuits.Cash.Proof.hfalse q24 :)
                               exact Classical.byContradiction q25)
theorem M_pos : 0 < s.M := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := Proof.lower _ _ _ (Proof.b_one 1000000 rfl) (@Proof.head _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q3 := Proof.head _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q4 := Proof.tail _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q5 := Proof.lower _ _ _ (Proof.lower _ _ _ q2 q3) (Proof.head _ _ _ _ q4)
                               have q6 := Proof.lower _ _ _ q5 (@Proof.head _ _ 32 _ (@Proof.tail _ _ 32 _ q4))
                               have q7 := Proof.lower _ _ _ q6 (@Proof.head _ _ 64 _ (@Proof.tail _ _ 32 _ (@Proof.tail _ _ 32 _ q4)))
                               have q8 := Proof.pos (⟨1, 0, 0⟩) _ (Proof.pre_pos _ 1 _ q7 Proof.eps_pos) rfl
                               let q9 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q11 := @RankCircuits.Cash.Proof.normAtom ℝ q9 (Nat.cast s.M)
                               have q12 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q13 := @RankCircuits.Cash.Proof.azl ℝ q9 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps))
                               have q14 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q9) (RankCircuits.Cash.Proof.normNeg _ _ _ q11 q12) q13
                               have q15 := @RankCircuits.Cash.Proof.epsR ℝ q9 (RankCircuits.Cash.Proof.pre (Nat.cast s.M) 1 RankCircuits.Cash.Proof.eps)
                               have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q15 rfl
                               have q18 := @RankCircuits.Cash.Proof.cLeaf ℝ q9 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q20 := fun (q1 : ¬0 < s.M) => have q10 := (@RankCircuits.Cash.Proof.sendCmp ℝ q9 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge s.M 0 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q17 := (Proof.reduce _ _ _ _ q8 (RankCircuits.Cash.Proof.certify _ _ _ _ q14 q10) q16 :); have q19 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q17 (Proof.pos (⟨1, 0, 0⟩) _ Proof.eps_pos rfl) q18 :);
                                 (RankCircuits.Cash.Proof.hfalse q19 :)
                               exact Classical.byContradiction q20)
theorem L_pos : 0 < s.L := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := Proof.lower _ _ _ (Proof.b_one 1000000 rfl) (@Proof.head _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q3 := Proof.head _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q4 := Proof.tail _ _ _ _ (@Proof.tail _ _ 1 _ (@Proof.unpack 1000000 _ (@grain s)))
                               have q5 := Proof.lower _ _ _ (Proof.lower _ _ _ q2 q3) (Proof.head _ _ _ _ q4)
                               have q6 := Proof.pos (⟨1, 0, 0⟩) _ (Proof.pre_pos _ 1 _ q5 Proof.eps_pos) rfl
                               let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 (RankCircuits.Cash.Proof.pre s.L 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 s.L) q8
                               have q10 := @RankCircuits.Cash.Proof.azl ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s.L 1 RankCircuits.Cash.Proof.eps))
                               have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q9 q10
                               have q13 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre s.L 1 RankCircuits.Cash.Proof.eps)
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q13 rfl
                               have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q17 := fun (q1 : ¬0 < s.L) => have q12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q16 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (Proof.reduce _ _ _ _ q6 q12 q14) (Proof.pos (⟨1, 0, 0⟩) _ Proof.eps_pos rfl) q15 :); (RankCircuits.Cash.Proof.hfalse q16 :)
                               exact Classical.byContradiction q17)
theorem B_pos : 0 < s.B := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q4 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q3
                               have q5 := @RankCircuits.Cash.Proof.ajs ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre s.B 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                 ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q6 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s.B) q4 q5
                               have q7 := @RankCircuits.Cash.Proof.certify _ q2 RankCircuits.Cash.Proof.Kind.ge _ _ _ q6 (B_ge s)
                               have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre s.B 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q9 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 s.B) q8
                               have q10 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre s.B 1 RankCircuits.Cash.Proof.eps))
                               have q11 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q9 q10
                               have q13 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q15 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q17 := fun (q1 : ¬0 < s.B) => have q12 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q11 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q14 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q7 q12 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q8 q13) :); have q16 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q14
                                 (Proof.pos (⟨1, 0, 0⟩) _ Proof.eps_pos rfl) q15 :); (RankCircuits.Cash.Proof.hfalse q16 :)
                               exact Classical.byContradiction q17)

end OAI.NumberTheory.EllipticRank.Inv.Scale
