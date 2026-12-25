-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.MCash
public import OAI.NumberTheory.EllipticRank.Geo.Envelope

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

/-- Parameters for the finite Geo construction: primary size `n` (also
`Stage.N` in the reals), auxiliary `L` much larger, and number `half` of
phase positions. At instantiation `n` corresponds to `Geo.N0` (not `Geo.n`). -/
structure Stage where
  n : ℕ
  L : ℝ
  half : ℕ
  lower : 2^40 ≤ (n : ℝ)
  dyadic : ∃ i : ℕ, n = 2^i
  gap : (((n : ℝ)^500)^10000) ≤ L
  compact : L ≤ Real.exp n
  half_pos : 1 ≤ (half : ℝ)
  half_le : (half : ℝ) ≤ L

namespace Stage

variable (p : Stage)

def e : Housing.Env := envelope p.n p.L

def A : ℕ := p.n ^ 500
def w : ℕ := p.n ^ 100
def marker : ℕ := p.n ^ 120
def spec : ℕ := p.n ^ 140
def cat : ℕ := p.n ^ 90

/-- Cast alias. -/
def N : ℝ := p.n


theorem cast_N : p.N = (p.n : ℝ) := rfl

theorem cast_d : (p.e.d : ℝ) = p.N ^ 200 := Nat.cast_pow _ _

theorem cast_A : (p.A : ℝ) = p.N ^ 500 := Nat.cast_pow _ _

theorem cast_w : (p.w : ℝ) = p.N ^ 100 := Nat.cast_pow _ _

theorem cast_marker : (p.marker : ℝ) = p.N ^ 120 := Nat.cast_pow _ _

theorem cast_spec : (p.spec : ℝ) = p.N ^ 140 := Nat.cast_pow _ _

theorem cast_cat : (p.cat : ℝ) = p.N ^ 90 := Nat.cast_pow _ _

theorem gap_A : (p.A : ℝ)^10000 ≤ p.L := by rw [cast_A]; exact p.gap


theorem N_pos : 0 < p.N := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               let q3 := RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps
                               have q4 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                               have q6 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                               have q7 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q7 rfl
                               have q9 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                               have q10 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                 (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                 (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q6 q6 q8 q9
                               have q11 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q12 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                               have q13 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q7 rfl
                               have q15 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                               have q16 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q10 q11 q12 q13 q14 q15
                               have q17 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                               have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q7 rfl
                               have q19 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                               have q20 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q16 q16 q17 q17 q18 q19
                               have q21 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q7 rfl
                               have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                               have q24 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q20 q20 q21 q21 q22 q23
                               have q25 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q7 rfl
                               have q27 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                               have q28 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q24 q24 q25 q25 q26 q27
                               have q29 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q7 rfl
                               have q31 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                               have q32 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q29 q30 (RankCircuits.Cash.L.packD _ _ q31)
                               have q33 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                               have q34 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                               have q35 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                               have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q7 rfl
                               have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q35 q36
                               have q38 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q8) (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q14
                               have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q18
                               have q40 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q39 q22
                               have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q26
                               have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                               have q43 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q34 (RankCircuits.Cash.Proof.normNeg _ _ _ q41 q42) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q44 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q43 (lower p)
                               have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                               have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q47 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q48 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q45 q46 q47
                               have q49 := RankCircuits.Cash.L.negD _ _ 5 q48 (RankCircuits.Cash.L.packD _ _ q44)
                               have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q7 rfl
                               have q51 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps)
                               have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) q51 rfl
                               have q53 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q50 q52 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q54 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q33 q53 q49
                               have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q56 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                               have q57 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q55 q56 q47
                               have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q7 rfl
                               have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                               have q60 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q58 q59 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q61 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q29 q60 (RankCircuits.Cash.L.negD _ _ _ q57 q54)
                               have q62 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨40, 0, 0⟩) rfl
                               have q63 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                               have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) q63 rfl
                               have q65 := @RankCircuits.Cash.Proof.epsR ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                 (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)
                               have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) q65 (@Eq.refl Bool true)
                               have q67 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                               have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q64 q66 q67
                               have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                 (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 39⟩) (⟨1, 0, 39⟩) rfl
                               have q71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q69 q70 q47
                               have q72 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 39⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                               have q73 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q62 q68 (RankCircuits.Cash.L.negD _ _ _ q71 q72)
                               have q75 := fun (q5 : RankCircuits.Cash.L.D (K := ℝ) (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (RankCircuits.Cash.Proof.pre (Nat.cast p.n)
                                 (nat_lit 1) RankCircuits.Cash.Proof.eps)) (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) q28 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _
                                 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                 (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q5 q32 q61 q73 rfl
                               have q76 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q78 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q77
                               have q79 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                               have q80 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q78 q79
                               have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q34 q78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (cast_N p)
                               have q84 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))
                               have q85 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))
                               have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q87 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                 (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps))
                               have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                 (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q90 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q88 q89 q47
                               have q91 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨1, 0, 0⟩ q3)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                 (RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps))) 1 RankCircuits.Cash.Proof.eps)))
                               have q93 := fun (q1 : ¬0 < N p) => have q81 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q80 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q82 := (RankCircuits.Cash.L.negD _ _ 5 q76 (RankCircuits.Cash.L.packD _ _ q81) :);
                                 (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q84 q4 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q76 q85) (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q86 q87) _ 6 4 7 (RankCircuits.Cash.L.refute _ _ q75) q82
                                    (RankCircuits.Cash.L.packD _ _ q83) (RankCircuits.Cash.L.negD _ _ _ q90 q91) (@Eq.refl Bool true) :)
                               exact Classical.byContradiction q93)
theorem L_pos : 0 < p.L := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               let q4 : ℝ := Nat.cast (A p)
                               have q5 := RankCircuits.Cash.Proof.preB q4 _ _ _ 5000 5000 q3
                               have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                               have q8 := RankCircuits.Cash.Proof.preB q4 _ _ _ 2500 2500 q3
                               have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                               have q11 := RankCircuits.Cash.Proof.preB q4 _ _ _ 1250 1250 q3
                               have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 625 625 q3) rfl
                               have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 624 1 q3) rfl
                               have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 312 312 q3) rfl
                               have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 156 156 q3) rfl
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 78 78 q3) rfl
                               have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 39 39 q3) rfl
                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 38 1 q3) rfl
                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 19 19 q3) rfl
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 18 1 q3) rfl
                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 9 9 q3) rfl
                               have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 8 1 q3) rfl
                               have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 4 4 q3) rfl
                               have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 2 q3) rfl
                               have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                               let q42 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                               let q43 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q42
                               let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 500 RankCircuits.Cash.Proof.eps)
                               have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                               have q46 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q43
                               have q48 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 250 250 q3
                               have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                               have q51 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 125 125 q3
                               have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q51 rfl
                               have q54 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 124 1 q3
                               have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                               have q57 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 62 62 q3
                               have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q57 rfl
                               have q60 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 31 31 q3
                               have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                               have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 1 q3) rfl
                               have q65 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q3
                               have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q65 rfl
                               have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q3) rfl
                               have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q3) rfl
                               have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q3) rfl
                               have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q3) rfl
                               have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q3) rfl
                               have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q3) rfl
                               let q80 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                               have q81 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q80
                               let q83 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                               let q84 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                               have q85 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q84
                               have q86 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q87 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                               have q88 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                               have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                               have q90 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                               have q91 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                               have q92 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                               have q93 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                               have q94 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q86 q86 q88 q88 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q86 q86 q88 q88 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q91 q91 q92 q93
                               have q95 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q94 q86 q87 q88 q89 q90
                               have q96 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                               have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                               have q98 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                               have q99 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q95 q95 q96 q96 q97 q98
                               have q100 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                               have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                               have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                               have q103 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q99 q99 q100 q100 q101 q102
                               have q104 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                               have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                               have q106 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                               have q107 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q103 q103 q104 q104 q105 q106
                               have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                               have q109 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q84 (RankCircuits.Cash.Proof.leaf
                                 ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q84 q108 (@RankCircuits.Cash.Proof.azl ℝ q2 q84)
                               have q110 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                               have q111 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                               have q112 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                               have q113 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q110 q111 (RankCircuits.Cash.L.packD _ _ q112)
                               have q114 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                               have q115 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                               have q116 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                               have q117 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                               have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q116 q117
                               have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q92
                               have q120 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q89
                               have q121 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q120 q97
                               have q122 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q121 q101
                               have q123 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q122 q105
                               have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                               have q125 := @RankCircuits.Cash.Proof.ajs ℝ q2 q84 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q126 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q115 (RankCircuits.Cash.Proof.normNeg _ _ _ q123 q124) q125
                               have q127 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q126 (lower p)
                               have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q129 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q108 q128 q129
                               have q131 := RankCircuits.Cash.L.negD _ _ 5 q130 (RankCircuits.Cash.L.packD _ _ q127)
                               have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                               have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q83) rfl
                               have q134 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q135 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q114 q134 q131
                               have q136 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q137 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q83 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                               have q138 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q136 q137 q129
                               have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                               have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q83) rfl
                               have q141 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q84
                               have q142 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141
                               have q143 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q110 q142 (RankCircuits.Cash.L.negD _ _ _ q138 q135)
                               have q144 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                               let q145 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q84) 1 RankCircuits.Cash.Proof.eps)
                               have q146 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q144 (@RankCircuits.Cash.Proof.azr ℝ q2 q145)
                               have q147 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                               have q149 := fun (q82 : RankCircuits.Cash.L.D q84 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q85 q107 q109 q146 _ _ _ _ q82 q113 q143 q147 (@Eq.refl Bool true)
                               have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q151 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q150
                               have q152 := @RankCircuits.Cash.Proof.ajs ℝ q2 q84 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
                               have q153 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q115 q151 q152
                               have q154 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q153 (cast_N p)
                               have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q156 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q155 q128 q129
                               have q157 := RankCircuits.Cash.L.negD _ _ 4 q156 (RankCircuits.Cash.L.packD _ _ q154)
                               have q158 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q150 q158 q129
                               have q160 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.azl ℝ q2 q84)
                               let q161 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q80) 1 RankCircuits.Cash.Proof.eps
                               have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q163 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.azr ℝ q2 q145)
                               have q164 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q145 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161))
                               have q166 := fun (q79 : RankCircuits.Cash.L.D q80 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q85 q81 q160 q163 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q149) q79
                                 (RankCircuits.Cash.L.negD _ _ 4 q159 q157) q164 (@Eq.refl Bool true)
                               have q168 := fun (q77 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q78 _ _ _ (RankCircuits.Cash.L.refute _ _ q166) (RankCircuits.Cash.L.refute _ _ q166) q77 rfl
                               have q170 := fun (q75 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q76 _ _ _ (RankCircuits.Cash.L.refute _ _ q168) (RankCircuits.Cash.L.refute _ _ q166) q75 rfl
                               have q172 := fun (q73 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q170) (RankCircuits.Cash.L.refute _ _ q170) q73 rfl
                               have q174 := fun (q71 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q72 _ _ _ (RankCircuits.Cash.L.refute _ _ q172) (RankCircuits.Cash.L.refute _ _ q166) q71 rfl
                               have q176 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q174) (RankCircuits.Cash.L.refute _ _ q174) q69 rfl
                               have q178 := fun (q67 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q176) (RankCircuits.Cash.L.refute _ _ q166) q67 rfl
                               have q180 := fun (q64 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q66 _ _ _ (RankCircuits.Cash.L.refute _ _ q178) (RankCircuits.Cash.L.refute _ _ q178) q64 rfl
                               have q182 := fun (q62 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q63 _ _ _ (RankCircuits.Cash.L.refute _ _ q180) (RankCircuits.Cash.L.refute _ _ q166) q62 rfl
                               have q184 := fun (q59 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q61 _ _ _ (RankCircuits.Cash.L.refute _ _ q182) (RankCircuits.Cash.L.refute _ _ q182) q59 rfl
                               have q186 := fun (q56 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ _ _ (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q184) q56 rfl
                               have q188 := fun (q53 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q55 _ _ _ (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.refute _ _ q166) q53 rfl
                               have q190 := fun (q50 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q50 rfl
                               have q192 := fun (q47 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _ (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q47 rfl
                               have q193 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p))
                               have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q78
                               have q195 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q194 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q76
                               have q196 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q195 q74
                               have q197 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q196 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q72
                               have q198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q197 q70
                               have q199 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q198 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q68
                               have q200 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q199 q66
                               have q201 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q200 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q63
                               have q202 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q201 q61
                               have q203 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q202 q58
                               have q204 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q203 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q55
                               have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q52
                               have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q49
                               have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q208 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q207
                               have q209 := @RankCircuits.Cash.Proof.aj ℝ q2 q44 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q42)
                               have q210 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q206 q208 q209
                               have q211 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q210 (cast_A p)
                               have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q213 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.azr ℝ q2 q44)
                               let q214 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q43) 1 RankCircuits.Cash.Proof.eps
                               have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q216 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                               have q217 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216)
                               have q218 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q215 q217
                               have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q220 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q221 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q216) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q214)
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q216) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q220 q129
                               have q222 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q214) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q216))
                               have q224 := fun (q41 : RankCircuits.Cash.L.D q43 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q45 q46 q213 q218 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q192) q41
                                 (RankCircuits.Cash.L.packD _ _ q211) (RankCircuits.Cash.L.negD _ _ _ q221 q222) (@Eq.refl Bool true)
                               have q226 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q40 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q224) (RankCircuits.Cash.L.refute _ _ q224) q39 rfl
                               have q228 := fun (q37 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 4 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q226) (RankCircuits.Cash.L.refute _ _ q226) q37 rfl
                               have q230 := fun (q35 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 8 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q228) (RankCircuits.Cash.L.refute _ _ q228) q35 rfl
                               have q232 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 9 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q230) (RankCircuits.Cash.L.refute _ _ q224) q33 rfl
                               have q234 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 18 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q232) (RankCircuits.Cash.L.refute _ _ q232) q31 rfl
                               have q236 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 19 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q234) (RankCircuits.Cash.L.refute _ _ q224) q29 rfl
                               have q238 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 38 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q236) (RankCircuits.Cash.L.refute _ _ q236) q27 rfl
                               have q240 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 39 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q238) (RankCircuits.Cash.L.refute _ _ q224) q25 rfl
                               have q242 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 78 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q240) q23 rfl
                               have q244 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 156 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q242) (RankCircuits.Cash.L.refute _ _ q242) q21 rfl
                               have q246 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 312 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q244) (RankCircuits.Cash.L.refute _ _ q244) q19 rfl
                               have q248 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 624 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q246) (RankCircuits.Cash.L.refute _ _ q246) q17 rfl
                               have q250 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 625 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _ (RankCircuits.Cash.L.refute _ _ q248) (RankCircuits.Cash.L.refute _ _ q224) q15 rfl
                               have q252 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 1250 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q250) (RankCircuits.Cash.L.refute _ _ q250) q13 rfl
                               have q254 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2500 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _ (RankCircuits.Cash.L.refute _ _ q252) (RankCircuits.Cash.L.refute _ _ q252) q10 rfl
                               have q256 := fun (q7 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 5000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _
                                 (RankCircuits.Cash.L.refute _ _ q254) (RankCircuits.Cash.L.refute _ _ q254) q7 rfl
                               let q258 := RankCircuits.Cash.Proof.pre q4 10000 RankCircuits.Cash.Proof.eps
                               let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q258
                               have q260 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q259
                               let q261 := RankCircuits.Cash.Proof.pre p.L 1 RankCircuits.Cash.Proof.eps
                               have q262 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261)
                               have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q261 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q264 := @RankCircuits.Cash.Proof.left1 ℝ _ q259 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261) RankCircuits.Cash.Proof.z q259 q263
                                 (@RankCircuits.Cash.Proof.azr ℝ q2 q259)
                               have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q261 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q266 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 p.L) q265
                               have q267 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q261)
                               have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q266 q267
                               have q271 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 2 _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 q43 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 q43
                                 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4)) q40) q38) q36
                               have q272 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q34
                               have q273 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q272 q32
                               have q274 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q273 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q30
                               have q275 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q274 q28
                               have q276 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q275 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q26
                               have q277 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q276 q24
                               have q278 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q277 q22
                               have q279 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q278 q20
                               have q280 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q279 q18
                               have q281 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q280 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q16
                               have q282 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q281 q14
                               have q283 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q282 q12
                               have q284 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q283 q9
                               have q285 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q284 q6
                               have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q287 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 p.L) (RankCircuits.Cash.Proof.normNeg _ _ _ q285 q286) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                               have q288 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q287 (gap_A p)
                               have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q265 q129
                               have q291 := RankCircuits.Cash.L.negD _ _ 5 q290 (RankCircuits.Cash.L.packD _ _ q288)
                               let q292 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q261)) 1 RankCircuits.Cash.Proof.eps
                               have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q292 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q294 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q259) 1 RankCircuits.Cash.Proof.eps
                               have q295 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294)
                               have q296 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q293 q295
                               have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q292 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q298 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q299 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q292)
                                 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q294) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q297 q298 q129
                               have q300 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q294))
                               have q303 := RankCircuits.Cash.L.packD _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ q259 q6)
                               have q306 := fun (q1 : ¬0 < p.L) => have q269 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q270 := (RankCircuits.Cash.L.negD _ _ 5 q263 (RankCircuits.Cash.L.packD _ _ q269) :); have q302 := (fun (q257 : RankCircuits.Cash.L.D q259 1) =>
                                 RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q260 q262 q264 q296 _ 6 6 7 q257 q270 q291 (RankCircuits.Cash.L.negD _ _ _ q299 q300) (@Eq.refl Bool true) :);
                                 have q304 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q302) q303 :);
                                 (RankCircuits.Cash.L.Product.conflict _ _ _ q6 _ _ _ (RankCircuits.Cash.L.refute _ _ q256) (RankCircuits.Cash.L.refute _ _ q256) q304 rfl :)
                               exact Classical.byContradiction q306)
theorem A_pos : 0 < p.A := by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                               have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                               have q4 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 250 250 q3
                               have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                               have q7 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 125 125 q3
                               have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                               have q10 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 124 1 q3
                               have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                               have q13 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 62 62 q3
                               have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                               have q16 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 31 31 q3
                               have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                               have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 1 q3) rfl
                               have q21 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q3
                               have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                               have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q3) rfl
                               have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q3) rfl
                               have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q3) rfl
                               have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q3) rfl
                               have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q3) rfl
                               have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q3) rfl
                               let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                               have q37 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q36
                               let q39 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                               let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                               have q41 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q40
                               have q42 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q43 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                               have q44 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                               have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                               have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                               have q47 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                               have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                               have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                               have q50 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q42 q42 q44 q44 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q42 q42 q44 q44 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                 (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q47 q47 q48 q49
                               have q51 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q42 q43 q44 q45 q46
                               have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                               have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                               have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                               have q55 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q52 q52 q53 q54
                               have q56 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                               have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                               have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                               have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q55 q55 q56 q56 q57 q58
                               have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                               have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                               have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                               have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                               have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                               have q65 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q40 (RankCircuits.Cash.Proof.leaf
                                 ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q40 q64 (@RankCircuits.Cash.Proof.azl ℝ q2 q40)
                               have q66 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                               have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                               have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                               have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q66 q67 (RankCircuits.Cash.L.packD _ _ q68)
                               have q70 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                               have q71 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                               have q72 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                               have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                               have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
                               have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q48
                               have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q45
                               have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q53
                               have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q57
                               have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q61
                               have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                               have q81 := @RankCircuits.Cash.Proof.ajs ℝ q2 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                               have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) q81
                               have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 (lower p)
                               have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q85 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                               have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q84 q85
                               have q87 := RankCircuits.Cash.L.negD _ _ 5 q86 (RankCircuits.Cash.L.packD _ _ q83)
                               have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                               have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q39) rfl
                               have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                               have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q70 q90 q87
                               have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                               have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q93 q85
                               have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                               have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q39) rfl
                               have q97 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q40
                               have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97
                               have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q66 q98 (RankCircuits.Cash.L.negD _ _ _ q94 q91)
                               have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                               let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q40) 1 RankCircuits.Cash.Proof.eps)
                               have q102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.azr ℝ q2 q101)
                               have q103 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                 ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                               have q105 := fun (q38 : RankCircuits.Cash.L.D q40 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q41 q63 q65 q102 _ _ _ _ q38 q69 q99 q103 (@Eq.refl Bool true)
                               have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q107 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q106
                               have q108 := @RankCircuits.Cash.Proof.aj ℝ q2 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
                               have q109 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 q107 q108
                               have q110 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q109 (cast_N p)
                               have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q112 := @RankCircuits.Cash.Proof.left1 ℝ _ q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)) q36 RankCircuits.Cash.Proof.z q40 q111
                                 (@RankCircuits.Cash.Proof.azr ℝ q2 q40)
                               let q113 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
                               have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azr ℝ q2 q101)
                               have q116 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113))
                               have q118 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q41 q37 q112 q115 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q105) q35
                                 (RankCircuits.Cash.L.packD _ _ q110) q116 (@Eq.refl Bool true)
                               have q120 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q33 rfl
                               have q122 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q118) q31 rfl
                               have q124 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q29 rfl
                               have q126 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q118) q27 rfl
                               have q128 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q25 rfl
                               have q130 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q118) q23 rfl
                               have q132 := fun (q20 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q20 rfl
                               have q134 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q118) q18 rfl
                               have q136 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q15 rfl
                               have q138 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q12 rfl
                               have q140 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q118) q9 rfl
                               have q142 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                 RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q6 rfl
                               let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 500 RankCircuits.Cash.Proof.eps)
                               have q145 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q144
                               have q146 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q85) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (A p))
                               let q147 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (A p)) 1 RankCircuits.Cash.Proof.eps
                               have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               have q150 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (A p))
                               have q151 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                               have q152 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q147)
                               have q153 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q150 q151) q152
                               have q157 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p))
                               have q158 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q157 q34
                               have q159 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q158 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q32
                               have q160 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q159 q30
                               have q161 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q160 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q28
                               have q162 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q161 q26
                               have q163 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q162 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q24
                               have q164 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q163 q22
                               have q165 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q19
                               have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q17
                               have q167 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q166 q14
                               have q168 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q167 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q11
                               have q169 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q168 q8
                               have q170 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q169 q5
                               have q171 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q170 (RankCircuits.Cash.Proof.normNeg _ _ _ q150 q151) (@RankCircuits.Cash.Proof.aj ℝ _ q144 _)
                               have q172 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q171 (cast_A p)
                               have q173 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147)
                               have q174 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q148 (@RankCircuits.Cash.Proof.azr ℝ q2 q144)
                               let q175 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147)) 1 RankCircuits.Cash.Proof.eps
                               have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                               let q177 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q144) 1 RankCircuits.Cash.Proof.eps)
                               have q178 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q176 (@RankCircuits.Cash.Proof.azr ℝ q2 q177)
                               have q179 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q177 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q175))
                               have q183 := fun (q1 : ¬0 < A p) => have q149 := (@RankCircuits.Cash.Proof.sendCmp ℝ q2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge (A p) 0 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                 have q154 := (RankCircuits.Cash.Proof.certify _ _ _ _ q153 q149 :); have q155 := (RankCircuits.Cash.L.negD _ _ 5 q148 (RankCircuits.Cash.L.packD _ _ q154) :);
                                 have q156 := (RankCircuits.Cash.L.intersect _ 5 6 (RankCircuits.Cash.L.packD _ _ q146) q155 :); have q181 := (fun (q143 : RankCircuits.Cash.L.D q144 3) =>
                                 RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q145 q173 q174 q178 _ _ 4 _ q143 q156 (RankCircuits.Cash.L.packD _ _ q172) q179 (@Eq.refl Bool true) :);
                                 (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q181) rfl :)
                               exact Classical.byContradiction q183)
theorem A_pos' : 0 < (p.A : ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                      have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                      have q4 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 250 250 q3
                                      have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                      have q7 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 125 125 q3
                                      have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                      have q10 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 124 1 q3
                                      have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                      have q13 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 62 62 q3
                                      have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                      have q16 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 31 31 q3
                                      have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                      have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 30 1 q3) rfl
                                      have q21 := RankCircuits.Cash.Proof.preB (N p) _ _ _ 15 15 q3
                                      have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                      have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 14 1 q3) rfl
                                      have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 7 7 q3) rfl
                                      have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 6 1 q3) rfl
                                      have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 3 3 q3) rfl
                                      have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 2 1 q3) rfl
                                      have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB (N p) _ _ _ 1 1 q3) rfl
                                      let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)
                                      have q37 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q36
                                      let q39 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                      let q40 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q39
                                      have q41 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q40
                                      have q42 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q43 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                      have q44 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                      have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                      have q46 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                      have q47 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                      have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                      have q49 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                      have q50 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q42 q42 q44 q44 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                        (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q42 q42 q44 q44 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                        (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q47 q47 q48 q49
                                      have q51 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q42 q43 q44 q45 q46
                                      have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                      have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                      have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                      have q55 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q52 q52 q53 q54
                                      have q56 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                      have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                      have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                      have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q55 q55 q56 q56 q57 q58
                                      have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                      have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                      have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                      have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                      have q64 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                      have q65 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q40 (RankCircuits.Cash.Proof.leaf
                                        ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q40 q64 (@RankCircuits.Cash.Proof.azl ℝ q2 q40)
                                      have q66 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                      have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                      have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                      have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q66 q67 (RankCircuits.Cash.L.packD _ _ q68)
                                      have q70 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                      have q71 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                      have q72 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                      have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                      have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q73
                                      have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q74 q48
                                      have q76 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q75 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q45
                                      have q77 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q76 q53
                                      have q78 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q77 q57
                                      have q79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q78 q61
                                      have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                      have q81 := @RankCircuits.Cash.Proof.ajs ℝ q2 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                      have q82 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 (RankCircuits.Cash.Proof.normNeg _ _ _ q79 q80) q81
                                      have q83 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q82 (lower p)
                                      have q84 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q85 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                      have q86 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q64 q84 q85
                                      have q87 := RankCircuits.Cash.L.negD _ _ 5 q86 (RankCircuits.Cash.L.packD _ _ q83)
                                      have q88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                      have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q39) rfl
                                      have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q88 q89 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                      have q91 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q70 q90 q87
                                      have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q39 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                      have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q92 q93 q85
                                      have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                      have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q39) rfl
                                      have q97 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q40
                                      have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q95 q96 q97
                                      have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q66 q98 (RankCircuits.Cash.L.negD _ _ _ q94 q91)
                                      have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                        (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                      let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q40) 1 RankCircuits.Cash.Proof.eps)
                                      have q102 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q100 (@RankCircuits.Cash.Proof.azr ℝ q2 q101)
                                      have q103 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                        ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                      have q105 := fun (q38 : RankCircuits.Cash.L.D q40 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q41 q63 q65 q102 _ _ _ _ q38 q69 q99 q103 (@Eq.refl Bool true)
                                      have q106 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q107 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q106
                                      have q108 := @RankCircuits.Cash.Proof.aj ℝ q2 q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps))
                                      have q109 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q71 q107 q108
                                      have q110 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q109 (cast_N p)
                                      have q111 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q112 := @RankCircuits.Cash.Proof.left1 ℝ _ q40 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 1 RankCircuits.Cash.Proof.eps)) q36 RankCircuits.Cash.Proof.z q40 q111
                                        (@RankCircuits.Cash.Proof.azr ℝ q2 q40)
                                      let q113 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
                                      have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q113 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q115 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q114 (@RankCircuits.Cash.Proof.azr ℝ q2 q101)
                                      have q116 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q101 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q113))
                                      have q118 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q41 q37 q112 q115 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q105) q35
                                        (RankCircuits.Cash.L.packD _ _ q110) q116 (@Eq.refl Bool true)
                                      have q120 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q118) (RankCircuits.Cash.L.refute _ _ q118) q33 rfl
                                      have q122 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q120) (RankCircuits.Cash.L.refute _ _ q118) q31 rfl
                                      have q124 := fun (q29 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _ (RankCircuits.Cash.L.refute _ _ q122) (RankCircuits.Cash.L.refute _ _ q122) q29 rfl
                                      have q126 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q124) (RankCircuits.Cash.L.refute _ _ q118) q27 rfl
                                      have q128 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q25 rfl
                                      have q130 := fun (q23 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q118) q23 rfl
                                      have q132 := fun (q20 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q20 rfl
                                      have q134 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q118) q18 rfl
                                      have q136 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q15 rfl
                                      have q138 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q136) q12 rfl
                                      have q140 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q118) q9 rfl
                                      have q142 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                        RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q140) q6 rfl
                                      let q144 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (N p) 500 RankCircuits.Cash.Proof.eps)
                                      have q145 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q144
                                      have q146 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                        (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q85) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q2 (A p))
                                      let q147 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (A p)) 1 RankCircuits.Cash.Proof.eps
                                      have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      have q149 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (A p))
                                      have q150 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                      have q151 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q147)
                                      have q152 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q149 q150) q151
                                      have q156 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p))
                                      have q157 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q156 q34
                                      have q158 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q157 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q32
                                      have q159 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q158 q30
                                      have q160 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q159 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q28
                                      have q161 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q160 q26
                                      have q162 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q161 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q24
                                      have q163 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q162 q22
                                      have q164 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q163 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q19
                                      have q165 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q164 q17
                                      have q166 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q165 q14
                                      have q167 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q166 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (N p)) q11
                                      have q168 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q167 q8
                                      have q169 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q168 q5
                                      have q170 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q169 (RankCircuits.Cash.Proof.normNeg _ _ _ q149 q150) (@RankCircuits.Cash.Proof.aj ℝ _ q144 _)
                                      have q171 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q170 (cast_A p)
                                      have q172 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147)
                                      have q173 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q148 (@RankCircuits.Cash.Proof.azr ℝ q2 q144)
                                      let q174 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q147)) 1 RankCircuits.Cash.Proof.eps
                                      have q175 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q174 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                      let q176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q144) 1 RankCircuits.Cash.Proof.eps)
                                      have q177 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q175 (@RankCircuits.Cash.Proof.azr ℝ q2 q176)
                                      have q178 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q176 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q174))
                                      have q182 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (A p)))) => have q153 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q152 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                        have q154 := (RankCircuits.Cash.L.negD _ _ 5 q148 (RankCircuits.Cash.L.packD _ _ q153) :); have q155 := (RankCircuits.Cash.L.intersect _ 5 6 (RankCircuits.Cash.L.packD _ _ q146) q154 :);
                                        have q180 := (fun (q143 : RankCircuits.Cash.L.D q144 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q145 q172 q173 q177 _ _ 4 _ q143 q155 (RankCircuits.Cash.L.packD _ _ q171) q178
                                        (@Eq.refl Bool true) :); (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q180) rfl :)
                                      exact Classical.byContradiction q182)

/-- Also positivity in variable exponent rules. -/
theorem power_sign (x : ℝ) (m : ℕ) :
    x ^ m = x ^ m ∧ (x ≤ 0 ∨ 0 < x^m) := by
  exact ⟨rfl,(le_or_gt x 0).imp_right (fun h => pow_pos h m)⟩



end Stage
end OAI.NumberTheory.EllipticRank.Geo
