-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Knot
public import OAI.NumberTheory.EllipticRank.Apex.Shape

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Set

variable {ι : Type} [Fintype ι] {A : Problem ι}

namespace ACT
variable {G : Grouping A} {s : Spec ι} {B : Block G}

/-- Mutable-axis alphabet. -/
abbrev Square (s : Spec ι) (m n : ℕ) := s.axes → Fin m × Fin n

omit [Fintype ι] in
@[simp] lemma card_square (s : Spec ι) (m n : ℕ) :
    Nat.card (Square s m n) = (m*n)^s.axes.card := by
  simp [Square,Nat.card_eq_fintype_card]

/-- Microscopic grid parameters and disjoint batches of columns (resp. rows)
indexed by axis labels. `U`, `V` knot counts on X, Z; `H` extra color
multiplicity; `l`, `m` batch sizes; `r` trim factor. -/
structure Grid (s : Spec ι) (B : Block G) where
  U : ℕ
  V : ℕ
  H : ℕ
  l : ℕ
  m : ℕ
  r : ℝ
  col : Square s H V × Fin l ↪ B.I
  row : Square s (H+U) U × Fin m ↪ B.R

/-- Target X/Y rate ratio per slot in the microscopic facets. -/
def Block.load (B : Block G) := (B.Ry/B.Rx)^(dim ι+1)/B.t^dim ι

/-- `yield` tracks the fraction of columns assigned; `size` and `rows`
are the two rectangular shape requirements in `Chunk.Wet`. -/
structure Grid.Good (L : Grid s B) : Prop where
  spec : s.Valid
  block : B.Valid s 1
  v : s.P ≤ L.V
  u : (1+B.t)*L.V ≤ L.U
  r_pos : 0 < L.r
  r_lt : L.r < 1
  trim : 1-s.q ≤ L.r ^ dim ι
  yield : 0 < Nat.card B.J →
    (1 - 200*s.q) * Nat.card B.I ≤ (L.H * (L.V : ℝ)) ^ s.axes.card * L.l
  size : Nat.card B.J ≤ s.q^2 * L.l
  rows : 0 < Nat.card B.J → (1+B.load)*L.l ≤ L.m

omit [Fintype ι] in
lemma Spec.Valid.cashbox (g : s.Valid) :
    0 < s.q ∧ s.q ≤ 1/10^6 ∧ 0 < s.h ∧ s.h ≤ s.q ∧
    0 < s.δ ∧ s.δ ≤ s.q*s.h ∧ 1/s.q ≤ s.P :=
  ⟨g.q_pos,g.q_le,g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.P_ge⟩

omit [Fintype ι] in
lemma Spec.Valid.P_big (g : s.Valid) : 10^6 ≤ s.P := by (set_option backward.isDefEq.respectTransparency false in
                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                         let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                         let q4 := RankCircuits.Cash.Proof.pre s.q⁻¹ 1 RankCircuits.Cash.Proof.eps
                                                         have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q4) rfl
                                                         have q6 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (s.q⁻¹)) q5
                                                         have q7 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 s.q) q6
                                                         have q8 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.P) (RankCircuits.Cash.Proof.normNeg _ _ _ q7 q8) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q10 := And.right (And.right (And.right (And.right (cashbox g))))
                                                         have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q9 (And.right (And.right q10))
                                                         let q13 := RankCircuits.Cash.Proof.pre s.q 1 RankCircuits.Cash.Proof.eps
                                                         have q14 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q15 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q14
                                                         let q16 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                         have q17 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q15 (@RankCircuits.Cash.Proof.azl ℝ q3 q16)
                                                         have q19 := fun (q12 : s.q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q17 q12
                                                         have q21 := RankCircuits.Cash.Proof.preL s.q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q4)
                                                         have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                         have q23 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) (@RankCircuits.Cash.Proof.normAtom ℝ q3 (s.q⁻¹)) q22
                                                         let q24 := RankCircuits.Cash.Proof.pre s.q 1 q4
                                                         have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q26 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q23 q25) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                         have q28 := fun (q20 : s.q * s.q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q26 q20
                                                         have q29 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 s.q)
                                                         have q30 := Or.imp q19 q28 (And.right (And.right (And.right q29)))
                                                         have q32 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                         have q33 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q32
                                                         have q34 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q13)
                                                         have q35 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.q) q33 q34
                                                         have q36 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q35 (And.left (cashbox g))
                                                         have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have q39 := fun (q31 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq q16) => have q38 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q31 q36 q37 :);
                                                           (RankCircuits.Cash.Proof.hfalse q38 :)
                                                         have q40 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                         have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) q40 rfl
                                                         have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q24) (@Eq.refl Bool true)
                                                         have q43 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ q24)
                                                         have q44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 q43
                                                         have q45 := RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left q30 q39) q44
                                                         have q46 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 10)
                                                         have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q40 rfl
                                                         have q48 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q46 q47
                                                         have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q40 rfl
                                                         have q50 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q48 (@RankCircuits.Cash.Proof.normNat ℝ q3 10) q49
                                                         have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q40 rfl
                                                         have q52 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q50 q51
                                                         have q53 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have q54 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 s.P) q53
                                                         have q55 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                           (RankCircuits.Cash.Proof.pre s.P 1 RankCircuits.Cash.Proof.eps))
                                                         have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q52 q54 q55
                                                         have q58 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                                                         have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q40 rfl
                                                         have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q40 rfl
                                                         have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.invConst _ _ _ q52 q59) q60
                                                         have q62 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) q16
                                                         have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q58 q61) q15 q62
                                                         have q64 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 (And.left (And.right (cashbox g)))
                                                         have q65 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000000, 0, 0⟩) rfl
                                                         have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                         have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q13) rfl
                                                         have q68 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q13)
                                                         have q69 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q66 q67 q68
                                                         have q70 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q64 q65 q69
                                                         have q73 := fun (q71 : 0 < s.q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.normAtom ℝ q3 (s.q⁻¹)) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q32) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q71
                                                         have q76 := fun (q74 : s.q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q17 q74
                                                         have q79 := fun (q77 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge q16) => have q78 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q77 q36 q37 :);
                                                           (RankCircuits.Cash.Proof.hfalse q78 :)
                                                         have q80 := Or.resolve_right (Or.imp q73 q76 (And.left (And.right q29))) q79
                                                         have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) q21 rfl
                                                         have q82 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ q24)
                                                         have q83 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q5 q81 q82
                                                         have q84 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q70 q80 q83
                                                         have q88 := fun (q1 : (¬10 ^ 6 ≤ s.P :)) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                                           have q85 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 q84 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                           (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
                                                           have q86 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q45 q85 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _
                                                           (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q24 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                           (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q87 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q11 q86
                                                           (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q4 _ _ (@Eq.refl Bool true)) q32) :); (RankCircuits.Cash.Proof.hfalse q87 :)
                                                         exact Classical.byContradiction q88)

omit [Fintype ι] in
lemma Spec.Valid.P_pos (g : s.Valid) : 0 < s.P := lt_of_lt_of_le (by norm_num) g.P_big

namespace Grid

set_option maxHeartbeats 4000000 in
/-- Choose batch sizes given column and row budgets `X`, `Y`, label counts
`D`, `F` and load `b`. -/
lemma round {D F X Y q b : ℝ} {J : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hD : 0 < D) (hF : 0 < F) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hb : 0 ≤ b)
    (hx : J*D ≤ q^3*X)
    (hy : 0 < J → (1-50*q)*(1+b)*(X/D) ≤ Y/F) :
    ∃ l m : ℕ, D*l ≤ X ∧ F*m ≤ Y ∧
      (0 < J → (1-200*q)*X ≤ D*l) ∧
      J ≤ q^2*l ∧
      (0 < J → (1+b)*l ≤ m) := by
  rcases J.eq_zero_or_pos with rfl | hJ
  · exact ⟨0,0,by simp [hX,hY]⟩
  specialize hy hJ
  rw [← le_div_iff₀ hD,mul_div_assoc] at hx
  simp_rw [← div_le_iff₀' hD,← le_div_iff₀' hD,← le_div_iff₀' hF,mul_div_assoc]
  generalize X/D = x, Y/F = y at *
  refine ⟨⌊(1-100*q)*x⌋₊,⌊y⌋₊,?_⟩
  have : 1 ≤ q*x := by (set_option backward.isDefEq.respectTransparency false in
                        let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have qq4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                        have qq5 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
                        have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                        have qq7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq6 rfl
                        have qq8 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq5 qq7
                        have qq9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq6 rfl
                        have qq10 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq8 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq9
                        have qq11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq6 rfl
                        have qq12 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq10 qq11
                        have qq13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq6 rfl
                        have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq6 rfl
                        have qq15 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.invConst _ _ _ qq12 qq13) qq14
                        let qq16 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                        have qq17 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq17
                        let qq19 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq16
                        have qq20 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq19
                        have qq21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq4 qq15) qq18 qq20
                        have qq22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq21 hq'
                        have qq23 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
                        have qq24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
                        have qq25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq16) rfl
                        have qq26 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq16)
                        have qq27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq24 qq25 qq26
                        have qq28 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq22 qq23 qq27
                        have qq29 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                        have qq30 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq29
                        have qq31 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq16)
                        have qq32 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq30 qq31
                        have qq33 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq32 hq
                        have qq34 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999950, 0, 0⟩) rfl
                        have qq35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999950, 0, 0⟩) (⟨999950, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq16) rfl
                        have qq36 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq33 qq34 qq35
                        have qq37 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq16 (⟨0, 1000000, 0⟩) (⟨999950, 0, 0⟩) (⟨0, 50, 0⟩) rfl
                        have qq38 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq16)
                        have qq39 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq37 qq38
                        have qq40 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq36 qq39
                        have qq41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq16) rfl
                        have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 1 1 qq6) rfl
                        have qq43 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq16) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps))
                        have qq44 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq43
                        have qq45 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq40 qq33 qq44
                        have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 1 1 qq6) rfl
                        have qq47 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq33 qq33 qq46
                        have qq48 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
                        have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q _ _ _ 1 qq48) rfl
                        have qq50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq49
                        have qq51 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre q 1 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq52 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (RankCircuits.Cash.Proof.normNeg _ _ _ qq50 qq51) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq54 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps)
                        have qq55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq54 rfl
                        have qq56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 2 1 qq48) rfl
                        have qq57 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq55 qq56 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq59 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨50, 0, 0⟩) rfl
                        have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) qq54 rfl
                        let qq61 := RankCircuits.Cash.Proof.pre q 3 (RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps)
                        have qq62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq61) rfl
                        have qq63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq60 qq62 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq65 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨50000000, 0, 0⟩) rfl
                        have qq66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨50000000, 0, 0⟩) (⟨50, 0, 0⟩) qq6 rfl
                        have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq16) rfl
                        let qq68 := RankCircuits.Cash.Proof.leaf ⟨0, 50000000, 0⟩ qq16
                        have qq69 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq68
                        have qq70 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq66 qq67 qq69
                        have qq71 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq22 qq65 qq70
                        let qq72 := RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps)
                        have qq73 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq72
                        have qq74 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq68 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq61)
                        have qq75 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq72) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                          ⟨0, 50, 0⟩ qq61) qq68)
                        have qq76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq73 qq74 qq75
                        have qq78 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q)
                        have qq79 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq78 qq46
                        have qq80 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 2 1 qq6) rfl
                        have qq81 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq79 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq80
                        have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q _ _ _ 3 qq48) rfl
                        have qq83 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq81 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq82
                        have qq84 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast J)
                        let qq85 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast J) 1 RankCircuits.Cash.Proof.eps
                        have qq86 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq87 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq83 (RankCircuits.Cash.Proof.normNeg _ _ _ qq84 qq86) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq88 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq87 hx
                        have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq61) rfl
                        have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq85) rfl
                        have qq91 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq89 qq90 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq92 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq88 qq59 qq91
                        have qq93 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨49999999, 0, 0⟩) rfl
                        have qq94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49999999, 0, 0⟩) (⟨49999999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq16) rfl
                        have qq95 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq33 qq93 qq94
                        have qq96 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have qq97 := RankCircuits.Cash.Proof.normAdd _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq96
                        have qq98 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq99 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq97 qq98
                        have qq100 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq85) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                        have qq101 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq84 qq99 qq100
                        have qq102 := @RankCircuits.Cash.Proof.sendGap ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 J rfl hJ
                        have qq103 := RankCircuits.Cash.Proof.certify _ _ _ _ qq101 qq102
                        have qq104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) qq6 rfl
                        have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq85) rfl
                        have qq106 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq85)
                        have qq107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq104 qq105 qq106
                        have qq108 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq103 qq59 qq107
                        have qq109 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq95 qq108 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                          (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have qq110 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq85 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                        let qq111 := RankCircuits.Cash.Proof.leaf ⟨49999999, 0, 0⟩ qq16
                        have qq112 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq110 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq111)
                        have qq113 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq61) qq111
                        have qq114 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq112 qq113
                        have qq115 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq61) qq111)
                        have qq116 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq114 qq115
                        have qq117 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq92 qq109 qq116
                        have qq118 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
                        have qq119 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq118 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq72)
                        have qq120 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq61 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                        have qq121 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq16 (⟨0, 50000000, 0⟩) (⟨49999999, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq122 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq120 qq121 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq19)
                        have qq123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq119 qq122 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq72 qq19)
                        have qq125 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps) (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
                        have qq126 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq125 qq17 qq29
                        have qq128 := fun (qq1 : ¬1 ≤ q * x) => have qq53 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq52 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                          have qq58 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq47 qq53 qq57 :); have qq64 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq58 qq59 qq63 :);
                          have qq77 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq71 qq64 qq76 :);
                          have qq124 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq77 qq117 qq123 :);
                          have qq127 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq45 qq124 qq126 :); (RankCircuits.Cash.Proof.hfalse qq127 :)
                        exact Classical.byContradiction qq128)
  simp only [hJ,true_implies]
  refine ⟨?_,?_,?_,?_,?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq3 := (1 - 100 * q) * x
     let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq5 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
     have qq6 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq5
     let qq7 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq8 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
     have qq9 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq6 qq8
     have qq10 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 hq
     let qq11 := RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq13 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq12
     let qq14 := ⌊qq3⌋
     let qq15 : ℝ := Int.cast qq14
     let qq16 := max qq15 0
     have qq17 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ qq4 qq14) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq16)
     have qq18 := Eq.trans (RankCircuits.Cash.Rules.realNFloor qq3) qq17
     let qq19 := RankCircuits.Cash.Proof.pre qq16 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq20 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq19
     let qq21 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq11
     have qq22 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq18 qq13 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq20 qq21)
     have qq25 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq19
     have qq27 := @RankCircuits.Cash.Proof.normNeg ℝ qq4 qq16 qq20 qq26 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq16) qq25
     let qq28 := RankCircuits.Cash.Proof.pre qq15 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq29 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq28
     have qq30 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq15) qq27 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq29 qq26)
     have qq32 := fun (qq24 : qq16 = qq15) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq30 qq24
     have qq34 := @RankCircuits.Cash.Proof.normSub ℝ qq4 0 qq16 RankCircuits.Cash.Proof.z qq26 qq26 (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq27 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq26)
     have qq36 := fun (qq33 : qq16 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq34 qq33
     have qq37 := @And.right (qq15 ≤ qq16) (0 ≤ qq16 ∧ (qq16 = qq15 ∨ qq16 = 0)) (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq15 0)
     have qq39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq40 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq41 := @RankCircuits.Cash.Proof.normPowOne _ qq4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
     have qq42 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
     have qq43 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq42 rfl
     have qq44 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq41 qq43
     have qq45 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq42 rfl
     have qq46 := @RankCircuits.Cash.Proof.powSucc _ qq4 _ _ _ _ _ qq44 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq45
     have qq47 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq42 rfl
     have qq48 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq46 qq47
     have qq49 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq42 rfl
     have qq50 := @RankCircuits.Cash.Proof.invConst _ qq4 _ _ _ qq48 qq49
     have qq51 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq42 rfl
     have qq52 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq50 qq51
     have qq53 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq54 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq53
     have qq55 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
     have qq56 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (Eq.trans qq40 qq52) qq54 qq55
     have qq57 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq56 hq'
     have qq58 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨100000000, 0, 0⟩) rfl
     have qq59 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨100000000, 0, 0⟩) (⟨100, 0, 0⟩) qq42 rfl
     have qq60 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
     have qq61 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq7)
     have qq62 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq59 qq60 qq61
     have qq63 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq57 qq58 qq62
     have qq64 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
     have qq65 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq10 qq58 qq64
     have qq66 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
     have qq67 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq68 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq66 qq67
     have qq69 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq63 qq65 qq68
     have qq70 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq20
     let qq71 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq20
     have qq72 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq70 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq71 qq21)
     have qq74 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq7) rfl
     have qq75 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 100) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq74
     have qq76 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq7 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq77 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq75 qq76
     have qq78 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq7)
     have qq79 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq77 qq78
     have qq80 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq11) rfl
     have qq81 := @RankCircuits.Cash.Proof.preR _ qq4 x _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7)
     have qq82 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) qq81 rfl
     let qq83 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq11
     let qq84 := RankCircuits.Cash.Proof.pre x (nat_lit 1) qq7
     have qq85 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq83 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq84)
     have qq86 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq80 qq82 qq85
     have qq87 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ qq79 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq86
     have qq88 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq89 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq28
     have qq90 := @RankCircuits.Cash.Proof.normNeg ℝ qq4 qq15 qq29 qq89 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq15) qq88
     have qq91 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq84) qq83) qq89
     have qq92 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq87 qq90 qq91
     let qq93 : ℝ := Int.cast qq14
     have qq94 := @And.left (qq93 ≤ qq3) (qq3 < qq93 + 1) (RankCircuits.Cash.Rules.realFloor qq3)
     have qq95 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq92 qq94
     have qq96 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq97 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq96
     have qq98 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq81 rfl
     have qq99 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq98
     have qq100 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq84) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq101 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq99 qq97 qq100
     have qq102 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq101 this
     have qq103 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨100, 0, 0⟩) rfl
     have qq104 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) qq42 rfl
     have qq105 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq84) rfl
     have qq106 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq84)
     have qq107 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq104 qq105 qq106
     have qq108 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq102 qq103 qq107
     have qq109 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq84 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq110 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq109 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq83)
     have qq111 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq110 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq89 qq83)
     let qq112 := RankCircuits.Cash.Proof.node qq89 qq83
     have qq113 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq112
     have qq114 := @RankCircuits.Cash.Proof.right1 _ qq4 _ _ _ _ _ qq111 qq113
     have qq115 := @RankCircuits.Cash.Proof.hadd _ qq4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq95 qq108 qq114
     have qq116 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq117 := @RankCircuits.Cash.Proof.left0 ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq20 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq20 qq116
       (@RankCircuits.Cash.Proof.azl ℝ qq4 qq20)
     have qq118 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq119 := @RankCircuits.Cash.Proof.right1 ℝ qq4 qq89 qq83 qq21 RankCircuits.Cash.Proof.z qq89 qq118 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq89)
     have qq120 := @RankCircuits.Cash.Proof.both ℝ qq4 qq71 qq21 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq112 qq20 qq89 (RankCircuits.Cash.Proof.node qq20 qq89) qq117 qq119
       (@RankCircuits.Cash.Proof.aj ℝ qq4 qq20 qq89)
     have qq122 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq123 := @RankCircuits.Cash.Proof.both ℝ qq4 qq26 qq29 qq20 qq89 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq122 qq88 qq5
     have qq127 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq25 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq21)
     have qq129 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq81 rfl
     have qq131 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl
     have qq132 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
     have qq133 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq10 qq131 qq132
     have qq134 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq7 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq135 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq136 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq134 qq135
     have qq137 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq42 rfl
     have qq138 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
     have qq139 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq7)
     have qq140 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq137 qq138 qq139
     have qq141 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq57 qq131 qq140
     have qq142 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq141 qq133 qq136
     have qq143 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq84)
     have qq144 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq96 qq143
     have qq145 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq142 qq102 qq144
     have qq146 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq148 := fun (qq1 : ¬Nat.cast ⌊qq3⌋₊ ≤ x) => have qq23 := (@RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 (@RankCircuits.Cash.Proof.negLE ℝ _ _ x qq1) :);
       have qq73 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq69 qq23 qq72 :);
       have qq121 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq73 qq115 qq120 :); have qq125 := (fun (qq38 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node qq26 qq29)) => have qq124 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq38 qq121 qq123 :); (RankCircuits.Cash.Proof.hfalse qq124 :) :); have qq126 := (Or.resolve_left
       (Or.imp qq32 qq36 (And.right qq37)) qq125 :); have qq128 := (@RankCircuits.Cash.Proof.hadd ℝ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq20 qq21) qq26 qq21 qq23 qq126 qq127 :);
       have qq130 := (@RankCircuits.Cash.Proof.hmul _ qq4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq10 qq128 qq129 :);
       have qq147 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq130 qq145 qq146 :); (@RankCircuits.Cash.Proof.hfalse _ qq4 qq147 :)
     exact Classical.byContradiction qq148)
  · (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq4 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq5 := @RankCircuits.Cash.Proof.normPowOne _ qq2 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 10)
     have qq6 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
     have qq7 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq6 rfl
     have qq8 := @RankCircuits.Cash.Proof.powDouble _ qq2 _ _ _ _ qq5 qq7
     have qq9 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq6 rfl
     have qq10 := @RankCircuits.Cash.Proof.powSucc _ qq2 _ _ _ _ _ qq8 (@RankCircuits.Cash.Proof.normNat ℝ qq2 10) qq9
     have qq11 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq6 rfl
     have qq12 := @RankCircuits.Cash.Proof.powDouble _ qq2 _ _ _ _ qq10 qq11
     have qq13 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq6 rfl
     have qq14 := @RankCircuits.Cash.Proof.invConst _ qq2 _ _ _ qq12 qq13
     have qq15 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq6 rfl
     have qq16 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq14 qq15
     let qq17 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq19 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq18
     have qq20 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq17)
     have qq21 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (Eq.trans qq4 qq16) qq19 qq20
     have qq22 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq21 hq'
     have qq23 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1000000, 0, 0⟩) rfl
     have qq24 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
     have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq17) rfl
     have qq26 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq17)
     have qq27 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq24 qq25 qq26
     have qq28 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq22 qq23 qq27
     have qq29 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
     have qq30 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq29
     have qq31 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17)
     have qq32 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq30 qq31
     have qq33 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq32 hq
     have qq34 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq17) rfl
     have qq35 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq33 qq23 qq34
     have qq36 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq17 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq37 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq38 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ qq36 qq37
     have qq39 := @RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq35 qq38
     let qq40 := RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq41 := @RankCircuits.Cash.Proof.preL _ qq2 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq40)
     have qq42 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq41 rfl
     have qq43 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq42
     have qq44 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq45 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq44
     let qq46 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq40
     let qq47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq46
     have qq48 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq47 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq49 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq43 qq45 qq48
     have qq50 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq49 this
     have qq51 := @RankCircuits.Cash.Proof.right0 ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq47 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq47 qq44
       (@RankCircuits.Cash.Proof.azl ℝ qq2 qq47)
     have qq52 := @RankCircuits.Cash.Proof.hadd ℝ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq47) qq47 qq39 qq50 qq51
     let qq53 := RankCircuits.Cash.Proof.pre b (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq54 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq53
     have qq55 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 b) qq30 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq54)
     have qq56 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq55 hb
     have qq57 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq54
     have qq58 := @RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq39 qq56 qq57
     have qq59 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq53) rfl
     have qq60 := @RankCircuits.Cash.Proof.preL _ qq2 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq53)
     have qq61 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq60 rfl
     have qq62 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq54 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre q 1 qq53))
     have qq63 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq59 qq61 qq62
     have qq64 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq6 rfl
     have qq65 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq17) rfl
     have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq17)
     have qq67 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq64 qq65 qq66
     have qq68 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq17)) (RankCircuits.Cash.Proof.node
       (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ (RankCircuits.Cash.Proof.pre q 1 qq53)) qq54)
     have qq69 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq67 qq63 qq68
     have qq70 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨999950, 0, 0⟩) rfl
     have qq71 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨999950, 0, 0⟩) (⟨999950, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq17) rfl
     have qq72 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq33 qq70 qq71
     have qq73 := @RankCircuits.Cash.Proof.aLeaf ℝ qq2 qq17 (⟨0, 1000000, 0⟩) (⟨999950, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq74 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ qq73 qq66
     have qq75 := @RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq72 qq74
     have qq76 := @RankCircuits.Cash.Proof.hmul _ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq75 qq58 qq69
     have qq77 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq46) rfl
     have qq78 := @RankCircuits.Cash.Proof.preB _ qq2 q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq40)
     have qq79 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 50, 0⟩) qq78 rfl
     let qq80 := RankCircuits.Cash.Proof.pre q (nat_lit 2) qq40
     have qq81 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq47 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq80)
     have qq82 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq77 qq79 qq81
     have qq83 := @RankCircuits.Cash.Proof.preL _ qq2 x _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq53)
     have qq84 := @RankCircuits.Cash.Proof.preB _ qq2 q _ _ _ 1 1 qq83
     have qq85 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 50, 0⟩) qq84 rfl
     have qq86 := @RankCircuits.Cash.Proof.preL _ qq2 q _ _ _ 1 qq83
     have qq87 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq86 rfl
     let qq88 := RankCircuits.Cash.Proof.pre x (nat_lit 1) qq53
     let qq89 := RankCircuits.Cash.Proof.pre q (nat_lit 2) qq88
     let qq90 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 50, d := nat_lit 0 } qq89
     let qq91 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq88
     let qq92 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq91
     have qq93 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq85 qq87 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq90 qq92)
     have qq94 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node qq47 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq80)) (RankCircuits.Cash.Proof.node qq92 qq90)
     have qq95 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq82 qq93 qq94
     have qq96 := @RankCircuits.Cash.Proof.hmul _ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq52 qq76 qq95
     have qq97 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq17) rfl
     have qq98 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 50) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq97
     have qq99 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq17 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq100 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq98 qq99
     have qq101 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq100 qq66
     have qq102 := @RankCircuits.Cash.Proof.normAdd _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 b) qq57
     have qq103 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ qq101 qq102 qq69
     have qq104 := @RankCircuits.Cash.Proof.preR _ qq2 x _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq53)
     have qq105 := @RankCircuits.Cash.Proof.preL _ qq2 q _ _ _ 1 qq104
     have qq106 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq105 rfl
     have qq107 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq104 rfl
     let qq108 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 50, d := nat_lit 0 } qq91
     have qq109 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq108 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq88)
     have qq110 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq106 qq107 qq109
     have qq111 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq40) rfl
     have qq112 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq41 rfl
     have qq113 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq40) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq46)
     have qq114 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq111 qq112 qq113
     have qq115 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq40)) (RankCircuits.Cash.Proof.node qq108
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq88))
     have qq116 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq114 qq110 qq115
     have qq117 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ qq103 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 x) qq116
     have qq118 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq91 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq119 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq120 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq118 qq119 qq29
     have qq121 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq46 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq122 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq123 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq121 qq122 qq29
     have qq124 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq120 qq123 qq29
     have qq125 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq117 qq124
     let qq126 := RankCircuits.Cash.Proof.pre y (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq127 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq126
     have qq128 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq127 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq40)
     let qq129 := RankCircuits.Cash.Proof.node qq127 (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq40)
     have qq130 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq46) qq129
     have qq131 := @RankCircuits.Cash.Proof.right1 _ qq2 _ _ _ _ _ qq128 qq130
     have qq132 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq91) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq88)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨50, 0, 0⟩ qq46) qq129)
     have qq133 := @RankCircuits.Cash.Proof.right1 _ qq2 _ _ _ _ _ qq131 qq132
     have qq134 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 y) qq125 qq133
     have qq135 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq134 hy
     have qq136 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨1, 0, 49⟩) rfl
     have qq137 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq46) rfl
     have qq138 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq126) rfl
     have qq139 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq40) rfl
     let qq140 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 49 } qq40
     have qq141 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 49⟩ qq126) qq140
     have qq142 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq138 qq139 qq141
     let qq143 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 49 } qq126) qq140
     have qq144 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq137 qq142 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq47 qq143)
     have qq145 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq91) rfl
     have qq146 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq88) rfl
     let qq147 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 49 } qq88
     have qq148 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq145 qq146 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq92 qq147)
     let qq149 := RankCircuits.Cash.Proof.node qq92 qq147
     have qq150 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq149 (RankCircuits.Cash.Proof.node qq47 qq143)
     have qq151 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq148 qq144 qq150
     have qq152 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq135 qq136 qq151
     have qq153 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq154 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 y) qq153
     let qq155 : ℝ := Int.cast ⌊y⌋
     let qq156 := max qq155 0
     have qq157 := Eq.trans (@RankCircuits.Cash.Rules.castIntToNat ℝ qq2 ⌊y⌋) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq156)
     have qq158 := Eq.trans (RankCircuits.Cash.Rules.realNFloor y) qq157
     let qq159 := RankCircuits.Cash.Proof.pre qq156 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq160 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq159
     have qq161 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq126)
     have qq162 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq158 qq154 qq161
     have qq164 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq159) (@Eq.refl Bool true)
     have qq165 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq126) rfl
     let qq166 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 49 } qq159
     have qq167 := @RankCircuits.Cash.Proof.aj ℝ qq2 qq166 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq126)
     have qq168 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq164 qq165 qq167
     let qq170 := RankCircuits.Cash.Proof.node qq166 qq147
     have qq171 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq147 qq166) (@RankCircuits.Cash.Proof.aj ℝ qq2 qq92 qq170)
     have qq172 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq126 (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
     have qq173 := @RankCircuits.Cash.Proof.left0 _ qq2 _ _ _ _ _ qq172 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq140)
     let qq174 := RankCircuits.Cash.Proof.node qq47 qq140
     have qq175 := @RankCircuits.Cash.Proof.left1 ℝ qq2 qq47 qq143 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq126) qq140 qq174 qq173 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq47 qq140)
     have qq176 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq92 qq170) qq174
     have qq177 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq171 qq175 qq176
     have qq180 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq181 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq159
     have qq182 := @RankCircuits.Cash.Proof.normNeg ℝ qq2 qq156 qq160 qq181 (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq156) qq180
     let qq183 := RankCircuits.Cash.Proof.pre qq155 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq184 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq183) qq181
     have qq185 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq155) qq182 qq184
     have qq187 := fun (qq179 : qq156 = qq155) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq185 qq179
     have qq189 := @RankCircuits.Cash.Proof.normSub ℝ qq2 0 qq156 RankCircuits.Cash.Proof.z qq181 qq181 (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq182 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq181)
     have qq191 := fun (qq188 : qq156 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq189 qq188
     have qq192 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq2 qq155 0)
     have qq194 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq183 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq195 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq155) qq194
     let qq196 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq183
     have qq197 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 y) qq195 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq127 qq196)
     have qq198 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq197 (And.left (RankCircuits.Cash.Rules.realFloor y))
     have qq199 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq200 := @RankCircuits.Cash.Proof.right1 ℝ qq2 qq196 qq127 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq126) RankCircuits.Cash.Proof.z qq196 qq199 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq196)
     have qq201 := @RankCircuits.Cash.Proof.left1 ℝ qq2 qq160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq126) (RankCircuits.Cash.Proof.node qq196 qq127) qq196 (RankCircuits.Cash.Proof.node qq160 qq196) qq200
       (@RankCircuits.Cash.Proof.aj ℝ qq2 qq160 qq196)
     have qq206 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq159) rfl
     have qq208 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq159 (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) rfl
     have qq209 := @RankCircuits.Cash.Proof.left0 ℝ qq2 qq166 qq147 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq159) RankCircuits.Cash.Proof.z qq147 qq208 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq147)
     have qq210 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ qq209 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq92 qq147)
     have qq211 := @RankCircuits.Cash.Proof.left0 _ qq2 _ _ _ _ _ qq210 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq149 qq174)
     have qq213 := @RankCircuits.Cash.Proof.preB _ qq2 q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq88)
     have qq214 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq213 rfl
     have qq215 := @RankCircuits.Cash.Proof.preL _ qq2 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq88)
     have qq216 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 49⟩) (⟨0, 1, 49⟩) qq215 rfl
     let qq217 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq89
     let qq218 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 49 } qq91
     have qq219 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq214 qq216 (@RankCircuits.Cash.Proof.ajs ℝ qq2 qq217 qq218)
     have qq220 := @RankCircuits.Cash.Proof.preB _ qq2 q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq40)
     have qq221 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq220 rfl
     have qq222 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 49⟩) (⟨0, 1, 49⟩) qq41 rfl
     have qq223 := @RankCircuits.Cash.Proof.ajs ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq80) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq46)
     have qq224 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq221 qq222 qq223
     have qq225 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq218 qq217) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq46) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq80))
     have qq226 := @RankCircuits.Cash.Proof.mulR _ qq2 _ _ _ _ _ _ qq219 qq224 qq225
     have qq228 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨50, 0, 0⟩) rfl
     have qq229 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq91) rfl
     have qq230 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq89) rfl
     let qq231 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq91
     let qq232 := RankCircuits.Cash.Proof.leaf { p := nat_lit 50, n := nat_lit 0, d := nat_lit 0 } qq89
     have qq233 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq229 qq230 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq231 qq232)
     have qq234 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 49⟩) (⟨50, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq46) rfl
     have qq235 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq80) rfl
     have qq236 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq46) (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq80)
     have qq237 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq234 qq235 qq236
     have qq238 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.node qq231 qq232) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq46) (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq80))
     have qq239 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq233 qq237 qq238
     have qq241 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq242 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq89 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq243 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq241 qq242 qq29
     have qq244 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq245 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq80 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq246 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq244 qq245 qq29
     have qq247 := @RankCircuits.Cash.Proof.both _ qq2 _ _ _ _ _ _ _ qq243 qq246 qq29
     have qq249 := fun (qq1 : ¬Nat.cast ⌊y⌋₊ ≤ y) => have qq163 := (@RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq162 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
       have qq169 := (@RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq163 qq136 qq168 :); have qq178 := (@RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq152 qq169 qq177 :);
       have qq202 := (@RankCircuits.Cash.Proof.hadd _ qq2 _ _ _ _ _ qq163 qq198 qq201 :); have qq204 := (fun (qq193 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node qq181
       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq183))) => have qq203 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq193 qq202 (@RankCircuits.Cash.Proof.both ℝ _ qq181 _ qq160 qq196 _ _ _
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq159 _ _ (@Eq.refl Bool true)) qq194 qq29) :); (RankCircuits.Cash.Proof.hfalse qq203 :) :); have qq205 := (Or.resolve_left (Or.imp qq187 qq191 (And.right qq192)) qq204 :);
       have qq207 := (@RankCircuits.Cash.Proof.heqMul ℝ qq2 qq181 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 49⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq159) qq205 qq206 :);
       have qq212 := (@RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq178 qq207 qq211 :); have qq227 := (@RankCircuits.Cash.Proof.hmul _ qq2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq33 qq212 qq226 :);
       have qq240 := (@RankCircuits.Cash.Proof.hmul _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq227 qq228 qq239 :);
       have qq248 := (@RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq96 qq240 qq247 :); (@RankCircuits.Cash.Proof.hfalse _ qq2 qq248 :)
     exact Classical.byContradiction qq249)
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 198)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq4 := (1 - 100 * q) * x
     let qq5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq6 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq7 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq6) rfl
     have qq8 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 100) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 q) qq7
     have qq9 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq6 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq10 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ qq8 qq9
     have qq11 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq6)
     have qq12 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq10 qq11
     let qq13 := RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq14 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq13) rfl
     have qq15 := @RankCircuits.Cash.Proof.preL _ qq5 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq13)
     have qq16 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) qq15 rfl
     let qq17 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq13
     let qq18 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq13
     let qq19 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } qq18
     have qq20 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq14 qq16 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq17 qq19)
     have qq21 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ qq12 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 x) qq20
     have qq22 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq23 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq18 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq24 := @RankCircuits.Cash.Proof.azl ℝ qq5 RankCircuits.Cash.Proof.z
     have qq25 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq22 qq23 qq24
     have qq26 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ qq21 qq25
     let qq27 := ⌊qq4⌋
     let qq28 : ℝ := Int.cast qq27
     let qq29 := RankCircuits.Cash.Proof.pre qq28 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq30 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq29
     have qq31 := @RankCircuits.Cash.Proof.ajs ℝ qq5 qq30 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq32 := @RankCircuits.Cash.Proof.normAdd _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq28) (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq31
     have qq33 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13)
     let qq34 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq13)
     let qq35 := RankCircuits.Cash.Proof.leaf { p := nat_lit 100, n := nat_lit 0, d := nat_lit 0 } qq18
     have qq36 := @RankCircuits.Cash.Proof.right0 _ qq5 _ _ _ _ _ qq33 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq34 qq35)
     let qq37 := RankCircuits.Cash.Proof.node qq34 qq35
     have qq38 := @RankCircuits.Cash.Proof.left0 _ qq5 _ _ _ _ _ qq36 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq37 qq30)
     have qq39 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ qq32 qq26 qq38
     let qq40 : ℝ := Int.cast qq27
     have qq41 := @And.right (qq40 ≤ qq4) (qq4 < qq40 + 1) (RankCircuits.Cash.Rules.realFloor qq4)
     have qq42 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq39 qq41
     have qq43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq44 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq45 := @RankCircuits.Cash.Proof.normPowOne _ qq5 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 10)
     have qq46 := @RankCircuits.Cash.Proof.epsL ℝ qq5 RankCircuits.Cash.Proof.eps
     have qq47 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq46 rfl
     have qq48 := @RankCircuits.Cash.Proof.powDouble _ qq5 _ _ _ _ qq45 qq47
     have qq49 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq46 rfl
     have qq50 := @RankCircuits.Cash.Proof.powSucc _ qq5 _ _ _ _ _ qq48 (@RankCircuits.Cash.Proof.normNat ℝ qq5 10) qq49
     have qq51 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq46 rfl
     have qq52 := @RankCircuits.Cash.Proof.powDouble _ qq5 _ _ _ _ qq50 qq51
     have qq53 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq46 rfl
     have qq54 := @RankCircuits.Cash.Proof.invConst _ qq5 _ _ _ qq52 qq53
     have qq55 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq46 rfl
     have qq56 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq54 qq55
     have qq57 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq58 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 q) qq57
     have qq59 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq6)
     have qq60 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (Eq.trans qq44 qq56) qq58 qq59
     have qq61 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq60 hq'
     have qq62 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨99000000, 0, 0⟩) rfl
     have qq63 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 999999⟩) (⟨99000000, 0, 0⟩) (⟨99, 0, 0⟩) qq46 rfl
     have qq64 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1, 0⟩) (⟨99000000, 0, 0⟩) (⟨0, 99000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq6) rfl
     let qq65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 99000000, d := nat_lit 0 } qq6
     have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨99, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq65
     have qq67 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq63 qq64 qq66
     have qq68 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq61 qq62 qq67
     have qq69 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq70 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq69
     have qq71 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 rfl
     have qq72 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 x) qq71
     have qq73 := @RankCircuits.Cash.Proof.ajs ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq74 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ qq72 qq70 qq73
     have qq75 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq74 this
     have qq76 := @RankCircuits.Cash.Proof.hpos ℝ qq5 (⟨100, 0, 0⟩) rfl
     have qq77 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) qq46 rfl
     have qq78 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq18) rfl
     have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq35
     have qq80 := @RankCircuits.Cash.Proof.mulL ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq18) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps)
       (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq35) qq77 qq78 qq79
     have qq81 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq75 qq76 qq80
     have qq82 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq5) qq24
     have qq83 := @RankCircuits.Cash.Proof.azr ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
     have qq84 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 q) qq82 qq83
     have qq85 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq84 hq
     have qq86 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨1, 0, 0⟩) (⟨99000000, 0, 0⟩) (⟨99000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq5 qq6) rfl
     have qq87 := @RankCircuits.Cash.Proof.hmul _ qq5 _ _ _ _ _ qq85 qq62 qq86
     let qq88 := RankCircuits.Cash.Proof.leaf { p := nat_lit 99000000, n := nat_lit 0, d := nat_lit 0 } qq6
     let qq89 := RankCircuits.Cash.Proof.node qq35 qq88
     have qq90 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq89
     have qq91 := @RankCircuits.Cash.Proof.left1 _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq5 qq35 qq88) qq90
     have qq92 := @RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq81 qq87 qq91
     have qq93 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 RankCircuits.Cash.Proof.eps (⟨99, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq94 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq6 (⟨0, 99000000, 0⟩) (⟨99000000, 0, 0⟩) rfl
     have qq95 := @RankCircuits.Cash.Proof.right1 ℝ qq5 qq35 qq88 qq65 RankCircuits.Cash.Proof.z qq35 qq94 (@RankCircuits.Cash.Proof.azr ℝ qq5 qq35)
     have qq96 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq35
     have qq97 := @RankCircuits.Cash.Proof.both ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨99, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq65 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq89 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq35 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq35) qq93 qq95 qq96
     have qq98 := @RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq68 qq92 qq97
     let qq99 := max qq28 0
     have qq100 := @And.left (qq28 ≤ qq99) (0 ≤ qq99 ∧ (qq99 = qq28 ∨ qq99 = 0)) (@RankCircuits.Cash.Rules.max_rule ℝ qq5 qq28 0)
     have qq101 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq102 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq29
     have qq103 := @RankCircuits.Cash.Proof.normNeg ℝ qq5 qq28 qq30 qq102 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq28) qq101
     let qq104 := RankCircuits.Cash.Proof.pre qq99 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq105 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq104
     have qq106 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq99) qq103 (@RankCircuits.Cash.Proof.ajs ℝ qq5 qq105 qq102)
     have qq107 := @RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq106 qq100
     have qq108 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨200, 0, 0⟩) (⟨1, 0, 0⟩) (⟨200, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq5 qq6) rfl
     have qq109 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq5 200) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 q) qq108
     have qq110 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq6 (⟨200, 0, 0⟩) (⟨0, 200, 0⟩) rfl
     have qq111 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ qq109 qq110
     have qq112 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ qq6)
     have qq113 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq5) qq111 qq112
     have qq114 := @RankCircuits.Cash.Proof.mLeaf _ qq5 _ _ _ (⟨0, 200, 0⟩) (⟨1, 0, 0⟩) (⟨0, 200, 0⟩) qq15 rfl
     have qq115 := @RankCircuits.Cash.Proof.aj ℝ qq5 qq17 (RankCircuits.Cash.Proof.leaf ⟨0, 200, 0⟩ qq18)
     have qq116 := @RankCircuits.Cash.Proof.mulL _ qq5 _ _ _ _ _ _ qq14 qq114 qq115
     have qq117 := @RankCircuits.Cash.Proof.normMul _ qq5 _ _ _ _ _ qq113 (@RankCircuits.Cash.Proof.normAtom ℝ qq5 x) qq116
     have qq118 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq119 := @Eq.trans ℝ (Nat.cast (Int.toNat qq27)) qq99 qq105 (@RankCircuits.Cash.Rules.castIntToNat ℝ qq5 qq27) (@RankCircuits.Cash.Proof.normAtom ℝ qq5 qq99)
     have qq120 := Eq.trans (RankCircuits.Cash.Rules.realNFloor qq4) qq119
     have qq121 := @RankCircuits.Cash.Proof.normNeg _ qq5 _ _ _ qq120 qq118
     let qq122 := RankCircuits.Cash.Proof.node qq17 (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 200, d := nat_lit 0 } qq18)
     let qq123 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq104
     have qq124 := @RankCircuits.Cash.Proof.normSub _ qq5 _ _ _ _ _ qq117 qq121 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq122 qq123)
     have qq126 := @RankCircuits.Cash.Proof.left1 ℝ qq5 qq102 qq105 qq123 RankCircuits.Cash.Proof.z qq102 qq118 (@RankCircuits.Cash.Proof.azr ℝ qq5 qq102)
     have qq127 := @RankCircuits.Cash.Proof.right1 ℝ qq5 qq122 qq123 (RankCircuits.Cash.Proof.node qq102 qq105) qq102 (RankCircuits.Cash.Proof.node qq122 qq102) qq126 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq122 qq102)
     have qq129 := @RankCircuits.Cash.Proof.aj ℝ qq5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq17
     have qq130 := @RankCircuits.Cash.Proof.aLeaf ℝ qq5 qq18 (⟨100, 0, 0⟩) (⟨0, 200, 0⟩) (⟨0, 100, 0⟩) rfl
     let qq131 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq17
     have qq132 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq129 qq130 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq131 qq19)
     let qq133 := RankCircuits.Cash.Proof.node qq131 qq19
     have qq134 := @RankCircuits.Cash.Proof.right0 _ qq5 _ _ _ _ _ qq132 (@RankCircuits.Cash.Proof.aj ℝ qq5 qq133 qq102)
     have qq136 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq137 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq69 qq136 qq24
     have qq138 := @RankCircuits.Cash.Proof.cLeaf ℝ qq5 qq18 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq139 := @RankCircuits.Cash.Proof.both _ qq5 _ _ _ _ _ _ _ qq137 qq138 qq24
     have qq140 := @RankCircuits.Cash.Proof.both ℝ qq5 qq37 qq30 qq133 qq102 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq139 qq101 qq24
     have qq142 := fun (qq1 : ¬(1 - 200 * q) * x ≤ Nat.cast ⌊qq4⌋₊) => have qq125 := (@RankCircuits.Cash.Proof.certify _ qq5 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq124 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq128 := (@RankCircuits.Cash.Proof.hadd _ qq5 _ _ _ _ _ qq107 qq125 qq127 :); have qq135 := (@RankCircuits.Cash.Proof.hadd _ qq5 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq98 qq128 qq134 :);
       have qq141 := (@RankCircuits.Cash.Proof.hadd _ qq5 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq42 qq135 qq140 :); (@RankCircuits.Cash.Proof.hfalse _ qq5 qq141 :)
     exact Classical.byContradiction qq142)
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq3 := (1 - 100 * q) * x
     let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq6 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq7 := @RankCircuits.Cash.Proof.normPowOne _ qq4 _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
     have qq8 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
     have qq9 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq8 rfl
     have qq10 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq7 qq9
     have qq11 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq8 rfl
     have qq12 := @RankCircuits.Cash.Proof.powSucc _ qq4 _ _ _ _ _ qq10 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq11
     have qq13 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq8 rfl
     have qq14 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq12 qq13
     have qq15 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq8 rfl
     have qq16 := @RankCircuits.Cash.Proof.invConst _ qq4 _ _ _ qq14 qq15
     have qq17 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq8 rfl
     have qq18 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq16 qq17
     let qq19 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq20 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq21 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq20
     have qq22 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19)
     have qq23 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (Eq.trans qq6 qq18) qq21 qq22
     have qq24 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq23 hq'
     have qq25 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl
     have qq26 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq8 rfl
     have qq27 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq28 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq19)
     have qq29 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq26 qq27 qq28
     have qq30 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq24 qq25 qq29
     have qq31 := @RankCircuits.Cash.Proof.normPowOne _ qq4 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q)
     have qq32 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 1 1 qq8
     have qq33 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 rfl
     have qq34 := @RankCircuits.Cash.Proof.powDouble _ qq4 _ _ _ _ qq31 qq33
     have qq35 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 2 1 qq8
     have qq36 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq35 rfl
     have qq37 := @RankCircuits.Cash.Proof.powSucc _ qq4 _ _ _ _ _ qq34 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq36
     let qq38 := RankCircuits.Cash.Proof.pre x (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq39 := @RankCircuits.Cash.Proof.preL _ qq4 q _ _ _ 3 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq38)
     have qq40 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq39 rfl
     have qq41 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ qq37 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq40
     have qq42 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast J)
     let qq43 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast J) (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq44 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq45 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq42 qq44
     let qq46 := RankCircuits.Cash.Proof.pre q (nat_lit 3) qq38
     let qq47 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq46
     let qq48 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq43
     have qq49 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq41 qq45 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq47 qq48)
     have qq50 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq49 hx
     have qq51 := @RankCircuits.Cash.Proof.preL _ qq4 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq43)
     have qq52 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq51 rfl
     have qq53 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 1 3 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq38)
     have qq54 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq53 rfl
     let qq55 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq43
     let qq56 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq55
     let qq57 := RankCircuits.Cash.Proof.pre q (nat_lit 4) qq38
     let qq58 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } qq57
     have qq59 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq52 qq54 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq56 qq58)
     have qq60 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq43) rfl
     have qq61 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq46) rfl
     let qq62 := RankCircuits.Cash.Proof.node qq48 qq47
     have qq63 := @RankCircuits.Cash.Proof.mulR ℝ qq4 qq48 qq47 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq48 qq47 qq62 qq60 qq61 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq48 qq47)
     let qq64 := RankCircuits.Cash.Proof.node qq58 qq56
     have qq65 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq63 qq59 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq62 qq64)
     have qq66 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq30 qq50 qq65
     have qq67 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
     have qq68 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq67
     have qq69 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19)
     have qq70 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq68 qq69
     have qq71 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq70 hq
     have qq72 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq71 qq71 qq33
     have qq73 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 2 2 qq8
     have qq74 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq73 rfl
     have qq75 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq72 qq72 qq74
     have qq76 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9998989999999999990000000000, 0, 0⟩) rfl
     let qq77 := RankCircuits.Cash.Proof.pre q (nat_lit 4) RankCircuits.Cash.Proof.eps
     have qq78 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9998989999999999990000000000, 0, 0⟩) (⟨9998989999999999990000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq77) rfl
     have qq79 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq75 qq76 qq78
     have qq80 := @RankCircuits.Cash.Proof.azl ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq81 := @RankCircuits.Cash.Proof.normAdd _ qq4 _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq4) (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq80
     have qq82 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq83 := @RankCircuits.Cash.Proof.normNeg _ qq4 (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq81 qq82
     let qq84 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq43
     have qq85 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq84 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq86 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq42 qq83 qq85
     have qq87 := @RankCircuits.Cash.Proof.sendGap ℝ qq4 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 J rfl hJ
     have qq88 := @RankCircuits.Cash.Proof.certify _ qq4 _ _ _ _ qq86 qq87
     have qq89 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999899, 0, 99⟩) rfl
     have qq90 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨999899, 0, 99⟩) (⟨0, 999899, 99⟩) qq8 rfl
     have qq91 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨999899, 0, 99⟩) (⟨999899, 0, 99⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq43) rfl
     let qq92 := RankCircuits.Cash.Proof.leaf { p := nat_lit 999899, n := nat_lit 0, d := nat_lit 99 } qq43
     have qq93 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 999899, 99⟩ RankCircuits.Cash.Proof.eps) qq92
     have qq94 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq90 qq91 qq93
     have qq95 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq88 qq89 qq94
     let qq96 := RankCircuits.Cash.Proof.leaf { p := nat_lit 9998989999999999990000000000, n := nat_lit 0, d := nat_lit 0 } qq77
     have qq97 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 999899, 99⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node qq96 qq92)
     have qq98 := @RankCircuits.Cash.Proof.right1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq96 qq92) qq97
     have qq99 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq79 qq95 qq98
     have qq100 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9999, 0, 0⟩) rfl
     have qq101 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨9999, 0, 0⟩) (⟨0, 9999, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq43) rfl
     have qq102 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9999, 0, 0⟩) (⟨9999, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq46) rfl
     let qq103 := RankCircuits.Cash.Proof.leaf { p := nat_lit 9999, n := nat_lit 0, d := nat_lit 0 } qq46
     have qq104 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 9999, 0⟩ qq43) qq103
     have qq105 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq101 qq102 qq104
     have qq106 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq50 qq100 qq105
     have qq107 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq43 (⟨999899, 0, 99⟩) (⟨0, 9999, 0⟩) (⟨0, 1, 99⟩) rfl
     let qq108 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 99 } qq43
     let qq109 := RankCircuits.Cash.Proof.node qq96 qq108
     have qq110 := @RankCircuits.Cash.Proof.left1 ℝ qq4 qq96 qq92 (RankCircuits.Cash.Proof.leaf ⟨0, 9999, 0⟩ qq43) qq108 qq109 qq107 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq96 qq108)
     have qq111 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq110 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq109 qq103)
     let qq112 := RankCircuits.Cash.Proof.node qq109 qq103
     have qq113 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 999899, 99⟩ RankCircuits.Cash.Proof.eps) qq112
     have qq114 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq111 qq113
     have qq115 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq99 qq106 qq114
     have qq116 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨10000000000, 0, 0⟩) rfl
     have qq117 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 999999⟩) (⟨10000000000, 0, 0⟩) (⟨10000, 0, 0⟩) qq8 rfl
     have qq118 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨10000000000, 0, 0⟩) (⟨0, 10000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     let qq119 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10000000000, d := nat_lit 0 } qq19
     have qq120 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq119
     have qq121 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq117 qq118 qq120
     have qq122 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq24 qq116 qq121
     have qq123 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨10000, 0, 0⟩) (⟨0, 999899, 99⟩) (⟨101, 0, 99⟩) rfl
     have qq124 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨101, 0, 99⟩ RankCircuits.Cash.Proof.eps) qq112
     let qq125 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 101, n := nat_lit 0, d := nat_lit 99 } RankCircuits.Cash.Proof.eps) qq112
     have qq126 := @RankCircuits.Cash.Proof.right0 ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 999899, 99⟩ RankCircuits.Cash.Proof.eps) qq112 (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨101, 0, 99⟩ RankCircuits.Cash.Proof.eps) qq125 qq123 qq124
     have qq127 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq126 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq125 qq119)
     have qq128 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq122 qq115 qq127
     have qq129 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq72 qq71 qq36
     have qq130 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq19) rfl
     have qq131 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 100) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq130
     have qq132 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq133 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq131 qq132
     have qq134 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq19)
     have qq135 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq133 qq134
     have qq136 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq38) rfl
     have qq137 := @RankCircuits.Cash.Proof.preL _ qq4 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq38)
     have qq138 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) qq137 rfl
     let qq139 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq38
     have qq140 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq38) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq139)
     have qq141 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq136 qq138 qq140
     have qq142 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ qq135 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq141
     have qq143 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq139 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq144 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq145 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq143 qq144 qq67
     have qq146 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq142 qq145
     let qq147 := ⌊qq3⌋
     let qq148 : ℝ := Int.cast qq147
     let qq149 := RankCircuits.Cash.Proof.pre qq148 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq150 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq149
     have qq151 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq150 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq152 := @RankCircuits.Cash.Proof.normAdd _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq148) (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq151
     have qq153 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq150 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq38)
     have qq154 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq139)
     have qq155 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq139)) (RankCircuits.Cash.Proof.node qq150
       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq38))
     have qq156 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq154 qq153 qq155
     have qq157 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq152 qq146 qq156
     let qq158 : ℝ := Int.cast qq147
     have qq159 := @And.right (qq158 ≤ qq3) (qq3 < qq158 + 1) (RankCircuits.Cash.Rules.realFloor qq3)
     have qq160 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq157 qq159
     have qq161 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq39 rfl
     have qq162 := @RankCircuits.Cash.Proof.preL ℝ qq4 q RankCircuits.Cash.Proof.eps qq149 qq149 3 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq149)
     have qq163 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq162 (@Eq.refl Bool true)
     let qq164 := RankCircuits.Cash.Proof.pre q (nat_lit 3) qq149
     let qq165 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq164
     let qq166 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq46
     have qq167 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq163 qq161 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq165 qq166)
     let qq168 := RankCircuits.Cash.Proof.pre q (nat_lit 3) RankCircuits.Cash.Proof.eps
     have qq169 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq168) rfl
     have qq170 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 3 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq38)
     have qq171 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) qq170 rfl
     let qq172 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq168
     have qq173 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq172 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq57)
     have qq174 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq169 qq171 qq173
     have qq175 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq172 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq57)) (RankCircuits.Cash.Proof.node qq166 qq165)
     have qq176 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq174 qq167 qq175
     have qq177 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq129 qq160 qq176
     have qq178 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨10000, 0, 0⟩) rfl
     have qq179 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq46) rfl
     have qq180 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq164) (@Eq.refl Bool true)
     let qq181 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10000, d := nat_lit 0 } qq46
     let qq182 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10000, n := nat_lit 0, d := nat_lit 0 } qq164
     have qq183 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq179 qq180 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq181 qq182)
     have qq184 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq168) rfl
     have qq185 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨100, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq57) rfl
     let qq186 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1000000, n := nat_lit 0, d := nat_lit 0 } qq57
     have qq187 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ qq168) qq186
     have qq188 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq184 qq185 qq187
     have qq189 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq181 qq182) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨10000, 0, 0⟩ qq168) qq186)
     have qq190 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq183 qq188 qq189
     have qq191 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq177 qq178 qq190
     let qq192 := RankCircuits.Cash.Proof.pre q (nat_lit 2) RankCircuits.Cash.Proof.eps
     have qq193 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq192) rfl
     have qq194 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 1 2 qq8
     have qq195 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq194 rfl
     have qq196 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq192) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq168)
     have qq197 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq193 qq195 qq196
     have qq198 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq30 qq72 qq197
     have qq199 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9998990000000000, 0, 0⟩) rfl
     have qq200 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9998990000000000, 0, 0⟩) (⟨9998990000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq192) rfl
     have qq201 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨9998990000000000, 0, 0⟩) (⟨0, 9998990000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq168) rfl
     let qq202 := RankCircuits.Cash.Proof.leaf { p := nat_lit 9998990000000000, n := nat_lit 0, d := nat_lit 0 } qq192
     have qq203 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq202 (RankCircuits.Cash.Proof.leaf ⟨0, 9998990000000000000000, 0⟩ qq168)
     have qq204 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq200 qq201 qq203
     have qq205 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq198 qq199 qq204
     let qq206 := RankCircuits.Cash.Proof.node qq182 qq202
     have qq207 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq182 qq202) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq181 qq206)
     have qq208 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq168 (⟨10000, 0, 0⟩) (⟨0, 9998990000000000000000, 0⟩) (⟨0, 9998989999999999990000, 0⟩) rfl
     let qq209 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 9998989999999999990000, d := nat_lit 0 } qq168
     have qq210 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ qq208 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq209 qq186)
     have qq211 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq181 qq206) (RankCircuits.Cash.Proof.node qq209 qq186)
     have qq212 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq207 qq210 qq211
     have qq213 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq191 qq205 qq212
     have qq214 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq46 (⟨9999, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq215 := RankCircuits.Cash.Proof.node qq109 qq166
     have qq216 := @RankCircuits.Cash.Proof.left1 ℝ qq4 qq109 qq103 qq181 qq166 qq215 qq214 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq109 qq166)
     have qq217 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨101, 0, 99⟩ RankCircuits.Cash.Proof.eps) qq215
     have qq218 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq216 qq217
     let qq219 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 101, n := nat_lit 0, d := nat_lit 99 } RankCircuits.Cash.Proof.eps) qq215
     have qq220 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq218 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq219 qq206)
     let qq221 := RankCircuits.Cash.Proof.node qq186 qq119
     have qq222 := @RankCircuits.Cash.Proof.right1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq119 qq186) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq209 qq221)
     have qq223 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq219 qq206) (RankCircuits.Cash.Proof.node qq209 qq221)
     have qq224 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq220 qq222 qq223
     have qq225 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq128 qq213 qq224
     have qq226 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 3 1 qq8
     have qq227 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq226 rfl
     have qq228 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq172 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq77)
     have qq229 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq169 qq227 qq228
     have qq230 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq129 qq30 qq229
     have qq231 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9998989999999999990000, 0, 0⟩) rfl
     have qq232 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨9998989999999999990000, 0, 0⟩) (⟨0, 9998989999999999990000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq77) rfl
     have qq233 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9998989999999999990000, 0, 0⟩) (⟨9998989999999999990000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq168) rfl
     let qq234 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 9998989999999999990000000000, d := nat_lit 0 } qq77
     let qq235 := RankCircuits.Cash.Proof.leaf { p := nat_lit 9998989999999999990000, n := nat_lit 0, d := nat_lit 0 } qq168
     have qq236 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq232 qq233 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq234 qq235)
     have qq237 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq230 qq231 qq236
     have qq238 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq8 rfl
     have qq239 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq43) rfl
     have qq240 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq84
     have qq241 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq238 qq239 qq240
     have qq242 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq243 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq51 rfl
     let qq244 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1000000, d := nat_lit 0 } qq55
     have qq245 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq19) qq244
     have qq246 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq242 qq243 qq245
     have qq247 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq84) (RankCircuits.Cash.Proof.node qq244 (RankCircuits.Cash.Proof.leaf
       ⟨1000000, 0, 0⟩ qq19))
     have qq248 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq241 qq246 qq247
     have qq249 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq30 qq88 qq248
     have qq250 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨101, 0, 99⟩) rfl
     have qq251 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨101, 0, 99⟩) (⟨0, 101, 99⟩) qq8 rfl
     have qq252 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨101, 0, 99⟩) (⟨101, 0, 99⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq43) rfl
     let qq253 := RankCircuits.Cash.Proof.leaf { p := nat_lit 101, n := nat_lit 0, d := nat_lit 99 } qq43
     have qq254 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 101, 99⟩ RankCircuits.Cash.Proof.eps) qq253
     have qq255 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq251 qq252 qq254
     have qq256 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨101, 0, 99⟩) (⟨0, 1010000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq55) rfl
     have qq257 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1000000, 0, 0⟩) (⟨101, 0, 99⟩) (⟨1010000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     let qq258 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1010000, d := nat_lit 0 } qq55
     let qq259 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1010000, n := nat_lit 0, d := nat_lit 0 } qq19
     have qq260 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq256 qq257 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq258 qq259)
     let qq261 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 101, d := nat_lit 99 } RankCircuits.Cash.Proof.eps) qq253
     have qq262 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq261 (RankCircuits.Cash.Proof.node qq258 qq259)
     have qq263 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq255 qq260 qq262
     have qq264 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq249 qq250 qq263
     let qq265 := max qq148 0
     have qq266 := @And.left (qq148 ≤ qq265) (0 ≤ qq265 ∧ (qq265 = qq148 ∨ qq265 = 0)) (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq148 0)
     have qq267 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq149 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq268 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq149
     have qq269 := @RankCircuits.Cash.Proof.normNeg ℝ qq4 qq148 qq150 qq268 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq148) qq267
     let qq270 := RankCircuits.Cash.Proof.pre qq265 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq271 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq270
     have qq272 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq265) qq269 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq271 qq268)
     have qq273 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq272 qq266
     have qq274 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq162 rfl
     have qq275 := @RankCircuits.Cash.Proof.preL ℝ qq4 q RankCircuits.Cash.Proof.eps qq270 qq270 3 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq270)
     have qq276 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq275 (@Eq.refl Bool true)
     let qq277 := RankCircuits.Cash.Proof.pre q (nat_lit 3) qq270
     have qq278 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq277) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq164)
     have qq279 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq276 qq274 qq278
     have qq280 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq129 qq273 qq279
     have qq281 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq164) rfl
     have qq282 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq277) (@Eq.refl Bool true)
     let qq283 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10000, d := nat_lit 0 } qq164
     let qq284 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10000, n := nat_lit 0, d := nat_lit 0 } qq277
     have qq285 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq281 qq282 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq283 qq284)
     have qq286 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq280 qq178 qq285
     let qq287 := RankCircuits.Cash.Proof.node qq258 qq284
     have qq288 := @RankCircuits.Cash.Proof.left0 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq258 qq284) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq287 qq259)
     let qq289 := RankCircuits.Cash.Proof.node qq261 qq283
     have qq290 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq289 (RankCircuits.Cash.Proof.node qq287 qq259)
     have qq291 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq261 qq283) qq288 qq290
     have qq292 := @RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq264 qq286 qq291
     have qq293 := @RankCircuits.Cash.Rules.castIntToNat ℝ qq4 qq147
     have qq294 := @Eq.trans ℝ (Nat.cast (Int.toNat qq147)) qq265 qq271 qq293 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq265)
     have qq295 := Eq.trans (RankCircuits.Cash.Rules.realNFloor qq3) qq294
     have qq296 := @RankCircuits.Cash.Proof.preL _ qq4 q _ _ _ 2 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq270)
     have qq297 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq296 (@Eq.refl Bool true)
     have qq298 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ qq34 qq295 qq297
     let qq299 := RankCircuits.Cash.Proof.pre q (nat_lit 2) qq270
     have qq300 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq299 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq301 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq298 qq300
     have qq302 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq84 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq299)
     have qq303 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ qq42 qq301 qq302
     have qq305 := @RankCircuits.Cash.Proof.preB _ qq4 q _ _ _ 1 2 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq270)
     have qq306 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq305 (@Eq.refl Bool true)
     have qq307 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq51 rfl
     have qq308 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq277) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq55)
     have qq309 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq306 qq307 qq308
     have qq311 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq55) rfl
     have qq312 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq277) rfl
     let qq313 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10000, n := nat_lit 0, d := nat_lit 0 } qq55
     let qq314 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 10000, d := nat_lit 0 } qq277
     have qq315 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq311 qq312 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq313 qq314)
     have qq317 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq55 (⟨0, 1010000, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq318 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq277 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
     have qq319 := @RankCircuits.Cash.Proof.both ℝ qq4 qq258 qq284 qq313 qq314 qq244 RankCircuits.Cash.Proof.z qq244 qq317 qq318 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq244)
     have qq320 := @RankCircuits.Cash.Proof.left0 ℝ qq4 qq287 qq259 (RankCircuits.Cash.Proof.node qq313 qq314) qq244 (RankCircuits.Cash.Proof.node qq244 qq259) qq319 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq244 qq259)
     have qq321 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq289 (RankCircuits.Cash.Proof.node qq244 qq259)
     have qq322 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ qq320 qq321
     have qq324 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨9998990000, 0, 0⟩) rfl
     have qq325 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq326 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq32 rfl
     have qq327 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq192)
     have qq328 := @RankCircuits.Cash.Proof.mulR _ qq4 _ _ _ _ _ _ qq325 qq326 qq327
     have qq329 := @RankCircuits.Cash.Proof.hmul _ qq4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq71 qq30 qq328
     have qq330 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1000000, 0⟩) (⟨9998990000, 0, 0⟩) (⟨0, 9998990000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq192) rfl
     have qq331 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨9998990000, 0, 0⟩) (⟨9998990000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     let qq332 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 9998990000000000, d := nat_lit 0 } qq192
     have qq333 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq332 (RankCircuits.Cash.Proof.leaf ⟨9998990000, 0, 0⟩ qq19)
     have qq334 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq330 qq331 qq333
     have qq335 := @RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq329 qq324 qq334
     let qq336 := RankCircuits.Cash.Proof.node qq283 qq332
     have qq337 := @RankCircuits.Cash.Proof.left1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq283 qq332) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq261 qq336)
     have qq338 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq19 (⟨1010000, 0, 0⟩) (⟨9998990000, 0, 0⟩) (⟨10000000000, 0, 0⟩) rfl
     let qq339 := RankCircuits.Cash.Proof.leaf { p := nat_lit 10000000000, n := nat_lit 0, d := nat_lit 0 } qq19
     let qq340 := RankCircuits.Cash.Proof.node qq244 qq339
     have qq341 := @RankCircuits.Cash.Proof.left1 ℝ qq4 qq244 qq259 (RankCircuits.Cash.Proof.leaf ⟨9998990000, 0, 0⟩ qq19) qq339 qq340 qq338 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq244 qq339)
     have qq342 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq261 qq336) qq340
     have qq343 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq337 qq341 qq342
     let qq345 := RankCircuits.Cash.Proof.node qq234 qq253
     have qq346 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 101, 99⟩ RankCircuits.Cash.Proof.eps) qq345
     have qq347 := @RankCircuits.Cash.Proof.right1 _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq234 qq253) qq346
     let qq348 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 101, d := nat_lit 99 } RankCircuits.Cash.Proof.eps) qq345
     have qq349 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq347 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq348 qq336)
     have qq350 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq348 qq336) (RankCircuits.Cash.Proof.node qq235 qq340)
     have qq351 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq349 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq235 qq340) qq350
     have qq353 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨101, 0, 99⟩) (⟨0, 101, 99⟩) rfl
     have qq354 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq77 (⟨9998989999999999990000000000, 0, 0⟩) (⟨0, 9998989999999999990000000000, 0⟩) rfl
     have qq355 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq43 (⟨0, 1, 99⟩) (⟨101, 0, 99⟩) (⟨1, 0, 0⟩) rfl
     have qq356 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq354 qq355 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq84)
     let qq357 := RankCircuits.Cash.Proof.node qq84 qq166
     have qq358 := @RankCircuits.Cash.Proof.left0 ℝ qq4 qq109 qq166 qq345 qq84 qq357 qq356 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq84 qq166)
     have qq359 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq353 qq358 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq357)
     have qq360 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq164 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
     have qq361 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq192 (⟨9998990000000000, 0, 0⟩) (⟨0, 9998990000000000, 0⟩) rfl
     have qq362 := @RankCircuits.Cash.Proof.both ℝ qq4 qq182 qq202 qq283 qq332 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq360 qq361 qq67
     have qq363 := @RankCircuits.Cash.Proof.both ℝ qq4 qq219 qq206 qq348 qq336 qq357 RankCircuits.Cash.Proof.z qq357 qq359 qq362 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq357)
     have qq364 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq168 (⟨0, 9998989999999999990000, 0⟩) (⟨9998989999999999990000, 0, 0⟩) rfl
     have qq365 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨0, 10000000000, 0⟩) (⟨10000000000, 0, 0⟩) rfl
     let qq366 := RankCircuits.Cash.Proof.node qq186 qq244
     have qq367 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq186 qq244) qq365 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq366)
     have qq368 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq364 qq367 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq366)
     have qq369 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq363 qq368 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq357 qq366)
     have qq371 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq372 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq46 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq373 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq371 qq372 qq67
     have qq374 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq57 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq375 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq55 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq376 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq374 qq375 qq67
     have qq377 := @RankCircuits.Cash.Proof.both ℝ qq4 qq62 qq64 qq357 qq366 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq373 qq376 qq67
     have qq379 := fun (qq1 : (¬Nat.cast J ≤ q ^ 2 * Nat.cast ⌊qq3⌋₊ :)) => have qq304 := (@RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq303 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq310 := (@RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq71 qq304 qq309 :); have qq316 := (@RankCircuits.Cash.Proof.hmul _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq310 qq178 qq315 :);
       have qq323 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq292 qq316 qq322 :);
       have qq344 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq323 qq335 qq343 :);
       have qq352 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq237 qq344 qq351 :);
       have qq370 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq225 qq352 qq369 :);
       have qq378 := (@RankCircuits.Cash.Proof.hadd ℝ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node qq62 qq64)
       (RankCircuits.Cash.Proof.node qq357 qq366) RankCircuits.Cash.Proof.z qq66 qq370 qq377 :); (@RankCircuits.Cash.Proof.hfalse _ qq4 qq378 :)
     exact Classical.byContradiction qq379)
  · (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     let qq3 := (1 - 100 * q) * x
     let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq5 := RankCircuits.Cash.Proof.pre y 1 RankCircuits.Cash.Proof.eps
     have qq6 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 y) qq6
     let qq8 : ℝ := Int.cast ⌊y⌋
     have qq9 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq8) (@RankCircuits.Cash.Proof.normOne ℝ qq4) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let qq10 := RankCircuits.Cash.Proof.pre qq8 1 RankCircuits.Cash.Proof.eps
     let qq11 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
     have qq12 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq11 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5)
     have qq13 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq5) qq11)
     have qq14 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq12 qq13
     have qq15 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq9 qq7 qq14
     have qq16 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq15 (And.right (RankCircuits.Cash.Rules.realFloor y))
     have qq17 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
     have qq18 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq17
     let qq19 := RankCircuits.Cash.Proof.pre b 1 RankCircuits.Cash.Proof.eps
     let qq20 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq19
     have qq21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 b) qq18 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq20)
     have qq22 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq21 hb
     have qq23 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨50, 0, 0⟩) rfl
     have qq24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq25 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq22 qq23 qq24
     let qq26 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
     let qq27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq26
     have qq28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq18 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq27)
     have qq29 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 hq
     have qq30 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
     have qq31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 1 1 qq30) rfl
     have qq32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq29 qq31
     have qq33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 2 2 qq30) rfl
     have qq34 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq32 qq32 qq33
     have qq35 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨49000000000000000000000000, 0, 0⟩) rfl
     let qq36 := RankCircuits.Cash.Proof.pre q 4 RankCircuits.Cash.Proof.eps
     have qq37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000000000000000000000, 0, 0⟩) (⟨49000000000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq38 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq34 qq35 qq37
     have qq39 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have qq40 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
     have qq41 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
     have qq42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq30 rfl
     have qq43 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq41 qq42
     have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq30 rfl
     have qq45 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq43 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq44
     have qq46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq30 rfl
     have qq47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq45 qq46
     have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq30 rfl
     have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq30 rfl
     have qq50 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (RankCircuits.Cash.Proof.invConst _ _ _ qq47 qq48) qq49
     have qq51 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq51
     have qq53 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq26)
     have qq54 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq40 qq50) qq52 qq53
     have qq55 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq54 hq'
     have qq56 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000000, 0, 0⟩) rfl
     have qq57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
     have qq58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     let qq59 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq26
     have qq60 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq59
     have qq61 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq57 qq58 qq60
     have qq62 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq55 qq56 qq61
     let qq63 := ⌊qq3⌋
     let qq64 : ℝ := Int.cast qq63
     let qq65 := max qq64 0
     let qq66 := RankCircuits.Cash.Proof.pre qq65 1 RankCircuits.Cash.Proof.eps
     have qq67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq66) (@Eq.refl Bool true)
     have qq68 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq66)
     have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq68 rfl
     let qq70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq66
     let qq71 := RankCircuits.Cash.Proof.pre b 1 qq66
     let qq72 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq71
     have qq73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq67 qq69 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq70 qq72)
     have qq74 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ b _ qq20 _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 b) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq20))
       (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.realNFloor qq3) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))) qq73
     have qq75 := Eq.trans (RankCircuits.Cash.Rules.realNFloor y) (@Eq.trans ℝ _ _ _ (@RankCircuits.Cash.Rules.castIntToNat ℝ _ _) (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
     let qq76 := max qq8 0
     let qq77 := RankCircuits.Cash.Proof.pre qq76 1 RankCircuits.Cash.Proof.eps
     have qq78 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq77 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq74 (RankCircuits.Cash.Proof.normNeg _ _ _ qq75 qq78) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq77) (@Eq.refl Bool true)
     have qq82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq71) (@Eq.refl Bool true)
     let qq83 := RankCircuits.Cash.Proof.node qq70 qq72
     have qq84 := @RankCircuits.Cash.Proof.mulR ℝ _ qq70 qq72 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq70 qq72 qq83 qq67 qq82 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq70 qq72)
     let qq85 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq77
     have qq86 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq84 qq81 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq83 qq85)
     have qq87 := RankCircuits.Cash.Proof.preR qq65 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26)
     have qq88 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq87 rfl
     have qq89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ b qq26 qq66 _ 1 qq87) rfl
     let qq90 := RankCircuits.Cash.Proof.pre qq65 1 qq26
     let qq91 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq90
     let qq92 := RankCircuits.Cash.Proof.pre b 1 qq90
     let qq93 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq92
     have qq94 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq88 qq89 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq91 qq93)
     have qq95 := RankCircuits.Cash.Proof.preR qq76 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26)
     have qq96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) qq95 rfl
     let qq97 := RankCircuits.Cash.Proof.pre qq76 1 qq26
     let qq98 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq97
     have qq99 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq93 qq91) qq98
     have qq100 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq94 qq96 qq99
     have qq101 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq86 qq100 (@RankCircuits.Cash.Proof.both ℝ _ qq83 qq85 qq98 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ qq70 qq72 qq98 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ qq72 qq98)
       (@RankCircuits.Cash.Proof.aj ℝ _ qq70 _)) (@RankCircuits.Cash.Proof.right1 ℝ _ qq93 qq91 qq85 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq85 qq91) (@RankCircuits.Cash.Proof.aj ℝ _ qq93 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let qq104 := RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq19
     let qq105 := RankCircuits.Cash.Proof.node qq104 qq98
     have qq106 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq104 qq98) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq72 qq105)
     let qq107 := RankCircuits.Cash.Proof.leaf ⟨49000000000000000000000000, 0, 0⟩ qq36
     let qq108 := RankCircuits.Cash.Proof.node qq107 qq70
     let qq109 := RankCircuits.Cash.Proof.node qq72 qq105
     have qq110 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq106 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq108 qq109)
     let qq111 := RankCircuits.Cash.Proof.node qq91 qq85
     have qq112 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq108 qq109) (RankCircuits.Cash.Proof.node qq93 qq111)
     have qq113 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq110 qq112
     have qq117 := fun (qq115 : qq76 = qq8) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq8 qq76 qq11 qq85 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq8)
       (@RankCircuits.Cash.Proof.normNeg ℝ _ qq76 _ qq85 (@RankCircuits.Cash.Proof.normAtom ℝ _ qq76) qq78) (@RankCircuits.Cash.Proof.aj ℝ _ qq11 qq85)) qq115
     have qq119 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) (@RankCircuits.Cash.Proof.normNeg ℝ _ qq76 _ qq85 (@RankCircuits.Cash.Proof.normAtom ℝ _ qq76) qq78)
       (@RankCircuits.Cash.Proof.azl ℝ qq4 qq85)
     have qq121 := fun (qq118 : qq76 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq119 qq118
     have qq122 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq8 0)
     have qq124 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq125 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq56 qq124
     have qq126 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ qq20 _ qq62 qq22 (@RankCircuits.Cash.Proof.left0 ℝ _ _ qq59 qq20 _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ qq20) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq59))) qq125 (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq59 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq26 _ _ (@Eq.refl Bool true))
       (@RankCircuits.Cash.Proof.azr ℝ _ _))
     have qq127 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
     have qq128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq19) rfl
     have qq129 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq20
     have qq130 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq127 qq128 qq129
     have qq131 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq132 := RankCircuits.Cash.Proof.preR b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26)
     have qq133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq132 rfl
     have qq134 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq131 qq133 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let qq135 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq20
     let qq136 := RankCircuits.Cash.Proof.pre b 1 qq26
     have qq137 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq135 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq136) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq26))
     have qq138 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq130 qq134 qq137
     have qq139 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999950, 0, 0⟩) rfl
     have qq140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999950, 0, 0⟩) (⟨999950, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq141 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq139 qq140
     have qq142 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨0, 1000000, 0⟩) (⟨999950, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq143 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq26)
     have qq144 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq142 qq143
     have qq145 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq62 qq141 qq144
     have qq146 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq145 qq126 qq138
     let qq147 := RankCircuits.Cash.Proof.pre x 1 RankCircuits.Cash.Proof.eps
     have qq148 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq147)
     have qq149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq148 rfl
     have qq150 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq149
     have qq151 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq152 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq151
     have qq153 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq150 qq152 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq154 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq153 this
     have qq155 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     let qq156 := RankCircuits.Cash.Proof.pre q 1 qq147
     have qq157 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq156)
     have qq158 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq157 rfl
     have qq159 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq155 qq158 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq30 rfl
     have qq161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq156) rfl
     have qq162 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq160 qq161 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq163 := RankCircuits.Cash.Proof.pre b 1 qq156
     let qq164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq163
     have qq165 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq164
     let qq166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq156
     have qq167 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq166 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq19)
     have qq168 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq164) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ qq19) qq166)
     have qq169 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq165 qq167 qq168
     have qq170 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq162 qq159 qq169
     have qq171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq136) rfl
     have qq172 := RankCircuits.Cash.Proof.preB q _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq147)
     have qq173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (RankCircuits.Cash.Proof.preL b _ _ _ 1 qq172) rfl
     have qq174 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq171 qq173 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq176 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq172 rfl
     have qq177 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq175 qq176 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     let qq178 := RankCircuits.Cash.Proof.pre q 2 qq147
     have qq179 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq136) (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq178)
     let qq180 := RankCircuits.Cash.Proof.pre b 1 qq178
     let qq181 := RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq180
     have qq182 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq181 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq26)
     have qq183 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq178) (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq136)) (RankCircuits.Cash.Proof.node qq181
       (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq26))
     have qq184 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq179 qq182 qq183
     have qq185 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq174 qq177 qq184
     have qq186 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq170 qq185 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq187 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq146 qq154 qq186
     have qq188 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) qq30 rfl
     have qq189 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq163) rfl
     have qq190 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq188 qq189 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq192 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq193 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq191 qq192 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq194 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq163
     let qq195 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq156
     let qq196 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq19) qq195
     have qq197 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq194) qq196
     have qq198 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq190 qq193 qq197
     have qq199 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 50000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq178) rfl
     have qq200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq136) rfl
     have qq201 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq199 qq200 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 50000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq180) rfl
     have qq203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq204 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq202 qq203 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq205 := RankCircuits.Cash.Proof.leaf ⟨0, 50000000, 0⟩ qq178
     let qq206 := RankCircuits.Cash.Proof.node qq205 (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 0⟩ qq136)
     let qq207 := RankCircuits.Cash.Proof.leaf ⟨0, 50000000, 0⟩ qq180
     let qq208 := RankCircuits.Cash.Proof.node qq207 (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 0⟩ qq26)
     have qq209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq201 qq204 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq206 qq208)
     have qq210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq198 qq209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq211 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq187 qq56 qq210
     let qq212 := RankCircuits.Cash.Proof.leaf ⟨999949000000000000000000000000, 0, 0⟩ qq36
     let qq213 := RankCircuits.Cash.Proof.node qq194 qq212
     have qq214 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq213
     have qq215 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq194 qq212) qq214
     let qq216 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq213
     have qq217 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq215 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq216 qq196)
     have qq218 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq216 qq196) (RankCircuits.Cash.Proof.node qq206 qq208)
     have qq219 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq217 qq218
     have qq220 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999949000000000000000000000000, 0, 0⟩) rfl
     have qq221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999949000000000000000000000000, 0, 0⟩) (⟨999949000000000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq222 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq34 qq220 qq221
     have qq223 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq211 qq222 qq219
     have qq224 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨999950, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq225 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq213
     let qq226 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq213
     have qq227 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ RankCircuits.Cash.Proof.eps) qq213 (RankCircuits.Cash.Proof.leaf ⟨999950, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq226 qq224 qq225
     have qq228 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq227 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq226 qq196)
     have qq229 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨0, 999950000000, 0⟩) (⟨50000000, 0, 0⟩) (⟨0, 999900000000, 0⟩) rfl
     let qq230 := RankCircuits.Cash.Proof.leaf ⟨0, 999900000000, 0⟩ qq26
     let qq231 := RankCircuits.Cash.Proof.leaf ⟨0, 999950000000, 0⟩ qq26
     let qq232 := RankCircuits.Cash.Proof.node qq207 qq230
     have qq233 := @RankCircuits.Cash.Proof.right1 ℝ _ qq207 (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 0⟩ qq26) qq231 qq230 qq232 qq229 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq207 qq230)
     have qq234 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq233 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq206 qq232)
     have qq235 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq226 qq196) (RankCircuits.Cash.Proof.node qq206 qq232)
     have qq236 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq228 qq234 qq235
     have qq237 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999950000000, 0, 0⟩) rfl
     have qq238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨999950000000, 0, 0⟩) (⟨999950, 0, 0⟩) qq30 rfl
     have qq239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999950000000, 0, 0⟩) (⟨0, 999950000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq240 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨999950, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq231
     have qq241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq238 qq239 qq240
     have qq242 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq55 qq237 qq241
     have qq243 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq242 qq223 qq236
     have qq244 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq76 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq76) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
       (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq17) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left qq122)
     have qq245 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq77) (@Eq.refl Bool true)
     have qq246 := RankCircuits.Cash.Proof.preL qq76 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26)
     have qq247 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq246 rfl
     let qq248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq77
     let qq249 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq97
     have qq250 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq245 qq247 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq248 qq249)
     have qq251 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq244 qq62 qq250
     have qq252 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq253 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq127 qq252 qq129
     have qq254 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26) rfl
     have qq255 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26)
     have qq256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq255 rfl
     have qq257 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq254 qq256 (@RankCircuits.Cash.Proof.ajs ℝ _ qq59 _)
     have qq258 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq135 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq136) qq59)
     have qq259 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq253 qq257 qq258
     have qq260 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq126 qq62 qq259
     have qq261 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) qq30 rfl
     have qq262 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq104
     have qq263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq261 qq24 qq262
     have qq264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq136) rfl
     have qq265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq266 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq264 qq265 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq267 := RankCircuits.Cash.Proof.leaf ⟨0, 50000000, 0⟩ qq136
     let qq268 := RankCircuits.Cash.Proof.leaf ⟨0, 50000000, 0⟩ qq26
     have qq269 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq104) (RankCircuits.Cash.Proof.node qq267 qq268)
     have qq270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq263 qq266 qq269
     have qq271 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq260 qq23 qq270
     let qq272 := RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps
     have qq273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq272) rfl
     have qq274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 1 2 qq30) rfl
     let qq275 := RankCircuits.Cash.Proof.pre q 3 RankCircuits.Cash.Proof.eps
     have qq276 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq272) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq275)
     have qq277 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq273 qq274 qq276
     have qq278 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq62 qq32 qq277
     have qq279 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999949000000000000, 0, 0⟩) rfl
     have qq280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999949000000000000, 0, 0⟩) (⟨999949000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999949000000000000, 0, 0⟩) (⟨0, 999949000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq282 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq280 qq281 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq283 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq278 qq279 qq282
     have qq284 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq271 qq283 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ qq104 _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ qq104 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left0 ℝ _ qq267 qq268 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ qq267 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ qq268))
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     let qq285 := RankCircuits.Cash.Proof.leaf ⟨999949000000000000, 0, 0⟩ qq272
     let qq286 := RankCircuits.Cash.Proof.node qq285 qq249
     have qq287 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq249 qq285) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq104 qq286)
     let qq288 := RankCircuits.Cash.Proof.node qq104 qq286
     have qq289 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq288
     have qq290 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq287 qq289
     let qq291 := RankCircuits.Cash.Proof.leaf ⟨0, 999949000000000000000000, 0⟩ qq275
     let qq292 := RankCircuits.Cash.Proof.node qq291 qq267
     let qq293 := RankCircuits.Cash.Proof.node qq248 qq268
     have qq294 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq248 qq268) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq292 qq293)
     have qq295 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq288) (RankCircuits.Cash.Proof.node qq292 qq293)
     have qq296 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq290 qq294 qq295
     have qq297 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq251 qq284 qq296
     have qq298 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq299 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq213 (RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq213 qq298
       (@RankCircuits.Cash.Proof.azl ℝ qq4 qq213)
     have qq300 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq19 (⟨0, 1000000, 0⟩) (⟨50, 0, 0⟩) (⟨0, 999950, 0⟩) rfl
     let qq301 := RankCircuits.Cash.Proof.node qq195 qq285
     have qq302 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq195 qq285) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq301 qq249)
     let qq303 := RankCircuits.Cash.Proof.leaf ⟨0, 999950, 0⟩ qq19
     let qq304 := RankCircuits.Cash.Proof.node qq301 qq249
     have qq305 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq300 qq302 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq303 qq304)
     let qq306 := RankCircuits.Cash.Proof.node qq303 qq304
     have qq307 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq299 qq305 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq213 qq306)
     have qq308 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq136 (⟨50000000, 0, 0⟩) (⟨0, 50000000, 0⟩) rfl
     let qq309 := RankCircuits.Cash.Proof.node qq291 qq205
     have qq310 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq205 qq291) qq308 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq309)
     have qq311 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨0, 999900000000, 0⟩) (⟨0, 50000000, 0⟩) (⟨0, 999950000000, 0⟩) rfl
     let qq312 := RankCircuits.Cash.Proof.node qq248 qq231
     have qq313 := @RankCircuits.Cash.Proof.right1 ℝ _ qq248 qq268 qq230 qq231 qq312 qq311 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq248 qq231)
     have qq314 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq313 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq207 qq312)
     let qq315 := RankCircuits.Cash.Proof.node qq207 qq312
     have qq316 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq310 qq314 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq309 qq315)
     have qq317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq307 qq316 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq318 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq243 qq297 qq317
     have qq319 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26) rfl
     have qq320 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 50) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq319
     have qq321 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq322 := RankCircuits.Cash.Proof.normNeg _ _ _ qq320 qq321
     have qq323 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq322 qq143
     have qq324 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 b) qq129
     have qq325 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq323 qq324 qq138
     have qq326 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq147) rfl
     have qq327 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq147)
     have qq328 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq327 rfl
     have qq329 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq326 qq328 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq330 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) (RankCircuits.Cash.Proof.preL b _ _ _ 1 qq148) rfl
     have qq331 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 50, 0⟩) (⟨1, 0, 0⟩) (⟨0, 50, 0⟩) qq148 rfl
     have qq332 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq330 qq331 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq333 := RankCircuits.Cash.Proof.pre b 1 qq147
     let qq334 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq333
     let qq335 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq147
     let qq336 := RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq163
     have qq337 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq334 qq335) (RankCircuits.Cash.Proof.node qq336 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq156))
     have qq338 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq329 qq332 qq337
     have qq339 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq325 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq338
     have qq340 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq163 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq341 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq156 (⟨0, 50, 0⟩) (⟨50, 0, 0⟩) rfl
     have qq342 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq340 qq341 qq17
     have qq343 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq333 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq344 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq147 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq345 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq343 qq344 qq17
     have qq346 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq342 qq345 qq17
     have qq347 := RankCircuits.Cash.Proof.normNeg _ _ _ qq339 qq346
     have qq348 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 y) qq347 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq349 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq348 hy
     have qq350 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 49⟩) rfl
     have qq351 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq163) rfl
     have qq352 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) rfl
     have qq353 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq354 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 49⟩ qq5) qq166
     have qq355 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq352 qq353 qq354
     let qq356 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 49⟩ qq5) qq166
     have qq357 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq351 qq355 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq164 qq356)
     have qq358 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq333) rfl
     have qq359 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 49⟩) (⟨0, 1, 49⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq147) rfl
     have qq360 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq358 qq359 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq361 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq164 qq356) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq333) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq147))
     have qq362 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq357 qq360 qq361
     have qq363 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq349 qq350 qq362
     have qq364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR b _ _ _ 1 qq172) rfl
     have qq365 := RankCircuits.Cash.Proof.preL q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq5)
     have qq366 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 49⟩) (⟨1, 0, 49⟩) qq365 rfl
     have qq367 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq172 rfl
     have qq368 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq366 qq367 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq369 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq364 qq368 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
     have qq370 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 49⟩) (⟨0, 1, 49⟩) (RankCircuits.Cash.Proof.preR b _ _ _ 1 qq148) rfl
     have qq371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 49⟩) (⟨0, 1, 49⟩) qq148 rfl
     have qq372 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq370 qq371 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq373 := RankCircuits.Cash.Proof.pre q 1 qq5
     have qq374 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 49⟩ qq373) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq178)) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ qq180)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq163) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 49⟩ qq156))
     have qq375 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq369 qq372 qq374
     have qq376 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq29 qq363 qq375
     have qq377 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨50000000, 0, 0⟩) rfl
     have qq378 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq180) rfl
     have qq379 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 49⟩) (⟨50000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq373) rfl
     have qq380 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50000000, 0, 0⟩) (⟨50000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq178) rfl
     have qq381 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq379 qq380 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq382 := RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 0⟩ qq178
     let qq383 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq373) qq382
     let qq384 := RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 0⟩ qq180
     have qq385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq381 qq378 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq383 qq384)
     have qq386 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨50000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq163) rfl
     have qq387 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 49⟩) (⟨50000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq388 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq386 qq387 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq389 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq163
     let qq390 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq156
     have qq391 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq389 qq390) (RankCircuits.Cash.Proof.node qq383 qq384)
     have qq392 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq388 qq385 qq391
     have qq393 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq376 qq377 qq392
     have qq394 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26) rfl
     have qq395 := RankCircuits.Cash.Proof.preR q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5)
     have qq396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq395 rfl
     have qq397 := RankCircuits.Cash.Proof.preR q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq10)
     have qq398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq397 rfl
     have qq399 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq396 qq398 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq394 qq399 (@RankCircuits.Cash.Proof.ajs ℝ _ qq27 _)
     have qq401 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq16 qq29 qq400
     have qq402 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq373) rfl
     let qq403 := RankCircuits.Cash.Proof.pre q 1 qq10
     have qq404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq403) rfl
     have qq405 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq402 qq404 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq406 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq373
     let qq407 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq403
     let qq408 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq26
     have qq409 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq406 qq407) qq408
     have qq410 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq405 qq124 qq409
     have qq411 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq401 qq56 qq410
     have qq412 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 2 1 qq30) rfl
     have qq413 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq32 qq29 qq412
     have qq414 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 3 1 qq30) rfl
     have qq416 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq275) (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq36)
     have qq417 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq414 qq415 qq416
     have qq418 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq413 qq62 qq417
     have qq419 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999949000000000000000000, 0, 0⟩) rfl
     have qq420 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999949000000000000000000, 0, 0⟩) (⟨0, 999949000000000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq421 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999949000000000000000000, 0, 0⟩) (⟨999949000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq422 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq420 qq421 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq423 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq418 qq419 qq422
     let qq424 := RankCircuits.Cash.Proof.leaf ⟨999949000000000000000000, 0, 0⟩ qq275
     let qq425 := RankCircuits.Cash.Proof.node qq407 qq424
     have qq426 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq407 qq424) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq406 qq425)
     let qq427 := RankCircuits.Cash.Proof.node qq406 qq425
     have qq428 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq426 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq427 qq408)
     let qq429 := RankCircuits.Cash.Proof.leaf ⟨0, 999949000000000000000000000000, 0⟩ qq36
     have qq430 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq429 (RankCircuits.Cash.Proof.node qq427 qq408)
     have qq431 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq428 qq430
     have qq432 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq411 qq423 qq431
     have qq433 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq373 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     let qq434 := RankCircuits.Cash.Proof.node qq424 qq382
     have qq435 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq382 qq424) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq407 qq434)
     let qq436 := RankCircuits.Cash.Proof.node qq407 qq434
     have qq437 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq433 qq435 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq436)
     let qq438 := RankCircuits.Cash.Proof.node qq384 qq408
     have qq439 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq437 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq384 qq408) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq436 qq438)
     let qq440 := RankCircuits.Cash.Proof.node qq389 qq429
     have qq441 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq389 qq429) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq440 qq390)
     have qq442 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq440 qq390) (RankCircuits.Cash.Proof.node qq436 qq438)
     have qq443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq441 qq439 qq442
     have qq444 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq393 qq432 qq443
     have qq445 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq8 0)
     have qq446 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq447 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq8) qq446
     let qq448 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq10
     have qq449 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq76) qq447 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq248 qq448)
     have qq450 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq449 qq445
     have qq451 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq397 rfl
     have qq452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq246 rfl
     have qq453 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq403) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq97)
     have qq454 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq451 qq452 qq453
     have qq455 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq450 qq29 qq454
     have qq456 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq97) (@Eq.refl Bool true)
     have qq457 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq403) rfl
     let qq458 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq403
     have qq459 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq456 qq457 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq98 qq458)
     have qq460 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq455 qq56 qq459
     have qq461 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999949000000, 0, 0⟩) rfl
     have qq462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) (RankCircuits.Cash.Proof.preB q _ _ _ 1 1 qq30) rfl
     have qq464 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq27 (RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq272)
     have qq465 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq462 qq463 qq464
     have qq466 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq29 qq62 qq465
     have qq467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999949000000, 0, 0⟩) (⟨0, 999949000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999949000000, 0, 0⟩) (⟨999949000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq469 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq467 qq468 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq470 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq466 qq461 qq469
     have qq471 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999950, 0, 0⟩) (⟨999950, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq472 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq22 qq139 qq471
     have qq473 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq470 qq472 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq474 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq460 qq473 (@RankCircuits.Cash.Proof.both ℝ _ qq98 qq458 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ qq98 _ _
       (@RankCircuits.Cash.Proof.ajs ℝ _ qq98 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ qq458 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
     have qq475 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq390 (RankCircuits.Cash.Proof.leaf ⟨0, 999949000000000000, 0⟩ qq272)
     let qq476 := RankCircuits.Cash.Proof.node qq390 (RankCircuits.Cash.Proof.leaf ⟨0, 999949000000000000, 0⟩ qq272)
     have qq477 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq475 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq476 qq98)
     let qq478 := RankCircuits.Cash.Proof.leaf ⟨999950, 0, 0⟩ qq19
     let qq479 := RankCircuits.Cash.Proof.node qq476 qq98
     have qq480 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq477 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq478 qq479)
     let qq481 := RankCircuits.Cash.Proof.node qq478 qq479
     have qq482 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq480 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq440 qq481)
     have qq483 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq403 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq484 := @RankCircuits.Cash.Proof.left0 ℝ _ qq407 qq434 qq458 RankCircuits.Cash.Proof.z qq434 qq483 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq434)
     have qq485 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨1000000, 0, 0⟩) (⟨999949000000, 0, 0⟩) (⟨999950000000, 0, 0⟩) rfl
     let qq486 := RankCircuits.Cash.Proof.leaf ⟨999950000000, 0, 0⟩ qq26
     let qq487 := RankCircuits.Cash.Proof.node qq384 qq486
     have qq488 := @RankCircuits.Cash.Proof.left1 ℝ _ qq384 qq408 (RankCircuits.Cash.Proof.leaf ⟨999949000000, 0, 0⟩ qq26) qq486 qq487 qq485 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq384 qq486)
     have qq489 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq484 qq488 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq434 qq487)
     have qq490 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq440 qq481) (RankCircuits.Cash.Proof.node qq434 qq487)
     have qq491 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq482 qq489 qq490
     have qq492 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq444 qq474 qq491
     have qq493 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq163 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq494 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq36 (⟨999949000000000000000000000000, 0, 0⟩) (⟨0, 999949000000000000000000000000, 0⟩) rfl
     have qq495 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq493 qq494 qq17
     have qq496 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨0, 999950, 0⟩) (⟨999950, 0, 0⟩) rfl
     have qq497 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq97 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq498 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq156 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq499 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq272 (⟨999949000000000000, 0, 0⟩) (⟨0, 999949000000000000, 0⟩) rfl
     have qq500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq498 qq499 qq17
     have qq501 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq500 qq497 qq17
     have qq502 := @RankCircuits.Cash.Proof.both ℝ _ qq303 qq304 qq478 qq479 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq496 qq501 qq17
     have qq503 := @RankCircuits.Cash.Proof.both ℝ _ qq213 qq306 qq440 qq481 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq495 qq502 qq17
     have qq504 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq275 (⟨0, 999949000000000000000000, 0⟩) (⟨999949000000000000000000, 0, 0⟩) rfl
     have qq505 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq178 (⟨0, 50000000, 0⟩) (⟨50000000, 0, 0⟩) rfl
     have qq506 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq504 qq505 qq17
     have qq507 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq180 (⟨0, 50000000, 0⟩) (⟨50000000, 0, 0⟩) rfl
     have qq508 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨0, 999950000000, 0⟩) (⟨999950000000, 0, 0⟩) rfl
     have qq509 := @RankCircuits.Cash.Proof.left1 ℝ _ qq248 qq231 qq486 RankCircuits.Cash.Proof.z qq248 qq508 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq248)
     have qq510 := @RankCircuits.Cash.Proof.both ℝ _ qq207 qq312 qq384 qq486 RankCircuits.Cash.Proof.z qq248 qq248 qq507 qq509 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq248)
     have qq511 := @RankCircuits.Cash.Proof.both ℝ _ qq309 qq315 qq434 qq487 RankCircuits.Cash.Proof.z qq248 qq248 qq506 qq510 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq248)
     have qq512 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq503 qq511 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq248)
     have qq513 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq318 qq492 qq512
     have qq514 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq77 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq516 := fun (qq123 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq85) => have qq515 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq123 qq513 qq514 :);
       (RankCircuits.Cash.Proof.hfalse qq515 :)
     have qq517 := Or.resolve_right (Or.imp qq117 qq121 (And.right qq122)) qq516
     have qq518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq10) rfl
     have qq519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq77) rfl
     have qq520 := @RankCircuits.Cash.Proof.mulL ℝ _ qq11 qq85 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq448 qq248 (RankCircuits.Cash.Proof.node qq448 qq248) qq518 qq519
       (@RankCircuits.Cash.Proof.aj ℝ qq4 qq448 qq248)
     have qq521 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq95 rfl
     have qq522 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq87 rfl
     have qq523 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR b _ _ _ 1 qq87) rfl
     let qq524 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq90
     let qq525 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq92
     have qq526 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq522 qq523 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq524 qq525)
     have qq527 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node qq525 qq524) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq97)
     have qq528 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq526 qq521 qq527
     have qq530 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq97) rfl
     have qq531 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq92) (@Eq.refl Bool true)
     have qq532 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq90) (@Eq.refl Bool true)
     let qq533 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq92
     let qq534 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq90
     have qq535 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq531 qq532 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq533 qq534)
     have qq536 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq249 (RankCircuits.Cash.Proof.node qq533 qq534)
     have qq537 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq530 qq535 qq536
     have qq539 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26) rfl
     have qq540 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 100) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq539
     have qq541 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
     have qq542 := RankCircuits.Cash.Proof.normNeg _ _ _ qq540 qq541
     have qq543 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq26)
     have qq544 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq542 qq543
     have qq545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 0⟩) (⟨0, 100, 0⟩) qq148 rfl
     have qq546 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq326 qq545 (@RankCircuits.Cash.Proof.ajs ℝ _ qq335 _)
     have qq547 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq544 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 x) qq546
     let qq548 := RankCircuits.Cash.Proof.pre qq64 1 RankCircuits.Cash.Proof.eps
     have qq549 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq548 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq550 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq64) qq549
     let qq551 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq548
     let qq552 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq156
     let qq553 := RankCircuits.Cash.Proof.node qq335 qq551
     have qq554 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq335 qq551) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq552 qq553)
     have qq555 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq547 qq550 qq554
     let qq556 : ℝ := Int.cast qq63
     have qq557 := @And.left (qq556 ≤ qq3) (qq3 < qq556 + 1) (RankCircuits.Cash.Rules.realFloor qq3)
     have qq558 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq555 qq557
     have qq559 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨49000000000000, 0, 0⟩) rfl
     have qq560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000000000, 0, 0⟩) (⟨49000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨49000000000000, 0, 0⟩) (⟨0, 49000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq560 qq561 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq563 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq278 qq559 qq562
     have qq564 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨49000000000000, 0, 0⟩ qq272) qq552
     let qq565 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000000000000000, 0⟩ qq275
     let qq566 := RankCircuits.Cash.Proof.node qq552 (RankCircuits.Cash.Proof.leaf ⟨49000000000000, 0, 0⟩ qq272)
     have qq567 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq566 (RankCircuits.Cash.Proof.node qq565 qq553)
     have qq568 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq564 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq565 qq553) qq567
     have qq569 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq563 qq558 qq568
     have qq571 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq572 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq66
     have qq573 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq65 qq70 qq572 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq65) qq571
     let qq574 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq548
     have qq575 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq64) qq573 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq574 qq572)
     have qq577 := fun (qq570 : qq65 = qq64) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq575 qq570
     have qq579 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq573 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq572)
     have qq581 := fun (qq578 : qq65 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq579 qq578
     have qq582 := And.right (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq64 0)
     have qq584 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq17
     have qq585 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq65) qq584 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq70)
     have qq586 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq585 (And.left qq582)
     have qq587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq66) (@Eq.refl Bool true)
     have qq588 := RankCircuits.Cash.Proof.preL qq65 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq26)
     have qq589 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) (⟨0, 1000000, 0⟩) qq588 rfl
     have qq590 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq59 qq70 qq70 qq91 (RankCircuits.Cash.Proof.node qq70 qq91) qq587 qq589 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq70 qq91)
     have qq591 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq586 qq62 qq590
     have qq592 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999899000000000000, 0, 0⟩) rfl
     have qq593 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999899000000000000, 0, 0⟩) (⟨999899000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq594 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999899000000000000, 0, 0⟩) (⟨0, 999899000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq595 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq593 qq594 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq596 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq278 qq592 qq595
     let qq597 := RankCircuits.Cash.Proof.leaf ⟨999899000000000000, 0, 0⟩ qq272
     let qq598 := RankCircuits.Cash.Proof.leaf ⟨0, 999899000000000000000000, 0⟩ qq275
     let qq599 := RankCircuits.Cash.Proof.node qq598 qq91
     have qq600 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq70 qq597) qq599
     have qq601 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq597 qq70) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq598 qq91) qq600
     have qq602 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq596 qq591 qq601
     have qq603 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999899000000000000000000000000, 0, 0⟩) rfl
     have qq604 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999899000000000000000000000000, 0, 0⟩) (⟨999899000000000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq605 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq34 qq603 qq604
     let qq606 := RankCircuits.Cash.Proof.leaf ⟨999899000000000000000000000000, 0, 0⟩ qq36
     let qq607 := RankCircuits.Cash.Proof.node qq606 qq70
     have qq608 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq606 qq70) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq607 qq597)
     let qq609 := RankCircuits.Cash.Proof.node qq607 qq597
     have qq610 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq608 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq609 qq599)
     have qq611 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq605 qq602 qq610
     have qq612 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq574 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq613 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq64) (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq612
     have qq614 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq156 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq615 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq614 qq344 qq17
     have qq616 := RankCircuits.Cash.Proof.normNeg _ _ _ qq547 qq615
     let qq617 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq147
     let qq618 := RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq156
     have qq619 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq618
     have qq620 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq618) (RankCircuits.Cash.Proof.node qq617 qq574)
     have qq621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq619 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq574 qq617) qq620
     have qq622 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq613 qq616 qq621
     have qq623 := And.right (RankCircuits.Cash.Rules.realFloor qq3)
     have qq624 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq622 qq623
     have qq625 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq148 rfl
     have qq626 := @RankCircuits.Cash.Proof.preL ℝ _ q RankCircuits.Cash.Proof.eps qq548 qq548 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq548)
     have qq627 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq626 (@Eq.refl Bool true)
     let qq628 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq156
     let qq629 := RankCircuits.Cash.Proof.pre q 1 qq548
     let qq630 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq629
     have qq631 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq625 qq627 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq628 qq630)
     have qq632 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) qq172 rfl
     have qq633 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq462 qq632 (@RankCircuits.Cash.Proof.ajs ℝ _ qq27 _)
     have qq634 := @RankCircuits.Cash.Proof.ajs ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq178) qq27) (RankCircuits.Cash.Proof.node qq628 qq630)
     have qq635 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq633 qq631 qq634
     have qq636 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq624 qq635
     have qq637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq638 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq629) (@Eq.refl Bool true)
     let qq639 := RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ qq629
     have qq640 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq637 qq638 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq390 qq639)
     have qq641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq178) rfl
     have qq642 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq641 qq124 (@RankCircuits.Cash.Proof.aj ℝ _ _ qq408)
     let qq643 := RankCircuits.Cash.Proof.node qq390 qq639
     let qq644 := RankCircuits.Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq178
     have qq645 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq643 (RankCircuits.Cash.Proof.node qq644 qq408)
     have qq646 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq640 qq642 qq645
     have qq647 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq636 qq56 qq646
     have qq648 := And.left (@RankCircuits.Cash.Rules.max_rule ℝ qq4 qq64 0)
     have qq649 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq65 qq64 qq70 qq551 _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq65) qq550
       (@RankCircuits.Cash.Proof.aj ℝ _ qq70 qq551)) qq648
     have qq650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq588 rfl
     have qq651 := @RankCircuits.Cash.Proof.preR ℝ _ q qq548 RankCircuits.Cash.Proof.eps qq548 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548)
     have qq652 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq651 (@Eq.refl Bool true)
     have qq653 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq524 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq629)
     have qq654 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq650 qq652 qq653
     have qq655 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq649 qq29 qq654
     have qq656 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq629) rfl
     let qq657 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000, 0⟩ qq629
     have qq658 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq656 qq532 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq657 qq534)
     have qq659 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq655 qq56 qq658
     have qq660 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1000000000000, 0, 0⟩) rfl
     have qq661 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq30 rfl
     have qq662 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     let qq663 := RankCircuits.Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq26
     have qq664 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq663
     have qq665 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq661 qq662 qq664
     have qq666 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq55 qq660 qq665
     have qq667 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq657
     have qq668 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq657) (RankCircuits.Cash.Proof.node qq534 qq663)
     have qq669 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq667 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq663 qq534) qq668
     have qq670 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq666 qq659 qq669
     have qq671 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq629 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq672 := @RankCircuits.Cash.Proof.left1 ℝ _ qq390 qq639 qq657 RankCircuits.Cash.Proof.z qq390 qq671 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq390)
     have qq673 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq390
     let qq674 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq390
     have qq675 := @RankCircuits.Cash.Proof.right1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq657 qq643 qq390 qq674 qq672 qq673
     have qq676 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨1000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (⟨0, 999999000000, 0⟩) rfl
     let qq677 := RankCircuits.Cash.Proof.leaf ⟨0, 999999000000, 0⟩ qq26
     let qq678 := RankCircuits.Cash.Proof.node qq534 qq677
     have qq679 := @RankCircuits.Cash.Proof.right1 ℝ _ qq534 qq663 qq408 qq677 qq678 qq676 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq534 qq677)
     have qq680 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq679 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq644 qq678)
     have qq681 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq674 (RankCircuits.Cash.Proof.node qq644 qq678)
     have qq682 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq675 qq680 qq681
     have qq683 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq647 qq670 qq682
     have qq684 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq685 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1000000, 0⟩) qq172 rfl
     have qq686 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq684 qq685 (@RankCircuits.Cash.Proof.ajs ℝ _ qq408 _)
     have qq687 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq166) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
       ⟨0, 1000000, 0⟩ qq178) qq408)
     have qq688 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq162 qq686 qq687
     have qq689 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq62 qq154 qq688
     have qq690 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨100, 0, 0⟩) rfl
     have qq691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) qq30 rfl
     have qq692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq693 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq618
     have qq694 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq691 qq692 qq693
     have qq695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq178) rfl
     have qq696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq697 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq695 qq696 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq698 := RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq178
     let qq699 := RankCircuits.Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq26
     have qq700 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq618) (RankCircuits.Cash.Proof.node qq698 qq699)
     have qq701 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq694 qq697 qq700
     have qq702 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq689 qq690 qq701
     have qq703 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999899000000000000000000, 0, 0⟩) rfl
     have qq704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999899000000000000000000, 0, 0⟩) (⟨0, 999899000000000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq705 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999899000000000000000000, 0, 0⟩) (⟨999899000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq706 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq704 qq705 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq707 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq418 qq703 qq706
     let qq708 := RankCircuits.Cash.Proof.leaf ⟨0, 999899000000000000000000000000, 0⟩ qq36
     have qq709 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq708 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps)
     let qq710 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq708
     have qq711 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq709 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq710 qq618)
     let qq712 := RankCircuits.Cash.Proof.leaf ⟨999899000000000000000000, 0, 0⟩ qq275
     let qq713 := RankCircuits.Cash.Proof.node qq712 qq698
     have qq714 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq712 qq698) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq713 qq699)
     have qq715 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq710 qq618) (RankCircuits.Cash.Proof.node qq713 qq699)
     have qq716 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq711 qq714 qq715
     have qq717 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq707 qq702 qq716
     have qq718 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq156 (⟨0, 1000000, 0⟩) (⟨100, 0, 0⟩) (⟨0, 999900, 0⟩) rfl
     have qq719 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 100, 0⟩) (⟨999900, 0, 0⟩) rfl
     have qq720 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq708
     let qq721 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq708
     have qq722 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ RankCircuits.Cash.Proof.eps) qq708 (RankCircuits.Cash.Proof.leaf ⟨1000000, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨999900, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq721 qq719 qq720
     let qq723 := RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ qq156
     have qq724 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq722 qq718 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq721 qq723)
     have qq725 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq178 (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) rfl
     have qq726 := @RankCircuits.Cash.Proof.right1 ℝ _ qq712 qq698 qq644 RankCircuits.Cash.Proof.z qq712 qq725 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq712)
     have qq727 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq26 (⟨0, 999999000000, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 999899000000, 0⟩) rfl
     let qq728 := RankCircuits.Cash.Proof.leaf ⟨0, 999899000000, 0⟩ qq26
     let qq729 := RankCircuits.Cash.Proof.node qq534 qq728
     have qq730 := @RankCircuits.Cash.Proof.left1 ℝ _ qq534 qq677 qq699 qq728 qq729 qq727 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq534 qq728)
     have qq731 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq726 qq730 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq712 qq729)
     have qq732 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq721 qq723) (RankCircuits.Cash.Proof.node qq712 qq729)
     have qq733 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq724 qq731 qq732
     have qq734 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq683 qq717 qq733
     have qq735 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999899000000, 0, 0⟩) rfl
     have qq736 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨999899000000, 0, 0⟩) (⟨0, 999899000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq737 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999899000000, 0, 0⟩) (⟨999899000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     have qq738 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq736 qq737 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq739 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq466 qq735 qq738
     have qq740 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨999900, 0, 0⟩) rfl
     have qq741 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999900, 0, 0⟩) (⟨0, 999900, 0⟩) qq30 rfl
     have qq742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999900, 0, 0⟩) (⟨999900, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq743 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq741 qq742 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq744 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq154 qq740 qq743
     let qq745 := RankCircuits.Cash.Proof.leaf ⟨0, 999899000000000000, 0⟩ qq272
     let qq746 := RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ qq156
     let qq747 := RankCircuits.Cash.Proof.node qq746 qq745
     have qq748 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ RankCircuits.Cash.Proof.eps) qq747
     have qq749 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq745 qq746) qq748
     let qq750 := RankCircuits.Cash.Proof.leaf ⟨999899000000, 0, 0⟩ qq26
     have qq751 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ RankCircuits.Cash.Proof.eps) qq747) qq750
     have qq752 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq749 qq751
     have qq753 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq739 qq744 qq752
     have qq754 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨999900, 0, 0⟩) (⟨0, 999900, 0⟩) rfl
     have qq755 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨999900, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq708 (RankCircuits.Cash.Proof.leaf
       ⟨0, 999900, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq708 qq754 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq708)
     have qq756 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq156 (⟨0, 999900, 0⟩) (⟨999900, 0, 0⟩) rfl
     have qq757 := @RankCircuits.Cash.Proof.right0 ℝ _ qq746 qq745 qq723 RankCircuits.Cash.Proof.z qq745 qq756 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq745)
     let qq758 := RankCircuits.Cash.Proof.node qq708 qq745
     have qq759 := @RankCircuits.Cash.Proof.both ℝ _ qq721 qq723 (RankCircuits.Cash.Proof.leaf ⟨0, 999900, 0⟩ RankCircuits.Cash.Proof.eps) qq747 qq708 qq745 qq758 qq755 qq757 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq708 qq745)
     have qq760 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨0, 999899000000, 0⟩) (⟨999899000000, 0, 0⟩) rfl
     have qq761 := @RankCircuits.Cash.Proof.left1 ℝ _ qq534 qq728 qq750 RankCircuits.Cash.Proof.z qq534 qq760 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq534)
     let qq762 := RankCircuits.Cash.Proof.node qq712 qq534
     have qq763 := @RankCircuits.Cash.Proof.left1 ℝ _ qq712 qq729 qq750 qq534 qq762 qq761 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq712 qq534)
     have qq764 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq759 qq763 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq758 qq762)
     have qq765 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq734 qq753 qq764
     have qq766 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq36 (⟨999899000000000000000000000000, 0, 0⟩) (⟨0, 999899000000000000000000000000, 0⟩) rfl
     have qq767 := @RankCircuits.Cash.Proof.left0 ℝ _ qq606 qq70 qq708 RankCircuits.Cash.Proof.z qq70 qq766 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq70)
     have qq768 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq272 (⟨999899000000000000, 0, 0⟩) (⟨0, 999899000000000000, 0⟩) rfl
     have qq769 := @RankCircuits.Cash.Proof.both ℝ _ qq607 qq597 qq708 qq745 qq70 RankCircuits.Cash.Proof.z qq70 qq767 qq768 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq70)
     have qq770 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq275 (⟨0, 999899000000000000000000, 0⟩) (⟨999899000000000000000000, 0, 0⟩) rfl
     have qq771 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq90 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq772 := @RankCircuits.Cash.Proof.both ℝ _ qq598 qq91 qq712 qq534 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq770 qq771 qq17
     have qq773 := @RankCircuits.Cash.Proof.both ℝ _ qq609 qq599 qq758 qq762 qq70 RankCircuits.Cash.Proof.z qq70 qq769 qq772 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq70)
     have qq774 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq611 qq765 qq773
     have qq775 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq66 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq777 := fun (qq583 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq572) => have qq776 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq583 qq774 qq775 :);
       (RankCircuits.Cash.Proof.hfalse qq776 :)
     have qq778 := Or.resolve_right (Or.imp qq577 qq581 (And.right qq582)) qq777
     have qq779 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq66) rfl
     have qq780 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548) rfl
     have qq781 := @RankCircuits.Cash.Proof.mulL ℝ _ qq572 qq574 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq70 qq551 (RankCircuits.Cash.Proof.node qq70 qq551) qq779 qq780
       (@RankCircuits.Cash.Proof.aj ℝ qq4 qq70 qq551)
     have qq782 := RankCircuits.Cash.Proof.preR b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq66)
     have qq783 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq782 rfl
     have qq784 := @RankCircuits.Cash.Proof.mulR ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq20 qq70 qq70 qq72 qq83 qq587 qq783 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq70 qq72)
     have qq785 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548) rfl
     have qq786 := RankCircuits.Cash.Proof.preR b _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548)
     have qq787 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq786 rfl
     let qq788 := RankCircuits.Cash.Proof.pre b 1 qq548
     let qq789 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq788
     have qq790 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq785 qq787 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq551 qq789)
     have qq791 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq83 (RankCircuits.Cash.Proof.node qq789 qq551)
     have qq792 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq784 qq790 qq791
     have qq793 := RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq778 qq781) qq792
     have qq794 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq66) rfl
     have qq795 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq71) (@Eq.refl Bool true)
     let qq796 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq71
     have qq797 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq794 qq795 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq572 qq796)
     have qq798 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq788) (@Eq.refl Bool true)
     have qq799 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548) rfl
     let qq800 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq788
     have qq801 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq798 qq799 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq800 qq574)
     have qq802 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq572 qq796) (RankCircuits.Cash.Proof.node qq800 qq574)
     have qq803 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq797 qq801 qq802
     let qq804 := RankCircuits.Cash.Proof.node qq796 qq566
     have qq805 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq566 qq796) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq572 qq804)
     have qq806 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq548 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq807 := @RankCircuits.Cash.Proof.left1 ℝ _ qq335 qq551 qq574 RankCircuits.Cash.Proof.z qq335 qq806 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq335)
     let qq808 := RankCircuits.Cash.Proof.node qq565 qq800
     have qq809 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq565 qq800) qq807 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq808 qq335)
     let qq810 := RankCircuits.Cash.Proof.node qq808 qq335
     have qq811 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq572 qq804) qq810
     have qq812 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq805 qq809 qq811
     have qq813 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq569 (RankCircuits.Cash.Proof.heqMul _ _ _ qq793 qq803) qq812
     let qq814 := RankCircuits.Cash.Proof.node qq566 qq249
     have qq815 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq249 qq566) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq796 qq814)
     let qq816 := RankCircuits.Cash.Proof.node qq796 qq814
     have qq817 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq815 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq572 qq816)
     let qq818 := RankCircuits.Cash.Proof.node qq533 qq808
     let qq819 := RankCircuits.Cash.Proof.node qq534 qq335
     have qq820 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq533 qq808) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq534 qq335) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq818 qq819)
     have qq821 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq572 qq816) (RankCircuits.Cash.Proof.node qq818 qq819)
     have qq822 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq817 qq820 qq821
     let qq824 := RankCircuits.Cash.Proof.node qq814 qq448
     have qq825 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq448 qq814) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq796 qq824)
     let qq826 := RankCircuits.Cash.Proof.node qq796 qq824
     have qq827 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq825 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq572 qq826)
     let qq828 := RankCircuits.Cash.Proof.node qq248 qq335
     have qq829 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq248 qq335) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq534 qq828)
     let qq830 := RankCircuits.Cash.Proof.node qq534 qq828
     have qq831 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq829 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq818 qq830)
     have qq832 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq572 qq826) (RankCircuits.Cash.Proof.node qq818 qq830)
     have qq833 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq827 qq831 qq832
     have qq835 := @RankCircuits.Cash.Proof.left1 ℝ _ qq107 qq70 qq572 RankCircuits.Cash.Proof.z qq107 qq571 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq107)
     have qq836 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq837 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq97 (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have qq838 := @RankCircuits.Cash.Proof.right1 ℝ _ qq566 qq249 qq98 RankCircuits.Cash.Proof.z qq566 qq837 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq566)
     let qq839 := RankCircuits.Cash.Proof.node qq566 qq448
     have qq840 := @RankCircuits.Cash.Proof.right0 ℝ _ qq814 qq448 qq98 qq566 qq839 qq838 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq566 qq448)
     have qq841 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq840 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq104 qq839)
     let qq842 := RankCircuits.Cash.Proof.node qq104 qq839
     have qq843 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq836 qq841 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq842)
     let qq844 := RankCircuits.Cash.Proof.node qq107 qq842
     have qq845 := @RankCircuits.Cash.Proof.both ℝ _ qq108 qq109 qq572 qq826 qq107 qq842 qq844 qq835 qq843 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq107 qq842)
     have qq846 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq92 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have qq847 := @RankCircuits.Cash.Proof.right0 ℝ _ qq533 qq808 qq93 RankCircuits.Cash.Proof.z qq808 qq846 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq808)
     have qq848 := @RankCircuits.Cash.Proof.right0 ℝ _ qq248 qq335 qq85 RankCircuits.Cash.Proof.z qq335 qq514 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq335)
     have qq849 := @RankCircuits.Cash.Proof.both ℝ _ qq91 qq85 qq534 qq828 RankCircuits.Cash.Proof.z qq335 qq335 qq771 qq848 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq335)
     have qq850 := @RankCircuits.Cash.Proof.both ℝ _ qq93 qq111 qq818 qq830 qq808 qq335 qq810 qq847 qq849 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq808 qq335)
     have qq851 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq845 qq850 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq844 qq810)
     have qq853 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨49000000, 0, 0⟩) rfl
     have qq854 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨49000000, 0, 0⟩) (⟨49, 0, 0⟩) qq30 rfl
     have qq855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49000000, 0, 0⟩) (⟨0, 49000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     let qq856 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000, 0⟩ qq26
     have qq857 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq856
     have qq858 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq854 qq855 qq857
     have qq859 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq55 qq853 qq858
     have qq860 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨49000000000000000000, 0, 0⟩) rfl
     have qq861 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨49000000000000000000, 0, 0⟩) (⟨0, 49000000000000000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq36) rfl
     have qq862 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000000000000000, 0, 0⟩) (⟨49000000000000000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq275) rfl
     have qq863 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq861 qq862 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq864 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq418 qq860 qq863
     let qq865 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000000000000000000000, 0⟩ qq36
     have qq866 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq865
     let qq867 := RankCircuits.Cash.Proof.leaf ⟨49000000000000000000, 0, 0⟩ qq275
     have qq868 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq865) (RankCircuits.Cash.Proof.node qq867 qq856)
     have qq869 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq866 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq856 qq867) qq868
     have qq870 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq859 qq864 qq869
     have qq871 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq126 qq154 qq170
     have qq872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) qq30 rfl
     have qq873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq163) rfl
     have qq874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq872 qq873 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     have qq875 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq19) rfl
     have qq876 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq877 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq875 qq876 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
     let qq878 := RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq163
     let qq879 := RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ qq19
     let qq880 := RankCircuits.Cash.Proof.leaf ⟨50, 0, 0⟩ qq156
     have qq881 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq878) (RankCircuits.Cash.Proof.node qq879 qq880)
     have qq882 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq874 qq877 qq881
     have qq883 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq871 qq23 qq882
     have qq884 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 99⟩) rfl
     have qq885 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq156) rfl
     have qq886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq147) rfl
     have qq887 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq548) rfl
     let qq888 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 99⟩ qq548
     have qq889 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ qq147) qq888
     have qq890 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq886 qq887 qq889
     have qq891 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq628 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ qq147) qq888)
     have qq892 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq885 qq890 qq891
     have qq893 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq558 qq884 qq892
     have qq894 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq157 rfl
     have qq895 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) qq327 rfl
     have qq896 := RankCircuits.Cash.Proof.preL b _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq548)
     have qq897 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 99⟩) (⟨0, 1, 99⟩) qq896 rfl
     let qq898 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ qq333
     let qq899 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 99⟩ qq788
     have qq900 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq895 qq897 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq898 qq899)
     have qq901 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq163) (RankCircuits.Cash.Proof.node qq899 qq898)
     have qq902 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq894 qq900 qq901
     have qq903 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq22 qq893 qq902
     have qq904 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq163) rfl
     have qq905 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 99⟩) (⟨100, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq788) rfl
     have qq906 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq333) rfl
     let qq907 := RankCircuits.Cash.Proof.node qq789 qq334
     have qq908 := @RankCircuits.Cash.Proof.mulL ℝ _ qq899 qq898 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq789 qq334 qq907 qq905 qq906 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq789 qq334)
     let qq909 := RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq163
     have qq910 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq904 qq908 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq909 qq907)
     have qq911 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq903 qq690 qq910
     have qq912 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1000000, 0⟩) (⟨49000000, 0, 0⟩) (⟨0, 49000000000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq272) rfl
     have qq913 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49000000, 0, 0⟩) (⟨49000000, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq26) rfl
     let qq914 := RankCircuits.Cash.Proof.leaf ⟨0, 49000000000000, 0⟩ qq272
     let qq915 := RankCircuits.Cash.Proof.leaf ⟨49000000, 0, 0⟩ qq26
     have qq916 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq912 qq913 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq914 qq915)
     have qq917 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq466 qq853 qq916
     let qq918 := RankCircuits.Cash.Proof.node qq907 qq915
     have qq919 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq909 qq914) qq918
     have qq920 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq914 qq909) (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq915 qq907) qq919
     have qq921 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq917 qq911 qq920
     have qq922 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq163 (⟨50, 0, 0⟩) (⟨0, 100, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq923 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq336
     let qq924 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq336
     have qq925 := @RankCircuits.Cash.Proof.left1 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq878 qq909 qq336 qq924 qq922 qq923
     let qq926 := RankCircuits.Cash.Proof.node qq880 qq914
     have qq927 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq880 qq914) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq879 qq926)
     let qq928 := RankCircuits.Cash.Proof.node qq879 qq926
     have qq929 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq925 qq927 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq924 qq928)
     have qq930 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq924 qq928) qq918
     have qq931 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq929 qq930
     have qq932 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq883 qq921 qq931
     have qq933 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq163 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq934 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq935 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq933 qq934
     have qq936 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq156 (⟨50, 0, 0⟩) (⟨50, 0, 0⟩) (⟨100, 0, 0⟩) rfl
     let qq937 := RankCircuits.Cash.Proof.node qq618 qq914
     have qq938 := @RankCircuits.Cash.Proof.right0 ℝ _ qq880 qq914 qq880 qq618 qq937 qq936 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq618 qq914)
     have qq939 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq938 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq879 qq937)
     let qq940 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq5
     let qq941 := RankCircuits.Cash.Proof.node qq879 qq937
     have qq942 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq939 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq940 qq941)
     let qq943 := RankCircuits.Cash.Proof.node qq940 qq941
     have qq944 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq943
     have qq945 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq935 qq942 qq944
     have qq946 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq333 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq947 := @RankCircuits.Cash.Proof.right1 ℝ _ qq789 qq334 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq333) RankCircuits.Cash.Proof.z qq789 qq946 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq789)
     let qq948 := RankCircuits.Cash.Proof.node qq915 qq617
     have qq949 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq947 (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq617 qq915) (@RankCircuits.Cash.Proof.aj ℝ qq4 qq789 qq948)
     have qq950 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) qq943) (RankCircuits.Cash.Proof.node qq789 qq948)
     have qq951 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq945 qq949 qq950
     have qq952 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq349 qq932 qq951
     have qq953 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨49, 0, 0⟩) (⟨0, 50, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq954 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq865
     let qq955 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq865
     have qq956 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨49, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq865 (RankCircuits.Cash.Proof.leaf ⟨0, 50, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq955 qq953 qq954
     have qq957 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq956 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq955 qq943)
     have qq958 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq26 (⟨0, 49000000, 0⟩) (⟨49000000, 0, 0⟩) rfl
     have qq959 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq958 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq617)
     let qq960 := RankCircuits.Cash.Proof.node qq867 qq789
     have qq961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq4 qq867 qq789) qq959 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq960 qq617)
     let qq962 := RankCircuits.Cash.Proof.node qq955 qq943
     let qq963 := RankCircuits.Cash.Proof.node qq960 qq617
     have qq964 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq957 qq961 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq962 qq963)
     have qq965 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ qq870 qq952 qq964
     have qq966 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq36 (⟨49000000000000000000000000, 0, 0⟩) (⟨0, 49000000000000000000000000, 0⟩) rfl
     have qq967 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq968 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ qq966 qq967
     have qq969 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq19 (⟨50, 0, 0⟩) (⟨0, 50, 0⟩) rfl
     have qq970 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq272 (⟨49000000000000, 0, 0⟩) (⟨0, 49000000000000, 0⟩) rfl
     have qq971 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq614 qq970 qq17
     have qq972 := @RankCircuits.Cash.Proof.left0 ℝ _ qq566 qq448 qq937 RankCircuits.Cash.Proof.z qq448 qq971 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq448)
     have qq973 := @RankCircuits.Cash.Proof.both ℝ _ qq104 qq839 qq879 qq937 RankCircuits.Cash.Proof.z qq448 qq448 qq969 qq972 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq448)
     let qq974 := RankCircuits.Cash.Proof.node qq940 qq448
     have qq975 := @RankCircuits.Cash.Proof.right1 ℝ _ qq940 qq941 qq842 qq448 qq974 qq973 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq940 qq448)
     have qq976 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq974
     let qq977 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq974
     have qq978 := @RankCircuits.Cash.Proof.both ℝ _ qq107 qq842 qq955 qq943 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq974 qq977 qq968 qq975 qq976
     have qq979 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq275 (⟨0, 49000000000000000000, 0⟩) (⟨49000000000000000000, 0, 0⟩) rfl
     have qq980 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq788 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq981 := @RankCircuits.Cash.Proof.both ℝ _ qq565 qq800 qq867 qq789 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq979 qq980 qq17
     have qq982 := @RankCircuits.Cash.Proof.both ℝ _ qq808 qq335 qq960 qq617 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq981 qq344 qq17
     have qq983 := @RankCircuits.Cash.Proof.both ℝ _ qq844 qq810 qq962 qq963 qq977 RankCircuits.Cash.Proof.z qq977 qq978 qq982 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq977)
     have qq986 := fun (qq1 : ¬(1 + b) * Nat.cast ⌊qq3⌋₊ ≤ Nat.cast ⌊y⌋₊) => have qq80 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq79 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
       have qq102 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq62 qq80 qq101 :); have qq103 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq38 qq102
       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ qq70 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ qq70) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :);
       have qq114 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq25 qq103 qq113 :); have qq529 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq29 qq80 qq528 :);
       have qq538 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq529 qq56 qq537 :);
       have qq823 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq538 qq813 qq822 :); have qq834 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _
       (RankCircuits.Cash.Proof.heqMul _ _ _ qq517 qq520) qq823 qq833 :); have qq852 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq114 qq834 qq851 :);
       have qq984 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq852 qq965 qq983 :); have qq985 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq16 qq984
       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ qq974 _ _ _ qq151 (@RankCircuits.Cash.Proof.both ℝ _ _ qq11 qq940 qq448 _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq5 _ _ (@Eq.refl Bool true)) qq446 qq17) qq17) :);
       (RankCircuits.Cash.Proof.hfalse qq985 :)
     exact Classical.byContradiction qq986)

lemma columns {P q D X J : ℝ}
    (hq : 0 < q) (hP : 1 ≤ P) (hbig : 1/q ≤ P)
    (hD : D ≤ P^100) (hJ : 0 ≤ J)
    (h : P^200 * J * 1 ≤ X) :
    J*D ≤ q^3*X := by
  rw [mul_one] at h
  calc
    _ ≤ (P*q)^3*(P^100*J) := by
      rw [mul_comm (P^100)]
      refine (mul_le_mul_of_nonneg_left hD hJ).trans ?_
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ ((div_le_iff₀ hq).mp hbig))
    _ = q^3 * (P^103 * J) := by ring
    _ ≤ q^3 * X := mul_le_mul_of_nonneg_left (le_trans (by gcongr; norm_num) h)
      (by positivity)

lemma fraction {q T d f : ℝ} {n : ℕ}
    (hq : 0 < q) (hq' : q ≤ 1/10^6)
    (hf : 0 < f) (hn : n ≤ 12)
    (h : (1 - 3*q)*f ≤ T*d) :
    (1 - 50*q)*f^n ≤ (1-q)*T^n*d^n := by
  have nstep : 1 - 36*q ≤ (1-3*q)^n := by
    rw [sub_eq_add_neg 1 (3*q)]
    exact le_trans (by (set_option backward.isDefEq.respectTransparency false in
                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 34)
                        have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                        let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have qq5 := @RankCircuits.Cash.Proof.sendCmp ℝ qq4 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge n 12 hn
                        have qq6 := @RankCircuits.Cash.Proof.normAtom ℝ qq4 (Nat.cast n)
                        let qq7 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 RankCircuits.Cash.Proof.eps
                        have qq8 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq9 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨12, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                        have qq10 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 12) (RankCircuits.Cash.Proof.normNeg _ _ _ qq6 qq8) qq9
                        have qq11 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 11⟩) rfl
                        have qq12 := @RankCircuits.Cash.Proof.epsL ℝ qq4 RankCircuits.Cash.Proof.eps
                        have qq13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 0⟩) qq12 rfl
                        have qq14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 11⟩) (⟨0, 1, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
                        have qq15 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 11⟩ qq7)
                        have qq16 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq13 qq14 qq15
                        have qq17 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ qq10 qq5) qq11 qq16
                        have qq18 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
                        have qq19 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq18
                        let qq20 := RankCircuits.Cash.Proof.pre q 1 RankCircuits.Cash.Proof.eps
                        have qq21 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq20)
                        have qq22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq19 qq21
                        have qq23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 hq
                        have qq24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20) rfl
                        have qq25 := RankCircuits.Cash.Proof.preL (Nat.cast n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20)
                        have qq26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 11⟩) (⟨1, 0, 0⟩) (⟨0, 1, 11⟩) qq25 rfl
                        have qq27 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq24 qq26 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq28 := RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq17 qq23 qq27
                        have qq29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                        have qq30 := (by norm_num : (@Eq ℝ (1 / 10 ^ 6) (1 * (10 ^ 6)⁻¹) :))
                        have qq31 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 10)
                        have qq32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) qq12 rfl
                        have qq33 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq31 qq32
                        have qq34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) qq12 rfl
                        have qq35 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ qq33 (@RankCircuits.Cash.Proof.normNat ℝ qq4 10) qq34
                        have qq36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) qq12 rfl
                        have qq37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ qq35 qq36
                        have qq38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) qq12 rfl
                        have qq39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) qq12 rfl
                        have qq40 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (RankCircuits.Cash.Proof.invConst _ _ _ qq37 qq38) qq39
                        have qq41 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have qq42 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq41
                        let qq43 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq20
                        have qq44 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 999999⟩ RankCircuits.Cash.Proof.eps) qq43
                        have qq45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans qq30 qq40) qq42 qq44
                        have qq46 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq45 hq'
                        have qq47 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨2000000, 0, 2⟩) rfl
                        have qq48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨2000000, 0, 2⟩) (⟨2, 0, 2⟩) qq12 rfl
                        have qq49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2000000, 0, 2⟩) (⟨0, 2000000, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq20) rfl
                        have qq50 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2000000, 2⟩ qq20)
                        have qq51 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq48 qq49 qq50
                        have qq52 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq46 qq47 qq51
                        have qq53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000, 0, 2⟩) (⟨2000000, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq20) rfl
                        have qq54 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq23 qq47 qq53
                        have qq55 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq20 (⟨0, 2000000, 2⟩) (⟨2000000, 0, 2⟩) rfl
                        have qq56 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ RankCircuits.Cash.Proof.eps)
                        have qq57 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ qq55 qq56
                        have qq58 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq52 qq54 qq57
                        have qq59 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 35⟩) rfl
                        have qq60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨12, 0, 0⟩) (⟨1, 0, 35⟩) (⟨1, 0, 2⟩) qq12 rfl
                        have qq61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 35⟩) (⟨0, 1, 35⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq7) rfl
                        have qq62 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 35⟩ qq7)
                        have qq63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq60 qq61 qq62
                        have qq64 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ qq10 qq5) qq59 qq63
                        have qq65 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨2, 0, 2⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) rfl
                        have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 35⟩ qq7)
                        have qq67 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ qq65 qq66
                        have qq68 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq58 qq64 qq67
                        have qq69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨36, 0, 0⟩) (⟨1, 0, 0⟩) (⟨36, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20) rfl
                        have qq70 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 36) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq69
                        have qq71 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq20 (⟨36, 0, 0⟩) (⟨0, 36, 0⟩) rfl
                        have qq72 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 36, 0⟩ qq20)
                        have qq73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) (RankCircuits.Cash.Proof.normNeg _ _ _ qq70 qq71) qq72
                        have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20) rfl
                        have qq75 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq4 3) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 q) qq74
                        have qq76 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq20 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                        have qq77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 3, 0⟩) qq25 rfl
                        have qq78 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ qq6 (RankCircuits.Cash.Proof.normNeg _ _ _ qq75 qq76) qq77
                        have qq79 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq78 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        let qq81 := RankCircuits.Cash.Proof.pre (Nat.cast n) 1 qq20
                        have qq82 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq81 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                        have qq83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq80 qq82 qq18
                        have qq84 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq73 (RankCircuits.Cash.Proof.normNeg _ _ _ qq79 qq83) (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ qq80
                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                        have qq86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 36, 0⟩) (⟨1, 0, 35⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq20) rfl
                        have qq87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 35⟩) (⟨1, 0, 11⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq81) rfl
                        have qq88 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq86 qq87 (@RankCircuits.Cash.Proof.aj ℝ _ qq43 _)
                        have qq90 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20) rfl
                        have qq91 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq81) rfl
                        have qq92 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq90 qq91 (@RankCircuits.Cash.Proof.aj ℝ _ qq43 _)
                        have qq93 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 35⟩) (⟨0, 1, 0⟩) (⟨1, 0, 35⟩) qq25 rfl
                        have qq94 := RankCircuits.Cash.Proof.preB (Nat.cast n) _ _ _ 1 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq20)
                        have qq95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 35⟩) (⟨1, 0, 11⟩) (⟨0, 1, 431⟩) qq94 rfl
                        have qq96 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq93 qq95 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                        have qq97 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq81 (⟨1, 0, 11⟩) (⟨1, 0, 35⟩) (⟨1, 0, 8⟩) rfl
                        let qq98 := RankCircuits.Cash.Proof.pre (Nat.cast n) 2 qq20
                        let qq99 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 431⟩ qq98
                        have qq100 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.node qq99 qq43) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 8⟩ qq81)
                        have qq101 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ qq4 qq43 qq99) qq97 qq100
                        have qq102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq92 qq96 qq101
                        have qq104 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq18
                        have qq105 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                        have qq106 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq6 qq104 qq105
                        have qq107 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq106 (@RankCircuits.Cash.Rules.natNonneg ℝ qq4 n)
                        have qq108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq25 rfl
                        have qq109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 11⟩) (⟨1, 0, 11⟩) qq94 rfl
                        have qq110 := RankCircuits.Cash.Proof.mulR _ _ _ _ _ _ qq108 qq109 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                        have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 11⟩) (⟨1, 0, 35⟩) (⟨1, 0, 431⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq98) rfl
                        have qq113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 35⟩) (⟨0, 1, 35⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq81) rfl
                        have qq114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq112 qq113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have qq116 := @RankCircuits.Cash.Proof.aLeaf ℝ qq4 qq81 (⟨1, 0, 8⟩) (⟨0, 1, 35⟩) (⟨1, 0, 11⟩) rfl
                        have qq117 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq98 (⟨0, 1, 431⟩) (⟨1, 0, 431⟩) rfl
                        have qq118 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ qq117 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq43)
                        have qq119 := @RankCircuits.Cash.Proof.aj ℝ qq4 qq43 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 11⟩ qq81)
                        have qq120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ qq118 qq116 qq119
                        have qq123 := fun (qq1 : ¬1 - 36 * q ≤ 1 + Nat.cast n * -(3 * q)) => have qq85 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq84 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ qq1) :);
                          have qq89 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ qq85 qq59 qq88 :); have qq103 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq68 qq89 qq102 :);
                          have qq111 := (RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq107 qq89 qq110 :); have qq115 := (RankCircuits.Cash.Proof.hmul RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq111 qq59 qq114 :);
                          have qq121 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq103 qq115 qq120 :);
                          have qq122 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq121 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq43 _ _ _ _ qq41
                          (@RankCircuits.Cash.Proof.cLeaf ℝ _ qq81 _ _ rfl) qq18) :); (RankCircuits.Cash.Proof.hfalse qq122 :)
                        exact Classical.byContradiction qq123)) (one_add_mul_le_pow (by linarith) n)
  rw [mul_assoc, ← mul_pow]
  calc
    _ ≤ ((1-q)*(1-3*q)^n)*f^n := mul_le_mul_of_nonneg_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 48)
                                                                 have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                 have qq9 := fun (qq1 : (¬1 - 50 * q ≤ (1 - q) * (1 - 3 * q) ^ n :)) => have qq4 : (((1 - q) * (1 - 3 * q) ^ n :) : ℝ) < (1 - 50 * q) := ((not_le.mp qq1) :);
                                                                   have qq5 : (((1 - q) * (1 - 3 * q) ^ n :) : ℝ) < (1 - 50 * q) := ((not_le.mp qq1) :); have qq6 : (((1 - q) * (1 - 3 * q) ^ n :) : ℝ) < (1 - 50 * q) := ((not_le.mp qq1) :);
                                                                   have qq7 : (((1 - q) * (1 - 3 * q) ^ n :) : ℝ) < (1 - 50 * q) := ((not_le.mp qq1) :);
                                                                   (lt_irrefl _ (by linear_combination (mul_pos (sub_pos.mpr hq) (sub_pos.mpr hq)) + (111111 / 4000000) * nstep + (1 / 36) * (mul_pos (add_pos_of_nonneg_of_pos (add_nonneg
                                                                                      (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000) (mul_nonneg (sub_nonneg.mpr hq') (le_of_lt (mul_pos (add_pos_of_nonneg_of_pos (mul_nonneg
                                                                                      (by norm_num : (0 : ℝ) ≤ 1000000) (sub_nonneg.mpr hq')) (mul_pos (by norm_num : (0 : ℝ) < 999999) (sub_pos.mpr hq))) (add_pos_of_nonneg_of_pos (add_nonneg
                                                                                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000) (sub_nonneg.mpr hq')) (sub_nonneg.mpr nstep)) (mul_pos (by norm_num : (0 : ℝ) < 999964)
                                                                                      (sub_pos.mpr hq))))))) (mul_nonneg (by norm_num : (0 : ℝ) ≤ (12500009000000 / 9)) (mul_nonneg (sub_nonneg.mpr hq') (le_of_lt (sub_pos.mpr qq4)))))
                                                                                      (mul_nonneg (by norm_num : (0 : ℝ) ≤ (12500000 / 9)) (mul_nonneg (le_of_lt (add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1000000)
                                                                                      (sub_nonneg.mpr hq')) (mul_pos (by norm_num : (0 : ℝ) < 999999) (sub_pos.mpr hq)))) (sub_nonneg.mpr nstep)))) (add_pos (mul_pos
                                                                                      (by norm_num : (0 : ℝ) < (12500000000000 / 9)) (mul_pos (sub_pos.mpr hq) (sub_pos.mpr qq5))) (mul_pos (by norm_num : (0 : ℝ) < (162500450 / 9))
                                                                                      (sub_pos.mpr hq)))) (sub_pos.mpr qq6)) + (1 / 36) * (mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr nstep)) + (250000 / 9) * (mul_pos (sub_pos.mpr hq)
                                                                                      (sub_pos.mpr qq7)) + (13 / 36) * hq : (0 : ℝ) < 0) :)
                                                                 exact Classical.byContradiction qq9)) (by positivity)
    _ ≤ (1-q)*(T*d)^n := by
      rw [mul_assoc, ← mul_pow]
      have hq1 : 0 ≤ 1-q := by (set_option backward.isDefEq.respectTransparency false in
                                have qq4 := fun (qq1 : ¬0 ≤ 1 - q) => have qq2 : ((1 - q) : ℝ) < 0 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination hq' + qq2 : (0 : ℝ) < 0) :)
                                exact Classical.byContradiction qq4)
      have hq3 : 0 ≤ 1-3*q := by (set_option backward.isDefEq.respectTransparency false in
                                  have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                  have qq5 := fun (qq1 : ¬0 ≤ 1 - 3 * q) => have qq3 : ((1 - 3 * q) : ℝ) < 0 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination hq' + (1 / 3) * qq3 : (0 : ℝ) < 0) :)
                                  exact Classical.byContradiction qq5)
      gcongr

lemma rows {q D F X Y b T : ℝ} (hD : 0 < D) (hF : 0 < F)
    (hx : 0 ≤ X) (hb : 0 ≤ b)
    (e : (1-50*q)*F ≤ (1-q)*T*D)
    (h : (1-q)*X*T*(1+b) ≤ Y) :
    (1-50*q)*(1+b)*(X/D) ≤ Y/F := by
  rw [← mul_div_assoc, div_le_div_iff₀ hD hF]
  calc
    _ = ((1-50*q)*F)*(X*(1+b)) := by ring
    _ ≤ ((1-q)*T*D)*(X*(1+b)) := by gcongr
    _ = ((1-q)*X*T*(1+b))*D := by ring
    _ ≤ Y*D := by gcongr

end Grid
end ACT
end OAI.NumberTheory.EllipticRank.Apex
