-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.Cash

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Draw
open Finset

/-- Route p mass (within s) into q mass, not decreasing values.
Handle largest values first; tail comparison means always room. -/
theorem kernel {Y : Type} [Fintype Y] (v : Y → ℕ) (p : ℕ → ℝ) (nn : ∀ n, 0 ≤ p n)
    (q : Y → ℝ) (qn : ∀ y, 0 ≤ q y) (s : Finset ℕ)
    (h : ∀ k ∈ s, (∑ n ∈ s with k ≤ n, p n) ≤ ∑ y with k ≤ v y, q y) :
    ∃ f : ℕ → Y → ℝ,
      (∀ n y, 0 ≤ f n y) ∧ (∀ n y, f n y ≠ 0 → n ≤ v y) ∧
      (∀ n ∈ s, ∑ y, f n y = p n) ∧ (∀ y, ∑ n ∈ s, f n y ≤ q y) := by
  induction s using Finset.induction_on_min with
  | empty => exact ⟨fun _ _ => 0, by simp [qn]⟩
  | @insert k s lt ih =>
    obtain ⟨f,pos,used,frow,col⟩ := ih (fun n hn => by
      simpa [filter_insert, (lt n hn).not_ge] using h n (mem_insert_of_mem hn))
    let rem (y : Y) := if k ≤ v y then q y - ∑ n ∈ s, f n y else 0
    let total := ∑ y, rem y
    have rem_bound y : rem y ∈ Set.Icc (0 : ℝ) (q y - ∑ n ∈ s, f n y) := by
      simp only [rem,Set.mem_Icc]; split <;> simp [col]
    have ne n (hn : n ∈ s) : n ≠ k := (lt n hn).ne'
    have nk : k ∉ s := fun hh => (ne k hh) rfl
    have total_ge : p k ≤ total := by
      simp only [total,rem,←sum_filter,sum_sub_distrib]
      rw [le_sub_iff_add_le,sum_comm]
      have hk := h k (mem_insert_self ..)
      rw [filter_true_of_mem,sum_insert nk] at hk
      · apply le_trans _ hk
        gcongr with n hn
        rw [←frow _ hn]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => pos _ _
      · simp; exact fun _ hn => (lt _ hn).le
    let a := p k / total
    have an : 0 ≤ a := by (set_option backward.isDefEq.respectTransparency false in
                           rename_i qqi1
                           let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have qq3 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                           have qq4 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq3
                           let qq5 := RankCircuits.Cash.Proof.pre (p k) (nat_lit 1) RankCircuits.Cash.Proof.eps
                           let qq6 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq5
                           have qq7 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (p k)) qq4 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq6)
                           have qq8 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq7 (nn k)
                           let qq10 := ∑ y, rem y
                           let qq11 := qq10⁻¹
                           have qq13 := fun (qq9 : 0 ≤ qq11) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq11 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ qq11)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq3) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq9
                           let qq15 := RankCircuits.Cash.Proof.pre qq10 (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have qq16 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq17 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq10) qq16
                           let qq18 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq15
                           have qq19 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq17 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq18)
                           have qq21 := fun (qq14 : qq10 < 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq19 qq14
                           have qq22 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ qq2 qq10)
                           have qq24 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq25 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (p k)) qq24
                           let qq26 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq15
                           let qq27 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq5
                           have qq28 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq10) qq25 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq26 qq27)
                           have qq29 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq28 total_ge
                           have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq31 := @RankCircuits.Cash.Proof.left1 ℝ qq2 qq26 qq27 qq6 RankCircuits.Cash.Proof.z qq26 qq30 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq26)
                           have qq32 := @RankCircuits.Cash.Proof.hadd ℝ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node qq26 qq27) qq6 qq26 qq29 qq8 qq31
                           have qq33 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq35 := fun (qq23 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq18) => have qq34 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq23 qq32 qq33 :);
                             (RankCircuits.Cash.Proof.hfalse qq34 :)
                           let qq36 := RankCircuits.Cash.Proof.pre qq11 (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have qq37 := @RankCircuits.Cash.Proof.preL _ qq2 (p k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq2 qq36)
                           have qq38 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq37 (@Eq.refl Bool true)
                           have qq39 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq8 (Or.resolve_right (Or.imp qq13 qq21 qq22) qq35) qq38
                           have qq40 := @RankCircuits.Cash.Rules.div_rule ℝ qq2 (p k) qq10
                           have qq41 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 (p k)) (@RankCircuits.Cash.Proof.normAtom ℝ qq2 qq11) qq38
                           let qq42 := RankCircuits.Cash.Proof.pre (p k) (nat_lit 1) qq36
                           have qq43 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq44 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (Eq.trans qq40 qq41) qq43
                           have qq45 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq42)
                           have qq46 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq44 qq45
                           have qq49 := fun (qq1 : ¬0 ≤ a) => have qq47 := (@RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq46 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                             have qq48 := (@RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq39 qq47 qq43 :); (@RankCircuits.Cash.Proof.hfalse _ qq2 qq48 :)
                           exact Classical.byContradiction qq49)
    refine ⟨fun n y => if n=k then a*rem y else f n y, ?_,?_,?_,?_⟩ <;> dsimp only
    · intro n y; split
      · exact mul_nonneg an (rem_bound y).1
      · exact pos _ _
    · intro n y; split
      · intro h
        subst n; contrapose! h
        simp [rem,h.not_ge]
      · exact used _ _
    · intro n hn; rcases mem_insert.mp hn with rfl | hn
      · simp only [↓reduceIte,←mul_sum]
        change a*total = p n
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qqi1
         let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq4 := ∑ y, rem y
         have qq5 := @RankCircuits.Cash.Rules.div_rule ℝ qq3 (p n) qq4
         let qq6 := qq4⁻¹
         let qq7 := RankCircuits.Cash.Proof.pre qq6 1 RankCircuits.Cash.Proof.eps
         have qq8 := RankCircuits.Cash.Proof.preL (p n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7)
         have qq9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq8 (@Eq.refl Bool true)
         have qq10 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (p n)) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq6) qq9
         have qq11 := @RankCircuits.Cash.Proof.preR ℝ _ qq4 qq7 RankCircuits.Cash.Proof.eps qq7 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
         let qq12 := RankCircuits.Cash.Proof.pre qq4 1 RankCircuits.Cash.Proof.eps
         let qq13 := RankCircuits.Cash.Proof.pre qq4 1 qq7
         have qq14 := @RankCircuits.Cash.Proof.preL ℝ _ (p n) qq7 qq12 qq13 1 qq11
         have qq15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq14 (@Eq.refl Bool true)
         have qq16 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (Eq.trans qq5 qq10) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq4) qq15
         let qq17 := RankCircuits.Cash.Proof.pre (p n) 1 qq13
         have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (p n)) (RankCircuits.Cash.Proof.normNeg _ _ _ qq16 qq18) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
         have qq20 := fun (qq2 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (a * total) (p n)) => RankCircuits.Cash.Proof.certify _ _ _ _ qq19 qq2
         let qq22 := RankCircuits.Cash.Proof.pre (p n) 1 RankCircuits.Cash.Proof.eps
         have qq23 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (p n)) qq23
         have qq25 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ qq16 qq24 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq27 := fun (qq21 : RankCircuits.Cash.Proof.cmp RankCircuits.Cash.Proof.Kind.gt (p n) (a * total)) => RankCircuits.Cash.Proof.certify _ _ _ _ qq25 qq21
         let qq30 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq17
         let qq31 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq22
         let qq32 := RankCircuits.Cash.Proof.node qq30 qq31
         have qq34 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let qq35 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq12
         let qq36 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq12
         have qq37 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq4 qq35 qq36 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq4) qq34
         have qq38 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq37 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq36)
         have qq40 := fun (qq33 : qq4 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq38 qq33
         have qq42 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq43 := RankCircuits.Cash.Proof.preL qq4 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq7)
         have qq44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq43 rfl
         let qq45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq7
         have qq46 := @RankCircuits.Cash.Proof.normMul ℝ _ qq4 qq6 qq35 qq45 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq4) (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq6) qq44
         have qq47 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) (RankCircuits.Cash.Proof.normNeg _ _ _ qq46 qq42) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq49 := fun (qq41 : qq4 * qq6 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq47 qq41
         have qq50 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 qq4)
         have qq51 := Or.imp qq40 qq49 (And.right (And.right (And.right qq50)))
         have qq53 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (Eq.trans qq5 qq10) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
           (@RankCircuits.Cash.Proof.normZero ℝ qq3) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) an
         have qq54 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
         have qq55 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq54
         have qq56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 (p n)) qq55 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq31)
         have qq57 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq56 (nn n)
         have qq58 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq59 := @RankCircuits.Cash.Proof.left1 ℝ _ qq35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq22) qq31 RankCircuits.Cash.Proof.z qq35 qq58 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq35)
         have qq60 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq4 _ qq35 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq4) qq24
           (@RankCircuits.Cash.Proof.aj ℝ _ qq35 _)) total_ge
         have qq61 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq60 qq57 qq59
         have qq62 := RankCircuits.Cash.Proof.hmul _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq53 qq61 qq15
         have qq63 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq62 qq60 (@RankCircuits.Cash.Proof.right1 ℝ _ qq35 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ qq35 _))
         have qq65 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq3 qq22) rfl
         have qq69 := @RankCircuits.Cash.Proof.preR ℝ _ (p n) qq13 RankCircuits.Cash.Proof.eps qq13 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq13)
         have qq70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq69 (@Eq.refl Bool true)
         have qq71 := @RankCircuits.Cash.Proof.mulL ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13) qq31 qq31 qq30 qq32 qq68 qq70
           (@RankCircuits.Cash.Proof.ajs ℝ qq3 qq31 qq30)
         have qq73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq17) rfl
         have qq74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq22) rfl
         have qq75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ qq73 qq74 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
         have qq77 := fun (qq29 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq32) => have qq64 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq63 qq29
           (@RankCircuits.Cash.Proof.left1 ℝ _ qq35 _ qq32 _ qq35 (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq30 qq31 _ _ _ qq18 qq58 qq54) (@RankCircuits.Cash.Proof.azr ℝ qq3 qq35)) :); have qq67 := (fun
           (qq52 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq36) => have qq66 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq52 qq64 qq65 :); (RankCircuits.Cash.Proof.hfalse qq66 :) :);
           have qq72 := (RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq51 qq67) qq71 :); have qq76 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq72 qq75) qq29
           (@RankCircuits.Cash.Proof.both ℝ _ _ _ qq30 qq31 _ _ _ qq18 qq58 qq54) :); (RankCircuits.Cash.Proof.hfalse qq76 :)
         have qq79 := @RankCircuits.Cash.Proof.branchWeak ℝ _ qq36 qq35 qq65
         have qq82 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq54
         have qq83 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq6) qq82 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq45)
         have qq85 := fun (qq81 : 0 ≤ qq6) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq83 qq81
         have qq88 := fun (qq86 : qq4 < 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq38 qq86
         have qq89 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ qq3 qq4)
         have qq92 := fun (qq90 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq36) => have qq91 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq90 qq61 qq65 :);
           (RankCircuits.Cash.Proof.hfalse qq91 :)
         have qq94 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         let qq95 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq7
         have qq96 := @RankCircuits.Cash.Proof.normNeg ℝ _ qq6 qq45 qq95 (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq6) qq94
         have qq97 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq3) qq96 (@RankCircuits.Cash.Proof.azl ℝ qq3 qq95)
         have qq99 := fun (qq93 : qq6 ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq97 qq93
         have qq101 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 qq4) qq82 (@RankCircuits.Cash.Proof.azr ℝ qq3 qq35)
         have qq103 := fun (qq100 : 0 < qq4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq101 qq100
         have qq105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq12) (@Eq.refl Bool true)
         have qq111 := RankCircuits.Cash.Proof.preR (p n) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq7)
         have qq112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq111 (@Eq.refl Bool true)
         have qq114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq3 qq17) rfl
         have qq115 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq126 := fun (qq78 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq17) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq22))) =>
           have qq117 := (fun (qq80 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq36) => have qq106 := (@RankCircuits.Cash.Proof.heqMul ℝ _ qq35 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq36
           (RankCircuits.Cash.Proof.heq _ _ qq61 qq80 qq34) qq105 :); have qq108 := (fun (qq104 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq35) =>
           have qq107 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq104 qq106 qq34 :); (RankCircuits.Cash.Proof.hfalse qq107 :) :); have qq109 := (Or.resolve_right (Or.imp qq99 qq103 (And.left qq50)) qq108 :);
           have qq110 := (RankCircuits.Cash.Proof.heq _ _ (Or.resolve_right (Or.imp qq85 qq88 qq89) qq92) qq109 qq94 :); have qq113 := (RankCircuits.Cash.Proof.heqMul _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq110 qq112) qq15 :);
           have qq116 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ qq113 qq114) (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ qq31 _ qq78 qq57
           (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ qq31 _ _ qq58 (@RankCircuits.Cash.Proof.azr ℝ _ _))) qq115 :); (RankCircuits.Cash.Proof.hfalse qq116 :) :); have qq124 := (fun
           (qq118 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq35) => have qq121 := (fun (qq119 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq36) =>
           have qq120 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq119 qq118 qq65 :); (RankCircuits.Cash.Proof.hfalse qq120 :) :); have qq122 := (RankCircuits.Cash.Proof.heqMul _ _ _ (Or.resolve_left qq51 qq121) qq71 :);
           have qq123 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq122 qq78 (@RankCircuits.Cash.Proof.both ℝ _ qq30 qq31 _ _ _ _ _ qq115 qq23 qq54) :); (RankCircuits.Cash.Proof.hfalse qq123 :) :);
           (@Or.elim (RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq36) (RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq35) False qq79 qq117 qq124 :)
         have qq127 := fun (qq1 : ¬a * total = p n) => have qq28 := (Or.imp qq20 qq27 (RankCircuits.Cash.Proof.neCases _ _ _ qq1) :); (Or.elim qq28 qq77 qq126 :)
         exact Classical.byContradiction qq127)
      · simpa [ne n hn] using frow n hn
    · intro y
      rw [sum_insert nk, if_pos rfl, sum_congr rfl (fun n hn => if_neg (ne n hn))]
      rw [←le_sub_iff_add_le]
      exact le_trans (mul_le_of_le_one_left (rem_bound y).1
        (by (set_option backward.isDefEq.respectTransparency false in
             rename_i qqi1
             let qq3 := ∑ y, rem y
             let qq4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
             let qq5 := RankCircuits.Cash.Proof.pre qq3 (nat_lit 1) RankCircuits.Cash.Proof.eps
             have qq6 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq7 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq3) qq6
             let qq8 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq5
             have qq9 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq7 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq8)
             have qq11 := fun (qq2 : qq3 = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq9 qq2
             let qq13 := qq3⁻¹
             let qq14 := RankCircuits.Cash.Proof.pre qq13 (nat_lit 1) RankCircuits.Cash.Proof.eps
             have qq15 := @RankCircuits.Cash.Proof.preL _ qq4 qq3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq14)
             have qq16 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq15 (@Eq.refl Bool true)
             have qq17 := @RankCircuits.Cash.Proof.normMul _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq3) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq13) qq16
             let qq18 := RankCircuits.Cash.Proof.pre qq3 (nat_lit 1) qq14
             have qq19 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq20 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ qq17 qq19
             let qq21 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq18
             have qq22 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq21
             have qq23 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq20 qq22
             have qq25 := fun (qq12 : qq3 * qq13 = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq23 qq12
             have qq26 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq4 qq3)
             have qq27 := Or.imp qq11 qq25 (And.right (And.right (And.right qq26)))
             let qq29 := RankCircuits.Cash.Proof.pre (p k) (nat_lit 1) RankCircuits.Cash.Proof.eps
             have qq30 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq31 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (p k)) qq30
             let qq32 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq5
             let qq33 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq29
             have qq34 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq3) qq31 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq32 qq33)
             have qq35 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq34 total_ge
             have qq38 := fun (qq36 : 0 ≤ qq13) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ qq13 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq13)
               (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) qq36
             have qq41 := fun (qq39 : qq3 < 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq9 qq39
             have qq42 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ qq4 qq3)
             have qq44 := @RankCircuits.Cash.Proof.azl ℝ qq4 RankCircuits.Cash.Proof.z
             have qq45 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq4) qq44
             let qq46 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq29
             have qq47 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (p k)) qq45 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq46)
             have qq48 := @RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq47 (nn k)
             have qq49 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have qq50 := @RankCircuits.Cash.Proof.left1 ℝ qq4 qq32 qq33 qq46 RankCircuits.Cash.Proof.z qq32 qq49 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq32)
             have qq51 := @RankCircuits.Cash.Proof.hadd ℝ qq4 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.node qq32 qq33) qq46 qq32 qq35 qq48 qq50
             have qq52 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have qq54 := fun (qq43 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.gt qq8) => have qq53 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq43 qq51 qq52 :);
               (RankCircuits.Cash.Proof.hfalse qq53 :)
             have qq55 := @RankCircuits.Cash.Proof.preL _ qq4 (p k) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq4 qq14)
             have qq56 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq55 (@Eq.refl Bool true)
             let qq57 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq18
             let qq58 := RankCircuits.Cash.Proof.pre (p k) (nat_lit 1) qq14
             let qq59 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq58
             have qq60 := @RankCircuits.Cash.Proof.mulL _ qq4 _ _ _ _ _ _ qq16 qq56 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq57 qq59)
             have qq61 := @RankCircuits.Cash.Proof.hmul _ qq4 _ _ _ _ _ qq35 (Or.resolve_right (Or.imp qq38 qq41 qq42) qq54) qq60
             have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have qq63 := @RankCircuits.Cash.Proof.normNeg _ qq4 _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq4) qq62
             have qq64 := @RankCircuits.Cash.Rules.div_rule ℝ qq4 (p k) qq3
             have qq65 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq55 rfl
             let qq66 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq58
             have qq67 := @RankCircuits.Cash.Proof.normMul ℝ qq4 (p k) qq13 qq46 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq14) qq66 (@RankCircuits.Cash.Proof.normAtom ℝ qq4 (p k)) (@RankCircuits.Cash.Proof.normAtom ℝ qq4 qq13) qq65
             have qq68 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq66 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
             have qq69 := @RankCircuits.Cash.Proof.normSub _ qq4 _ _ _ _ _ (Eq.trans qq64 qq67) qq63 qq68
             have qq71 := @RankCircuits.Cash.Proof.ajs ℝ qq4 qq57 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
             have qq72 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq58 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have qq73 := @RankCircuits.Cash.Proof.azr ℝ qq4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq57)
             have qq74 := @RankCircuits.Cash.Proof.both _ qq4 _ _ _ _ _ _ _ qq71 qq72 qq73
             have qq76 := @RankCircuits.Cash.Proof.cLeaf ℝ qq4 qq18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have qq77 := @RankCircuits.Cash.Proof.both ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq21 (RankCircuits.Cash.Proof.leaf
               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq57 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq62 qq76 qq44
             have qq80 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq5) (@Eq.refl Bool true)
             have qq83 := @RankCircuits.Cash.Proof.mLeaf _ qq4 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq4 qq18) (@Eq.refl Bool true)
             have qq85 := @RankCircuits.Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl
             have qq86 := @RankCircuits.Cash.Proof.aj ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq57
             let qq87 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq57
             have qq88 := @RankCircuits.Cash.Proof.right0 _ qq4 _ _ _ _ _ qq86 (@RankCircuits.Cash.Proof.aj ℝ qq4 qq87 qq59)
             have qq89 := @RankCircuits.Cash.Proof.hadd _ qq4 _ RankCircuits.Cash.Proof.Kind.ge _ _ _ qq85 qq61 qq88
             have qq90 := @RankCircuits.Cash.Proof.left0 ℝ qq4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq57 (RankCircuits.Cash.Proof.leaf
               ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq57 qq62 (@RankCircuits.Cash.Proof.azl ℝ qq4 qq57)
             have qq91 := @RankCircuits.Cash.Proof.both ℝ qq4 qq87 qq59 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq66 qq57 RankCircuits.Cash.Proof.z qq57 qq90 qq72 (@RankCircuits.Cash.Proof.azr ℝ qq4 qq57)
             have qq94 := fun (qq1 : ¬a ≤ 1) => have qq70 := (@RankCircuits.Cash.Proof.certify _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq69 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
               have qq75 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq61 qq70 qq74 :); have qq79 := (fun (qq28 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
               (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq21)) => have qq78 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq28 qq75 qq77 :);
               (RankCircuits.Cash.Proof.hfalse qq78 :) :); have qq81 := (@RankCircuits.Cash.Proof.heqMul ℝ qq4 qq8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq32 (Or.resolve_right qq27 qq79) qq80 :);
               have qq82 := (@RankCircuits.Cash.Proof.heqMul _ qq4 _ _ _ qq81 qq16 :); have qq84 := (@RankCircuits.Cash.Proof.heqMul ℝ qq4 qq57 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq21 qq82 qq83 :);
               have qq92 := (@RankCircuits.Cash.Proof.hadd _ qq4 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq89 qq70 qq91 :); have qq93 := (@RankCircuits.Cash.Proof.hadd _ qq4 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq84 qq92 qq76 :);
               (@RankCircuits.Cash.Proof.hfalse _ qq4 qq93 :)
             exact Classical.byContradiction qq94))) (rem_bound y).2

/-- Thus for product weights compare sums of increasing costs. -/
theorem dominate {I : Type} [Fintype I] {Y : I → Type} [∀ i, Fintype (Y i)]
    (v : ∀ i, Y i → ℕ)
    (p : I → ℕ → ℝ) (pn : ∀ i n, 0 ≤ p i n)
    (q : ∀ i, Y i → ℝ) (qn : ∀ i y, 0 ≤ q i y)
    (f : (I → ℕ) → ℝ) (mono : Monotone f) (nn : ∀ z, 0 ≤ f z)
    (s : I → Finset ℕ)
    (h : ∀ i, ∀ k ∈ s i, (∑ n ∈ s i with k ≤ n, p i n) ≤ ∑ y with k ≤ v i y, q i y)
    {t : Finset (I → ℕ)} (ht : ∀ z ∈ t, ∀ i, z i ∈ s i) :
    (∑ z ∈ t, (∏ i, p i (z i)) * f z) ≤
      ∑ y : ∀ i, Y i, (∏ i, q i (y i)) * f (fun i => v i (y i)) := by
  choose a pos use' rows cols using fun i => kernel (v i) (p i) (pn i)
    (q i) (qn i) (s i) (h i)
  calc
    _ = ∑ z ∈ t, ∑ y : ∀ i, Y i, (∏ i, a i (z i) (y i)) * f z := by
      refine sum_congr rfl fun z hz => ?_
      rw [←sum_mul, ← Fintype.prod_sum (fun i => a i (z i)),
          prod_congr rfl (fun i _ => rows i _ (ht _ hz i))]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum; intro y _
      calc
        _ ≤ (∑ z ∈ t, ∏ i, a i (z i) (y i)) * f (fun i => v i (y i)) := by
          rw [sum_mul]; apply sum_le_sum; intro z _
          by_cases he : ∏ i, a i (z i) (y i) = 0
          · simp [he]
          exact mul_le_mul_of_nonneg_left (mono fun i => use' _ _ _
            (prod_ne_zero_iff.mp he _ (mem_univ i))) (prod_nonneg fun _ _ => pos ..)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (nn _)
          refine le_trans ?_ (prod_le_prod
            (fun i _ => sum_nonneg fun _ _ => pos ..) (fun i _ => cols i (y i)))
          rw [prod_univ_sum]
          exact sum_le_sum_of_subset_of_nonneg
            (fun z hz => Fintype.mem_piFinset.mpr (ht z hz))
            (fun _ _ _ => prod_nonneg fun _ _ => pos ..)

end Draw
end OAI.NumberTheory.EllipticRank.Apex
