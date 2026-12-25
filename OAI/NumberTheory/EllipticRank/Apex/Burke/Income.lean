-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Sky
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Single
public import OAI.NumberTheory.EllipticRank.Apex.Shape
public import OAI.NumberTheory.EllipticRank.Apex.Burke.Survey

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Burke Die

def Fleet.patch (F : Fleet) (k : F.I) :
    Patch F.Slot (F.c k).l (F.c k).m (F.c k).n where
  x := F.x k
  y i r := F.y k r i
  ix := by simp [Fleet.x,Chunk.x]
  iy := by simp +contextual [Fleet.y,Chunk.y]
  ne := by simp [Fleet.x,Chunk.x,Fleet.y,Chunk.y]

variable {I : Type} [Fintype I] {l m n : ℕ}

/-- Integrability (bounded by total X capacity). -/
theorem Burke.Patch.win_mean (P : Patch I l m n)
    {A : I → ℝ} (nn : ∀ i, 0 ≤ A i) :
    (iid A).Mean (fun z => (P.win z : ℝ)) ((iid A).avg (fun z => (P.win z : ℝ))) := by
  refine (Mean.sum (fun i => iid_first nn (P.x i))).of_le (fun z => Nat.cast_nonneg _) ?_
  intro z
  have h := (Burke.win (fun i j => z (P.x i j)) (fun i k => z (P.y i k))).le
  unfold win
  exact_mod_cast h

/-- Expected marks at least scaled payoff in Wet chunk:
matrix `storm` or scalar `single`. -/
theorem Burke.Patch.win_est (P : Patch I l m n)
    (R : (Chunk.mk l m n).Slot → ℝ) {q : ℝ} (wet : Chunk.Wet R q)
    (t : ℝ) (tp : 0 < t)
    {A : I → ℝ} (high : ∀ i, 1 / q ≤ A i)
    (ax : ∀ i j, A (P.x i j) = t * R ((Chunk.mk l m n).x i j))
    (ay : ∀ i k, A (P.y i k) = t * R ((Chunk.mk l m n).y k i)) :
    t * Chunk.payoff R q ≤ (iid A).avg (fun z => (P.win z : ℝ)) := by
  have qp := wet.q_pos
  have ql := wet.q_le
  have nn i := le_trans (by positivity : 0 ≤ 1/q) (high i)
  have cost : t * Chunk.payoff R q = (1-20*q) * ∑ i, ∑ j, A (P.x i j) := by
    unfold Chunk.payoff
    simp_rw [ax, ←Finset.mul_sum]
    exact mul_left_comm ..
  rw [cost]
  rcases Nat.eq_zero_or_pos n with rfl|pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero,mul_zero]
    exact (mean_const _ 0).le (P.win_mean nn) fun z => Nat.cast_nonneg _
  rcases wet.service pos with ⟨hl,hm,reach⟩|⟨a,b,ha,hb,hx,hy,ll,rr⟩
  · change l = 1 at hl
    change m = 1 at hm
    subst l m
    rw [Fin.sum_univ_one]
    refine le_trans ?_ (single nn
      (x := P.x 0) (y := P.y 0 0)
      (fun _ _ e => (P.ix e).2) (fun j => P.ne _ j _ _)
      (f := fun z => (P.win z : ℝ))
      (fun z h => by
        unfold win
        exact_mod_cast bonus_unit (fun i j => z (P.x i j)) (fun i k => z (P.y i k)) h)
      (fun z => Nat.cast_nonneg _) (P.win_mean nn))

    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => nn _)
    have reach' : (∑ j, A (P.x 0 j)) ≤ 4*q*A (P.y 0 0) := by
      simp_rw [ax,ay, ←Finset.mul_sum]
      rw [mul_left_comm (4*q)]
      exact mul_le_mul_of_nonneg_left (reach _ _) tp.le
    (set_option backward.isDefEq.respectTransparency false in
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq4 := @Nat.instNeZeroSucc 0
     let qq5 := ∑ j : Fin n, A (@x I (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
       (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) qq4 (nat_lit 0))) j)
     let qq6 := OfNat.ofNat (nat_lit 2) * qq5 + OfNat.ofNat (nat_lit 1)
     let qq7 := A (@y I (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)
       (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) qq4 (nat_lit 0))) (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 1)
       (instOfNatNat (nat_lit 1))) qq4 (nat_lit 0))))
     let qq8 := qq7 + OfNat.ofNat (nat_lit 1)
     let qq9 := qq6 / qq8
     let qq10 := 1 - qq9
     let qq12 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let qq13 := RankCircuits.Cash.Proof.pre qq7 (nat_lit 1) RankCircuits.Cash.Proof.eps
     let qq14 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq13
     have qq15 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq14 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq16 := @RankCircuits.Cash.Proof.normAdd _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq7) (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq15
     have qq17 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq18 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq19 := @RankCircuits.Cash.Proof.azl ℝ qq12 RankCircuits.Cash.Proof.z
     let qq20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
     have qq21 := @RankCircuits.Cash.Proof.both ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq14 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq20 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq17 qq18 qq19
     have qq22 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq16 qq21
     let qq23 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq20
     have qq24 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq12) qq22 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq23)
     have qq26 := fun (qq11 : @Eq Real qq8 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real (@DivisionSemiring.toSemiring Real (@Semifield.toDivisionSemiring Real
       (@Field.toSemifield Real (@RankCircuits.Cash.Proof.Setup.f Real qq12))))))))) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq24 qq11
     let qq28 := qq8⁻¹
     let qq29 := qq8 * qq28
     let qq30 := RankCircuits.Cash.Proof.pre qq28 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq31 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq30) (@Eq.refl Bool true)
     have qq32 := @RankCircuits.Cash.Proof.preL _ qq12 qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq30)
     have qq33 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq32 (@Eq.refl Bool true)
     let qq34 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq30
     let qq35 := RankCircuits.Cash.Proof.pre qq7 (nat_lit 1) qq30
     let qq36 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq35
     have qq37 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq31 qq33 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq34 qq36)
     let qq38 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq14
     have qq39 := @RankCircuits.Cash.Proof.normMul ℝ qq12 qq8 qq28 qq38 qq34 (RankCircuits.Cash.Proof.node qq34 qq36) qq16 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq28) qq37
     have qq40 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq41 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq42 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq30
     let qq43 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq35
     have qq44 := @RankCircuits.Cash.Proof.both ℝ qq12 qq34 qq36 qq42 qq43 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq40 qq41 qq19
     have qq45 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq39 qq44
     have qq46 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42
     let qq47 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq42
     have qq48 := @RankCircuits.Cash.Proof.right0 _ qq12 _ _ _ _ _ qq46 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq47 qq43)
     have qq49 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq45 qq48
     have qq51 := fun (qq27 : @Eq Real qq29 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real (@AddMonoidWithOne.toOne Real (@AddGroupWithOne.toAddMonoidWithOne Real (@Ring.toAddGroupWithOne Real (@DivisionRing.toRing Real
       (@Field.toDivisionRing Real (@RankCircuits.Cash.Proof.Setup.f Real qq12))))))))) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq49 qq27
     have qq52 := @And.right (0 ≤ qq28 ∨ qq8 < 0) ((qq28 ≤ 0 ∨ 0 < qq8) ∧ (0 < qq28 ∨ qq8 ≤ 0) ∧ (qq28 < 0 ∨ 0 ≤ qq8) ∧ (qq8 = 0 ∨ qq29 = 1)) (@RankCircuits.Cash.Rules.inv_rule ℝ qq12 qq8)
     have qq53 := Or.imp qq26 qq51 (And.right (And.right (And.right qq52)))
     have qq55 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have qq56 := @RankCircuits.Cash.Proof.epsL ℝ qq12 RankCircuits.Cash.Proof.eps
     have qq57 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) qq56 rfl
     have qq58 := @RankCircuits.Cash.Proof.invConst _ qq12 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 100) qq57
     have qq59 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) qq56 rfl
     have qq60 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq58 qq59
     have qq61 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 1 100) qq60
     let qq62 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq63 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq64 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq63
     let qq65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq62
     have qq66 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ RankCircuits.Cash.Proof.eps) qq65
     have qq67 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ qq61 qq64 qq66
     have qq68 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq67 ql
     have qq69 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨100, 0, 0⟩) rfl
     have qq70 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
     have qq71 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62) rfl
     let qq72 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 100, d := nat_lit 0 } qq62
     have qq73 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq72
     have qq74 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq70 qq71 qq73
     have qq75 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq68 qq69 qq74
     let qq76 := RankCircuits.Cash.Proof.pre q⁻¹ (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq77 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq76) rfl
     have qq78 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 (q⁻¹)) qq77
     have qq79 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq12 1 q) qq78
     have qq80 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq81 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq79 qq80
     let qq82 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq76
     let qq83 := RankCircuits.Cash.Proof.node qq14 qq82
     have qq84 := @RankCircuits.Cash.Proof.normSub ℝ qq12 qq7 (1 / q) qq14 qq82 qq83 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq7) qq81 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq14 qq82)
     have qq85 := high (@y I 1 1 n P (@OfNat.ofNat (Fin 1) (nat_lit 0) _) (@OfNat.ofNat (Fin 1) (nat_lit 0) _))
     have qq86 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq84 qq85
     have qq87 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq14
     let qq88 := RankCircuits.Cash.Proof.node qq72 qq82
     have qq89 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq87 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq72 qq82) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq38 qq88)
     have qq90 := @RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq75 qq86 qq89
     have qq91 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq12) qq19
     have qq92 := @RankCircuits.Cash.Proof.azr ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq62)
     have qq93 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq91 qq92
     have qq94 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq93 qp
     have qq95 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62) rfl
     have qq96 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq94 qq69 qq95
     have qq98 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq12) qq19
     let qq99 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq76
     have qq100 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 (q⁻¹)) qq98 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq99)
     have qq102 := fun (qq97 : 0 < q⁻¹) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ qq100 qq97
     have qq104 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq12) qq64 (@RankCircuits.Cash.Proof.azl ℝ qq12 qq65)
     have qq106 := fun (qq103 : q ≤ 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ qq104 qq103
     have qq107 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ qq12 q)
     have qq109 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq62 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq111 := fun (qq108 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.ge qq65) => have qq110 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq108 qq94 qq109 :); (RankCircuits.Cash.Proof.hfalse qq110 :)
     have qq112 := Or.resolve_right (Or.imp qq102 qq106 (And.left (And.right qq107))) qq111
     have qq113 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq62) qq99
     have qq114 := @RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq96 qq112 qq113
     have qq115 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq62 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
     have qq116 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq117 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq115 qq116 qq19
     have qq118 := @RankCircuits.Cash.Proof.left1 ℝ qq12 qq38 qq88 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨100, 0, 0⟩ qq62) qq99) RankCircuits.Cash.Proof.z qq38 qq117 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq38)
     have qq119 := @RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq90 qq114 qq118
     have qq120 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq121 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq122 := @RankCircuits.Cash.Proof.both ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq20 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq14 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq120 qq121 qq19
     have qq124 := fun (qq54 : @RankCircuits.Cash.Proof.Holds Real qq12 RankCircuits.Cash.Proof.Kind.eq qq23) => have qq123 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq54 qq119 qq122 :);
       (RankCircuits.Cash.Proof.hfalse qq123 :)
     have qq125 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq56 rfl
     have qq126 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq30) (@Eq.refl Bool true)
     have qq127 := @RankCircuits.Cash.Proof.mulL ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42 qq47 qq125 qq126 qq46
     have qq128 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq35) (@Eq.refl Bool true)
     let qq129 := RankCircuits.Cash.Proof.node qq47 qq43
     have qq130 := @RankCircuits.Cash.Proof.mulL ℝ qq12 qq47 qq43 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq47 qq43 qq129 qq127 qq128 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq47 qq43)
     let qq131 := RankCircuits.Cash.Proof.pre qq5 (nat_lit 1) RankCircuits.Cash.Proof.eps
     have qq132 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 18⟩) (⟨0, 2, 18⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq131) (@Eq.refl Bool true)
     have qq133 := @RankCircuits.Cash.Proof.preR _ qq12 qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq30)
     have qq134 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 18⟩) (⟨2, 0, 18⟩) qq133 (@Eq.refl Bool true)
     let qq135 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 18 } qq131
     let qq136 := RankCircuits.Cash.Proof.pre qq5 (nat_lit 1) qq30
     let qq137 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 18 } qq136
     have qq138 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq132 qq134 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq135 qq137)
     have qq139 := @RankCircuits.Cash.Proof.preR _ qq12 qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq35)
     have qq140 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 18⟩) (⟨2, 0, 18⟩) qq139 (@Eq.refl Bool true)
     let qq141 := RankCircuits.Cash.Proof.node qq137 qq135
     let qq142 := RankCircuits.Cash.Proof.pre qq5 (nat_lit 1) qq35
     let qq143 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 18 } qq142
     have qq144 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq138 qq140 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq141 qq143)
     let qq145 := RankCircuits.Cash.Proof.node qq143 qq141
     have qq146 := @RankCircuits.Cash.Proof.mulR _ qq12 _ _ _ _ _ _ qq130 qq144 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq129 qq145)
     have qq147 := @RankCircuits.Cash.Proof.heqMul _ qq12 _ _ _ (Or.resolve_left qq53 qq124) qq146
     have qq148 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 18⟩) (⟨0, 1, 0⟩) (⟨0, 2, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq142) (@Eq.refl Bool true)
     have qq149 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 18⟩) (⟨0, 1, 0⟩) (⟨0, 2, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq136) (@Eq.refl Bool true)
     have qq150 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 2, 18⟩) (⟨0, 1, 0⟩) (⟨2, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq131) (@Eq.refl Bool true)
     let qq151 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 18 } qq136
     let qq152 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 18 } qq131
     have qq153 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq149 qq150 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq151 qq152)
     let qq154 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 18 } qq142
     let qq155 := RankCircuits.Cash.Proof.node qq151 qq152
     have qq156 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq148 qq153 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq154 qq155)
     have qq157 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq35) rfl
     have qq158 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq56 rfl
     have qq159 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq30) rfl
     have qq160 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq34
     let qq161 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } RankCircuits.Cash.Proof.eps) qq34
     have qq162 := @RankCircuits.Cash.Proof.mulL ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq34 qq161 qq158 qq159 qq160
     have qq163 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq162 qq157 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq161 qq36)
     let qq164 := RankCircuits.Cash.Proof.node qq161 qq36
     let qq165 := RankCircuits.Cash.Proof.node qq154 qq155
     have qq166 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq163 qq156 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq164 qq165)
     have qq167 := @RankCircuits.Cash.Proof.heqMul _ qq12 _ _ _ qq147 qq166
     have qq168 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq62) rfl
     have qq169 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 20) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq168
     have qq170 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq62 (⟨20, 0, 0⟩) (⟨0, 20, 0⟩) rfl
     have qq171 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq169 qq170
     let qq172 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 0 } qq62
     have qq173 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq172
     have qq174 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq171 qq173
     have qq175 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq131) rfl
     let qq176 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq131
     let qq177 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } qq131
     have qq178 := @RankCircuits.Cash.Proof.normMul ℝ qq12 2 qq5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq176 qq177 (@RankCircuits.Cash.Proof.normNat ℝ qq12 2)
       (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq5) qq175
     have qq179 := @RankCircuits.Cash.Proof.ajs ℝ qq12 qq177 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
     have qq180 := @RankCircuits.Cash.Proof.normAdd _ qq12 _ _ _ _ _ qq178 (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq179
     have qq181 := @RankCircuits.Cash.Proof.preL _ qq12 qq5 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq30)
     have qq182 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq181 (@Eq.refl Bool true)
     let qq183 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } qq136
     have qq184 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq31 qq182 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq34 qq183)
     have qq185 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ qq180 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq28) qq184
     have qq186 := @Eq.trans ℝ qq9 (qq6 * qq28) (RankCircuits.Cash.Proof.node qq34 qq183) (@RankCircuits.Cash.Rules.div_rule ℝ qq12 qq6 qq8) qq185
     have qq187 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq136 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     let qq188 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 2, d := nat_lit 0 } qq136
     have qq189 := @RankCircuits.Cash.Proof.both ℝ qq12 qq34 qq183 qq42 qq188 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq40 qq187 qq19
     have qq190 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq186 qq189
     let qq191 := RankCircuits.Cash.Proof.node qq47 qq188
     have qq192 := @RankCircuits.Cash.Proof.right0 ℝ qq12 qq42 qq188 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq47 qq191 qq46 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq47 qq188)
     have qq193 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq190 qq192
     have qq194 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq195 := @RankCircuits.Cash.Proof.both ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42 (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq34 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq17 qq194 qq19
     have qq196 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq136 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq197 := @RankCircuits.Cash.Proof.both ℝ qq12 qq47 qq188 qq161 qq183 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq195 qq196 qq19
     have qq198 := @RankCircuits.Cash.Proof.normNeg ℝ qq12 qq10 qq191 (RankCircuits.Cash.Proof.node qq161 qq183) qq193 qq197
     have qq199 := @RankCircuits.Cash.Proof.right0 ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq34 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq34 qq17
       (@RankCircuits.Cash.Proof.azl ℝ qq12 qq34)
     let qq200 := RankCircuits.Cash.Proof.node qq183 qq172
     have qq201 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq199 (@RankCircuits.Cash.Proof.ajs ℝ qq12 qq172 qq183) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq34 qq200)
     have qq202 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ qq174 qq198 qq201
     have qq204 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1, 0, 18⟩) rfl
     have qq205 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 18⟩) (⟨1, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq30) rfl
     have qq206 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 18⟩) (⟨2, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq136) rfl
     have qq207 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 18⟩) (⟨0, 20, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62) rfl
     let qq208 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 18 } qq62
     let qq209 := RankCircuits.Cash.Proof.node qq137 qq208
     have qq210 := @RankCircuits.Cash.Proof.mulL ℝ qq12 qq183 qq172 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq137 qq208 qq209 qq206 qq207 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq137 qq208)
     let qq211 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 18 } qq30
     have qq212 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq205 qq210 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq211 qq209)
     have qq214 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1100, 0, 18⟩) rfl
     have qq215 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 99⟩) (⟨1100, 0, 18⟩) (⟨11, 0, 18⟩) qq56 rfl
     have qq216 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨1100, 0, 18⟩) (⟨0, 1100, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62) rfl
     have qq217 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 18⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1100, 18⟩ qq62)
     have qq218 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq215 qq216 qq217
     have qq219 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq68 qq214 qq218
     have qq220 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq211
     have qq221 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq62 (⟨0, 1100, 18⟩) (⟨0, 20, 18⟩) (⟨0, 1120, 18⟩) rfl
     let qq222 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1120, d := nat_lit 18 } qq62
     let qq223 := RankCircuits.Cash.Proof.node qq137 qq222
     have qq224 := @RankCircuits.Cash.Proof.right1 ℝ qq12 qq137 qq208 (RankCircuits.Cash.Proof.leaf ⟨0, 1100, 18⟩ qq62) qq222 qq223 qq221 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq137 qq222)
     let qq225 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 11, n := nat_lit 0, d := nat_lit 18 } RankCircuits.Cash.Proof.eps) qq211
     have qq226 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq220 qq224 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq225 qq223)
     have qq228 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 18⟩) (⟨0, 20, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq35) rfl
     have qq229 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 18⟩) (⟨20, 0, 18⟩) qq56 rfl
     have qq230 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 18⟩) (⟨0, 20, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq30) rfl
     let qq231 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 18 } qq30
     have qq232 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq231
     have qq233 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq229 qq230 qq232
     let qq234 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 18 } qq35
     have qq235 := @RankCircuits.Cash.Proof.aj ℝ qq12 (@RankCircuits.Cash.Proof.node Real qq12
       (@RankCircuits.Cash.Proof.leaf Real qq12 { p := nat_lit 20, n := nat_lit 0, d := nat_lit 18 } (@RankCircuits.Cash.Proof.eps Real qq12)) qq231) qq234
     have qq236 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq233 qq228 qq235
     have qq237 := @RankCircuits.Cash.Proof.heqMul _ qq12 _ _ _ (Or.resolve_left qq53 qq124) qq236
     have qq240 := fun (qq238 : q = 0) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq104 qq238
     let qq242 := RankCircuits.Cash.Proof.pre q (nat_lit 1) qq76
     have qq243 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq244 := @RankCircuits.Cash.Proof.preL _ qq12 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq76)
     have qq245 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq244 rfl
     have qq246 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 (q⁻¹)) qq245
     have qq247 := @RankCircuits.Cash.Proof.normNeg _ qq12 _ _ _ qq246 qq243
     let qq248 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq242
     have qq249 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq248
     have qq250 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq12) qq247 qq249
     have qq252 := fun (qq241 : q * q⁻¹ = 1) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ qq250 qq241
     have qq253 := Or.imp qq240 qq252 (And.right (And.right (And.right qq107)))
     have qq256 := fun (qq254 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq qq65) => have qq255 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ qq254 qq94 qq109 :); (RankCircuits.Cash.Proof.hfalse qq255 :)
     have qq257 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨0, 12, 18⟩) (⟨0, 12, 18⟩) qq56 rfl
     have qq258 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨0, 12, 18⟩) (⟨12, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq242) rfl
     let qq259 := RankCircuits.Cash.Proof.leaf { p := nat_lit 12, n := nat_lit 0, d := nat_lit 18 } qq242
     have qq260 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 18⟩ RankCircuits.Cash.Proof.eps) qq259
     have qq261 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq257 qq258 qq260
     have qq262 := @RankCircuits.Cash.Proof.heqMul _ qq12 _ _ _ (Or.resolve_left qq253 qq256) qq261
     have qq263 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 RankCircuits.Cash.Proof.eps (⟨20, 0, 18⟩) (⟨0, 12, 18⟩) (⟨8, 0, 18⟩) rfl
     have qq264 := @RankCircuits.Cash.Proof.aj ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq231
     let qq265 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf { p := nat_lit 8, n := nat_lit 0, d := nat_lit 18 } RankCircuits.Cash.Proof.eps) qq231
     have qq266 := @RankCircuits.Cash.Proof.left0 ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨20, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq231 (RankCircuits.Cash.Proof.leaf ⟨0, 12, 18⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
       ⟨8, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq265 qq263 qq264
     let qq267 := RankCircuits.Cash.Proof.node qq234 qq259
     have qq268 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq266 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq234 qq259) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq265 qq267)
     have qq269 := @RankCircuits.Cash.Proof.hadd _ qq12 _ _ _ _ _ qq237 qq262 qq268
     have qq270 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 RankCircuits.Cash.Proof.eps (⟨11, 0, 18⟩) (⟨8, 0, 18⟩) (⟨1, 0, 0⟩) rfl
     have qq271 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq30 (⟨1, 0, 18⟩) (⟨0, 20, 18⟩) (⟨0, 1, 0⟩) rfl
     have qq272 := @RankCircuits.Cash.Proof.both ℝ qq12 (RankCircuits.Cash.Proof.leaf ⟨11, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq211 (RankCircuits.Cash.Proof.leaf ⟨8, 0, 18⟩ RankCircuits.Cash.Proof.eps) qq231 (RankCircuits.Cash.Proof.leaf
       ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq42 qq47 qq270 qq271 qq46
     let qq273 := RankCircuits.Cash.Proof.node qq47 qq267
     have qq274 := @RankCircuits.Cash.Proof.right0 ℝ qq12 qq265 qq267 qq225 qq47 qq273 qq272 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq47 qq267)
     have qq275 := @RankCircuits.Cash.Proof.left0 _ qq12 _ _ _ _ _ qq274 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq273 qq223)
     have qq277 := @RankCircuits.Cash.Proof.left1 ℝ qq12 qq14 qq82 qq99 RankCircuits.Cash.Proof.z qq14 qq116 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq14)
     have qq278 := @RankCircuits.Cash.Proof.hadd ℝ qq12 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt qq83 qq99 qq14 qq86 qq112 qq277
     have qq279 := @RankCircuits.Cash.Proof.preR _ qq12 qq5 _ _ _ 1 qq32
     have qq280 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq279 (@Eq.refl Bool true)
     have qq281 := @RankCircuits.Cash.Proof.preL _ qq12 qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq62)
     have qq282 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) qq281 rfl
     let qq283 := RankCircuits.Cash.Proof.leaf { p := nat_lit 2, n := nat_lit 0, d := nat_lit 0 } qq142
     let qq284 := RankCircuits.Cash.Proof.pre qq7 (nat_lit 1) qq62
     let qq285 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 0 } qq284
     have qq286 := @RankCircuits.Cash.Proof.mulR _ qq12 _ _ _ _ _ _ qq280 qq282 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq283 qq285)
     let qq287 := RankCircuits.Cash.Proof.node qq283 qq285
     have qq288 := @RankCircuits.Cash.Proof.mulR _ qq12 _ _ _ _ _ _ qq33 qq286 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq36 qq287)
     have qq290 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 18⟩) (⟨1, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq35) rfl
     have qq291 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 18⟩) (⟨2, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq142) rfl
     have qq292 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 20, 0⟩) (⟨1, 0, 18⟩) (⟨0, 20, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq284) (@Eq.refl Bool true)
     let qq293 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 20, d := nat_lit 18 } qq284
     have qq294 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq291 qq292 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq143 qq293)
     let qq295 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 18 } qq35
     have qq296 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq295 (@RankCircuits.Cash.Proof.node Real qq12 qq143 qq293)
     have qq297 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq290 qq294 qq296
     have qq299 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq281 rfl
     have qq300 := @RankCircuits.Cash.Proof.preR _ qq12 q _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq76)
     have qq301 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq300 rfl
     have qq302 := @RankCircuits.Cash.Proof.ajs ℝ qq12 (@RankCircuits.Cash.Proof.leaf Real qq12 { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq284) qq248
     have qq303 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq299 qq301 qq302
     have qq304 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq86 qq94 qq303
     have qq305 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨12, 0, 18⟩) rfl
     have qq306 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨12, 0, 18⟩) (⟨0, 12, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq242) rfl
     have qq307 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨12, 0, 18⟩) (⟨12, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq284) rfl
     let qq308 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 12, d := nat_lit 18 } qq242
     have qq309 := @RankCircuits.Cash.Proof.aj ℝ qq12 qq308 (@RankCircuits.Cash.Proof.leaf Real qq12 { p := nat_lit 12, n := nat_lit 0, d := nat_lit 18 } qq284)
     have qq310 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq306 qq307 qq309
     have qq311 := @RankCircuits.Cash.Proof.hmul _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ _ qq304 qq305 qq310
     have qq312 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq284 (⟨0, 20, 18⟩) (⟨12, 0, 18⟩) (⟨0, 8, 18⟩) rfl
     let qq313 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 8, d := nat_lit 18 } qq284
     have qq314 := @RankCircuits.Cash.Proof.left1 _ qq12 _ _ _ _ _ qq312 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq143 qq313)
     let qq315 := RankCircuits.Cash.Proof.node qq295 qq308
     let qq316 := RankCircuits.Cash.Proof.node qq143 qq313
     have qq317 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq12 qq295 qq308) qq314 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq315 qq316)
     have qq319 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ qq12 qq62) rfl
     have qq320 := @RankCircuits.Cash.Proof.normMul _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq12 4) (@RankCircuits.Cash.Proof.normAtom ℝ qq12 q) qq319
     have qq321 := @RankCircuits.Cash.Proof.preR _ qq12 qq7 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62)
     have qq322 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) qq321 rfl
     have qq323 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let qq324 := RankCircuits.Cash.Proof.leaf { p := nat_lit 4, n := nat_lit 0, d := nat_lit 0 } qq284
     have qq325 := @RankCircuits.Cash.Proof.normMul ℝ qq12 (4 * q) qq7 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ qq62) qq14 qq324 qq320 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq7) qq322
     have qq326 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let qq327 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq131
     have qq328 := @RankCircuits.Cash.Proof.normNeg ℝ qq12 qq5 qq176 qq327 (@RankCircuits.Cash.Proof.normAtom ℝ qq12 qq5) qq326
     have qq329 := @RankCircuits.Cash.Proof.normSub _ qq12 _ _ _ _ _ qq325 qq328 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq324 qq327)
     have qq330 := @RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq329 reach'
     have qq331 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨2, 0, 18⟩) rfl
     have qq332 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 18⟩) (⟨8, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq284) rfl
     have qq333 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 18⟩) (⟨0, 2, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq131) rfl
     let qq334 := RankCircuits.Cash.Proof.leaf { p := nat_lit 8, n := nat_lit 0, d := nat_lit 18 } qq284
     have qq335 := @RankCircuits.Cash.Proof.mulL _ qq12 _ _ _ _ _ _ qq332 qq333 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq334 qq135)
     have qq336 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq330 qq331 qq335
     have qq337 := @RankCircuits.Cash.Proof.hpos ℝ qq12 (⟨1120, 0, 18⟩) rfl
     have qq338 := @RankCircuits.Cash.Proof.mLeaf _ qq12 _ _ _ (⟨1, 0, 0⟩) (⟨1120, 0, 18⟩) (⟨1120, 0, 18⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq12 qq62) rfl
     have qq339 := @RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq94 qq337 qq338
     let qq340 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1120, n := nat_lit 0, d := nat_lit 18 } qq62
     let qq341 := RankCircuits.Cash.Proof.node qq135 qq340
     have qq342 := @RankCircuits.Cash.Proof.left1 _ qq12 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ qq12 qq135 qq340) (@RankCircuits.Cash.Proof.aj ℝ qq12 qq334 qq341)
     have qq343 := @RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq336 qq339 qq342
     have qq344 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq284 (⟨0, 8, 18⟩) (⟨8, 0, 18⟩) rfl
     have qq345 := @RankCircuits.Cash.Proof.left1 ℝ qq12 qq143 qq313 qq334 RankCircuits.Cash.Proof.z qq143 qq344 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq143)
     let qq346 := RankCircuits.Cash.Proof.node qq143 qq341
     have qq347 := @RankCircuits.Cash.Proof.right0 ℝ qq12 qq334 qq341 qq316 qq143 qq346 qq345 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq143 qq341)
     have qq348 := @RankCircuits.Cash.Proof.left1 _ qq12 _ _ _ _ _ qq347 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq315 qq346)
     have qq350 := @RankCircuits.Cash.Proof.aLeaf ℝ qq12 qq35 (⟨0, 20, 18⟩) (⟨1, 0, 18⟩) (⟨0, 1, 0⟩) rfl
     have qq351 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq242 (⟨12, 0, 18⟩) (⟨0, 12, 18⟩) rfl
     have qq352 := @RankCircuits.Cash.Proof.both ℝ qq12 qq234 qq259 qq295 qq308 qq43 RankCircuits.Cash.Proof.z qq43 qq350 qq351 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq43)
     have qq353 := @RankCircuits.Cash.Proof.left1 ℝ qq12 qq47 qq267 qq315 qq43 qq129 qq352 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq47 qq43)
     have qq354 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq62 (⟨0, 1120, 18⟩) (⟨1120, 0, 18⟩) rfl
     have qq355 := @RankCircuits.Cash.Proof.right1 ℝ qq12 qq135 qq340 qq222 RankCircuits.Cash.Proof.z qq135 qq354 (@RankCircuits.Cash.Proof.azr ℝ qq12 qq135)
     have qq356 := @RankCircuits.Cash.Proof.left1 ℝ qq12 qq137 qq222 qq341 qq135 qq141 qq355 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq137 qq135)
     have qq357 := @RankCircuits.Cash.Proof.right1 ℝ qq12 qq143 qq341 qq223 qq141 qq145 qq356 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq143 qq141)
     have qq358 := @RankCircuits.Cash.Proof.both ℝ qq12 qq273 qq223 qq315 qq346 qq129 qq145 (RankCircuits.Cash.Proof.node qq129 qq145) qq353 qq357 (@RankCircuits.Cash.Proof.aj ℝ qq12 qq129 qq145)
     have qq360 := @RankCircuits.Cash.Proof.both _ qq12 _ _ _ _ _ _ _ qq120 qq40 qq19
     have qq361 := @RankCircuits.Cash.Proof.both ℝ qq12 qq161 qq36 qq47 qq43 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq360 qq41 qq19
     have qq362 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq142 (⟨0, 2, 18⟩) (⟨2, 0, 18⟩) rfl
     have qq363 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq136 (⟨0, 2, 18⟩) (⟨2, 0, 18⟩) rfl
     have qq364 := @RankCircuits.Cash.Proof.cLeaf ℝ qq12 qq131 (⟨2, 0, 18⟩) (⟨0, 2, 18⟩) rfl
     have qq365 := @RankCircuits.Cash.Proof.both ℝ qq12 qq151 qq152 qq137 qq135 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq363 qq364 qq19
     have qq366 := @RankCircuits.Cash.Proof.both ℝ qq12 qq154 qq155 qq143 qq141 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq362 qq365 qq19
     have qq367 := @RankCircuits.Cash.Proof.both ℝ qq12 qq164 qq165 qq129 qq145 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z qq361 qq366 qq19
     have qq369 := fun (qq1 : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HMul.hMul Real Real Real
       (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 20) (@instOfNatAtLeastTwo Real (nat_lit 20) Real.instNatCast qq2)) q)) qq10)) =>
       have qq203 := (@RankCircuits.Cash.Proof.certify _ qq12 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq202 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :); have qq213 := (@RankCircuits.Cash.Proof.hmul _ qq12 _ _ _ _ _ qq203 qq204 qq212 :);
       have qq227 := (@RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq219 qq213 qq226 :);
       have qq276 := (@RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ qq227 qq269 qq275 :);
       have qq289 := (@RankCircuits.Cash.Proof.hmul ℝ qq12 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt qq14 (RankCircuits.Cash.Proof.node qq34 qq200) (RankCircuits.Cash.Proof.node qq36 qq287) qq278 qq203 qq288 :);
       have qq298 := (@RankCircuits.Cash.Proof.hmul _ qq12 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq289 qq204 qq297 :);
       have qq318 := (@RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ qq298 qq311 qq317 :);
       have qq349 := (@RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq318 qq343 qq348 :);
       have qq359 := (@RankCircuits.Cash.Proof.hadd _ qq12 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ qq276 qq349 qq358 :);
       have qq368 := (@RankCircuits.Cash.Proof.hadd _ qq12 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq167 qq359 qq367 :); (@RankCircuits.Cash.Proof.hfalse _ qq12 qq368 :)
     exact Classical.byContradiction qq369)
  · dsimp only at hx hy ll rr
    simp_rw [hx] at ax
    simp_rw [hy] at ay
    have lp : 0 < l := by (set_option backward.isDefEq.respectTransparency false in
                           let qq2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           have qq3 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast l)
                           have qq4 := @RankCircuits.Cash.Proof.azl ℝ qq2 RankCircuits.Cash.Proof.z
                           have qq5 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                           have qq6 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
                           have qq7 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq3 qq5 qq6
                           have qq8 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq7 (@RankCircuits.Cash.Rules.natNonneg ℝ qq2 l)
                           have qq9 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq10 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq3 qq9
                           have qq11 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Nat.cast l) 1 RankCircuits.Cash.Proof.eps))
                           have qq12 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) qq10 qq11
                           have qq16 := @RankCircuits.Cash.Proof.epsL ℝ qq2 (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps)
                           have qq17 := @RankCircuits.Cash.Proof.preL _ qq2 (Nat.cast l) _ _ _ 1 qq16
                           have qq18 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq17 rfl
                           let qq20 := RankCircuits.Cash.Proof.pre (Nat.cast l) (nat_lit 1) (RankCircuits.Cash.Proof.pre q (nat_lit 2) RankCircuits.Cash.Proof.eps)
                           have qq21 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq20) rfl
                           have qq23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                           have qq24 := @RankCircuits.Cash.Proof.epsL ℝ qq2 RankCircuits.Cash.Proof.eps
                           have qq25 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) qq24 rfl
                           have qq26 := @RankCircuits.Cash.Proof.invConst _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq2 100) qq25
                           have qq27 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) qq24 rfl
                           have qq28 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq26 qq27
                           have qq29 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq2 1 100) qq28
                           let qq30 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have qq31 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq32 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq31
                           have qq33 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq30)
                           have qq34 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq29 qq32 qq33
                           have qq35 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq34 ql
                           have qq36 := @RankCircuits.Cash.Proof.hpos ℝ qq2 (⟨100, 0, 0⟩) rfl
                           have qq37 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 99⟩) (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) qq24 rfl
                           have qq38 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                           have qq39 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ qq30)
                           have qq40 := @RankCircuits.Cash.Proof.mulL _ qq2 _ _ _ _ _ _ qq37 qq38 qq39
                           have qq41 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq35 qq36 qq40
                           have qq42 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ qq2) qq4
                           have qq43 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq30)
                           have qq44 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q) qq42 qq43
                           have qq45 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq44 qp
                           have qq46 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ qq2 qq30) rfl
                           have qq47 := @RankCircuits.Cash.Proof.hmul _ qq2 _ _ _ _ _ qq45 qq36 qq46
                           have qq48 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq30 (⟨0, 100, 0⟩) (⟨100, 0, 0⟩) rfl
                           have qq49 := @RankCircuits.Cash.Proof.azr ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have qq50 := @RankCircuits.Cash.Proof.left1 _ qq2 _ _ _ _ _ qq48 qq49
                           have qq51 := @RankCircuits.Cash.Proof.hadd _ qq2 RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ qq41 qq47 qq50
                           have qq52 := @RankCircuits.Cash.Proof.normPowOne _ qq2 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq2 q)
                           have qq53 := @RankCircuits.Cash.Proof.preB _ qq2 q _ _ _ 1 1 qq24
                           have qq54 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq53 rfl
                           have qq55 := @RankCircuits.Cash.Proof.powDouble _ qq2 _ _ _ _ qq52 qq54
                           have qq56 := @RankCircuits.Cash.Proof.epsR ℝ qq2 (RankCircuits.Cash.Proof.pre q 2 RankCircuits.Cash.Proof.eps)
                           have qq57 := @RankCircuits.Cash.Proof.preR _ qq2 (Nat.cast l) _ _ _ 1 qq56
                           have qq58 := @RankCircuits.Cash.Proof.mLeaf _ qq2 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq57 rfl
                           have qq59 := @RankCircuits.Cash.Proof.normMul _ qq2 _ _ _ _ _ qq55 qq3 qq58
                           have qq60 := @RankCircuits.Cash.Proof.normAtom ℝ qq2 (Nat.cast n)
                           let qq61 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast n) (nat_lit 1) RankCircuits.Cash.Proof.eps
                           have qq62 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq63 := @RankCircuits.Cash.Proof.normNeg _ qq2 _ _ _ qq60 qq62
                           let qq64 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq20
                           let qq65 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } qq61
                           have qq66 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq59 qq63 (@RankCircuits.Cash.Proof.aj ℝ qq2 qq64 qq65)
                           have qq67 := @RankCircuits.Cash.Proof.certify _ qq2 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq66 ll
                           have qq68 := @RankCircuits.Cash.Proof.azl ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have qq69 := @RankCircuits.Cash.Proof.normAdd _ qq2 _ RankCircuits.Cash.Proof.eps _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ qq2) (@RankCircuits.Cash.Proof.normOne ℝ qq2) qq68
                           have qq70 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have qq71 := @RankCircuits.Cash.Proof.normNeg _ qq2 (RankCircuits.Cash.Proof.node (Nat.cast 0) RankCircuits.Cash.Proof.eps) _ _ qq69 qq70
                           let qq72 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } qq61
                           have qq73 := @RankCircuits.Cash.Proof.ajs ℝ qq2 qq72 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                           have qq74 := @RankCircuits.Cash.Proof.normSub _ qq2 _ _ _ _ _ qq60 qq71 qq73
                           have qq75 := @RankCircuits.Cash.Proof.sendGap ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) 0 n rfl pos
                           have qq76 := @RankCircuits.Cash.Proof.certify _ qq2 _ _ _ _ qq74 qq75
                           have qq77 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq78 := @RankCircuits.Cash.Proof.left1 ℝ qq2 qq64 qq65 qq72 RankCircuits.Cash.Proof.z qq64 qq77 (@RankCircuits.Cash.Proof.azr ℝ qq2 qq64)
                           have qq79 := @RankCircuits.Cash.Proof.aj ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq64
                           let qq80 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq64
                           have qq81 := @RankCircuits.Cash.Proof.right1 ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq72 (RankCircuits.Cash.Proof.node qq64 qq65) qq64 qq80 qq78 qq79
                           have qq82 := @RankCircuits.Cash.Proof.hadd _ qq2 _ _ _ _ _ qq67 qq76 qq81
                           have qq83 := @RankCircuits.Cash.Proof.right0 ℝ qq2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) qq64 (RankCircuits.Cash.Proof.leaf
                             ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z qq64 qq70 (@RankCircuits.Cash.Proof.azl ℝ qq2 qq64)
                           have qq84 := @RankCircuits.Cash.Proof.hadd ℝ qq2 RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) qq80 qq64 qq51 qq82 qq83
                           have qq85 := @RankCircuits.Cash.Proof.cLeaf ℝ qq2 qq20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have qq87 := fun (qq1 : ¬0 < l) => have qq13 := (@RankCircuits.Cash.Proof.sendCmp ℝ qq2 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge l 0 (RankCircuits.Cash.Proof.negLT _ _ _ qq1) :);
                             have qq14 := (@RankCircuits.Cash.Proof.certify _ qq2 _ _ _ _ qq12 qq13 :); have qq15 := (@RankCircuits.Cash.Proof.heq _ qq2 _ _ qq8 qq14 qq9 :);
                             have qq19 := (@RankCircuits.Cash.Proof.heqMul _ qq2 _ _ _ qq15 qq18 :); have qq22 := (@RankCircuits.Cash.Proof.heqMul _ qq2 _ _ _ qq19 qq21 :);
                             have qq86 := (@RankCircuits.Cash.Proof.hadd _ qq2 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq22 qq84 qq85 :); (@RankCircuits.Cash.Proof.hfalse _ qq2 qq86 :)
                           exact Classical.byContradiction qq87)
    let s : Sky l m n := {
      a := t*a
      b := t*b
      q := q
      wet := {
        q_pos := qp
        q_le := by (set_option backward.isDefEq.respectTransparency false in
                    have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                    let qq3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                    have qq5 := @RankCircuits.Cash.Proof.epsL ℝ qq3 RankCircuits.Cash.Proof.eps
                    have qq6 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 0⟩) qq5 rfl
                    have qq7 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 100) qq6
                    have qq8 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 99⟩) (⟨1, 0, 99⟩) qq5 rfl
                    have qq9 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq7 qq8
                    have qq10 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 100) qq9
                    let qq11 := RankCircuits.Cash.Proof.pre q (nat_lit 1) RankCircuits.Cash.Proof.eps
                    have qq12 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have qq13 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq12
                    have qq14 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 99⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
                    have qq15 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ qq10 qq13 qq14
                    have qq16 := @RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.ge _ _ _ qq15 ql
                    have qq17 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl
                    have qq18 := @RankCircuits.Cash.Proof.hpos ℝ qq3 (⟨9, 0, 99⟩) rfl
                    have qq19 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 99⟩) (⟨9, 0, 99⟩) qq5 rfl
                    have qq20 := @RankCircuits.Cash.Proof.hmul _ qq3 _ _ _ _ _ qq17 qq18 qq19
                    have qq21 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) qq5 rfl
                    have qq22 := @RankCircuits.Cash.Proof.invConst _ qq3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ qq3 10) qq21
                    have qq23 := @RankCircuits.Cash.Proof.mLeaf _ qq3 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) qq5 rfl
                    have qq24 := @RankCircuits.Cash.Proof.normMul _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ qq3) qq22 qq23
                    have qq25 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ qq3 1 10) qq24
                    have qq26 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                    have qq27 := @RankCircuits.Cash.Proof.normNeg _ qq3 _ _ _ qq25 qq26
                    have qq28 := @RankCircuits.Cash.Proof.ajs ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq11) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 9⟩ RankCircuits.Cash.Proof.eps)
                    have qq29 := @RankCircuits.Cash.Proof.normSub _ qq3 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ qq3 q) qq27 qq28
                    have qq31 := @RankCircuits.Cash.Proof.aLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨9, 0, 99⟩) (⟨0, 1, 9⟩) (⟨0, 1, 99⟩) rfl
                    have qq32 := @RankCircuits.Cash.Proof.aj ℝ qq3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 99⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ qq11)
                    have qq33 := @RankCircuits.Cash.Proof.right0 _ qq3 _ _ _ _ _ qq31 qq32
                    have qq35 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 RankCircuits.Cash.Proof.eps (⟨1, 0, 99⟩) (⟨0, 1, 99⟩) rfl
                    have qq36 := @RankCircuits.Cash.Proof.cLeaf ℝ qq3 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have qq37 := @RankCircuits.Cash.Proof.azl ℝ qq3 RankCircuits.Cash.Proof.z
                    have qq38 := @RankCircuits.Cash.Proof.both _ qq3 _ _ _ _ _ _ _ qq35 qq36 qq37
                    have qq40 := fun (qq1 : ¬q ≤ 1 / 10) => have qq30 := (@RankCircuits.Cash.Proof.certify _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ qq29 (RankCircuits.Cash.Proof.negLE _ _ _ qq1) :);
                      have qq34 := (@RankCircuits.Cash.Proof.hadd _ qq3 RankCircuits.Cash.Proof.Kind.gt _ _ _ _ qq20 qq30 qq33 :); have qq39 := (@RankCircuits.Cash.Proof.hadd _ qq3 _ RankCircuits.Cash.Proof.Kind.gt _ _ _ qq16 qq34 qq38 :);
                      (@RankCircuits.Cash.Proof.hfalse _ qq3 qq39 :)
                    exact Classical.byContradiction qq40)
        n_pos := pos
        plenty := ll
        high := by rw [←ax ⟨0,lp⟩ ⟨0,pos⟩]; apply high
        b_pos := by positivity
        reach := by
          rw [←mul_add,mul_left_comm (l:ℝ),mul_left_comm (m:ℝ)]
          exact mul_le_mul_of_nonneg_left rr tp.le
      }
    }
    refine le_trans ?_ (P.storm nn s ax ay (P.win_mean nn))
    simp [s,ax,mul_assoc]

namespace Fleet

variable (F : Fleet)

/-- Total packed bonus. -/
def income (h : F.I → ℝ) (z : State F.Slot) : ℝ :=
  ∑ k, h k * (F.patch k).win z

variable {F}

local instance (priority := high) (a b : F.Slot) : Decidable (a=b) := Classical.propDecidable _

/-- Uniform register average of single-copy bonus covers any
strict lower bound on scaled payoff, if totals have enough margin. -/
theorem Wet.survey {R : F.Slot → ℝ} {q : ℝ} (w : F.Wet R q)
    {t : ℝ} (tp : 0 < t) (high : ∀ s, 1/q ≤ t*R s)
    {h : F.I → ℝ} (hn : ∀ k, 0 ≤ h k)
    {b : ℝ} (hb : b < t * F.payoff R q h) :
    ∃ N : ℕ, ∀ (J : Type) [Fintype J] (i : J) (D : F.Slot → ℕ),
      (∀ s, Fintype.card J * (t*R s) + N ≤ D s) →
      b ≤ (∑ m : Reg J D, F.income h (m.copy i)) / Fintype.card (Reg J D) := by
  let A s := t * R s
  have nn : ∀ s, 0 ≤ A s := by
    rintro ⟨k,s⟩; exact mul_nonneg tp.le ((w k).rate s).le
  have mean := Mean.sum fun k => ((F.patch k).win_mean nn).scale (h k)
  unfold income
  refine Apex.survey nn _ ?_ ?_ mean (hb.trans_le ?_)
  · exact fun _ _ le => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((F.patch k).win_mono le)) (hn k)
  · exact fun z => Finset.sum_nonneg fun _ _ => mul_nonneg (hn _) (Nat.cast_nonneg _)
  · rw [payoff,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((F.patch k).win_est (A := A) (fun s => R ⟨k,s⟩) (w k) _ tp high
        (fun _ _ => rfl) (fun _ _ => rfl)) (hn k)

end Fleet
end OAI.NumberTheory.EllipticRank.Apex
