-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Dye
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Overlap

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

/-- Single-color branch at all orders and finite precisions. -/
def Payload (P : Setup F S) (ι : K →+* F) (C : ℝ) :=
  ∀ (b : Band), b.b ≤ 2*b.a → ∀ m : ℕ, 0 < m →
  ∀ w, HR.rad K ≤ exp w → ∀ B, Finset.Nonempty B → Small w B →
  ∀ g, 1 ≤ g →
    ∃ x : Batch P K, x.Tagged ι b m ∧ Uses B x ∧
      log B.card - m*b.ell - dimℚ K * m * exp (-g) ≤ x.e ∧
      x.h ≤ m*b.mu * load K C b.ell m w g

theorem Cut.payload [Spectrum.WAPI] [IsGalois ℚ K] [Laws P]
    {ι : K →+* F} {C D : ℝ} (cut : Cut P ι D) (d : 1 ≤ D)
    (c : paint D + 1 ≤ C) :
    Payload P ι C := by
  intro b ratio m pos w wide B ne small g hg
  have r := ell_one b ratio
  obtain ⟨s,t,i,j,o,e,money⟩ := split_band b ratio
    (by positivity : 0 < exp (-g) / 2) (load K (paint D) b.ell m w g)
  obtain ⟨x,p⟩ := cut.mask d s i.short _ b.ell_pos r i.length pos wide hg
  obtain ⟨y,q⟩ := cut.mask d t j.short _ b.ell_pos r j.length pos wide hg
  let N := x.I × y.I
  obtain ⟨v,uses,ve,vh⟩ := full P N B ne
  obtain ⟨u,uu,tag,_,e₁,h₁⟩ :=
    (p.copy (x.copy_spread (Equiv.refl N))).dye (v := v) pos wide hg small uses
  obtain ⟨z,last,tag₂,carry,e₂,h₂⟩ :=
    (q.copy (y.copy_spread (Equiv.prodComm x.I y.I))).dye (v := u) pos wide hg small uu
  refine ⟨z.batch,o.batch (fun l => (tag l).carry (carry.comp (fun f => f l))) tag₂,last,?_,?_⟩
  · have start : log B.card = v.batch.e :=
      mul_left_cancel₀ (lane_pos N).ne' (by rw [lanes_e,ve])
    have slack : exp (-g)/2 ≤ dimℚ K * exp (-g)/2 := by (set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qqi1 qqi2 _ _ _ _
                                                         let qq2 := rexp (-g)
                                                         have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                         have qq4 := @NumberField.to_charZero _ _ qqi2
                                                         let qq5 : ℝ := Nat.cast (finrank ℚ K)
                                                         let qq7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                         let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 Cash.Proof.eps)
                                                         let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps)
                                                         have qq10 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq11 := Cash.Proof.left0 _ _ _ _ _ qq10 (@Cash.Proof.azl ℝ qq7 qq8)
                                                         have qq12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq7 (⟨1, 0, 0⟩) rfl)
                                                         have qq13 := @Cash.Proof.cLeaf ℝ qq7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq7) qq13
                                                         have qq15 := @Cash.Proof.ajs ℝ qq7 qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                         have qq16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) qq14 qq15
                                                         have qq17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq16 (@deg_one _ _ qqi2)
                                                         have qq18 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq5 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq19 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq18 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq20 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq5 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq21 := Cash.Proof.both _ _ _ _ _ _ _ qq13 qq20 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq22 := Cash.L.negD _ _ 6 qq21 (Cash.L.negD _ _ 5 qq19 (Cash.L.packD _ _ qq17))
                                                         have qq24 := fun (qq6 : Cash.L.D qq9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) (@Cash.L.linkOne ℝ qq7 Cash.L.Rules.realLaw) qq11
                                                           (@Cash.Proof.azr ℝ qq7 qq9) _ 1 5 _ (@Cash.L.topD ℝ qq7 qq8) qq12 qq22 qq6 rfl
                                                         have qq25 := @Cash.L.unpackD ℝ qq7 qq9 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq24)
                                                         let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                                         let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps))
                                                         let qq29 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)
                                                         let qq30 := Cash.Proof.node qq27 qq29
                                                         have qq34 := fun (qq32 : Cash.L.D qq8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) (@Cash.L.linkOne ℝ qq7 Cash.L.Rules.realLaw) qq11
                                                           (@Cash.Proof.azr ℝ qq7 qq9) _ 1 5 _ qq32 qq12 qq22 (@Cash.L.topD ℝ qq7 qq9) rfl
                                                         have qq35 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                           (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                                         have qq37 := fun (qq31 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ qq5 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _
                                                           (Cash.L.refute _ _ qq34) (Cash.L.packD _ _ qq35) qq31 rfl
                                                         have qq38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps) rfl
                                                         have qq39 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ qq7 2) qq38
                                                         have qq40 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                                                         have qq41 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq40 rfl
                                                         have qq42 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) qq39 qq41
                                                         have qq43 := @Cash.Proof.epsL ℝ qq7 (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                                                         have qq44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq5 _ _ _ 1 qq43) rfl
                                                         have qq45 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq5) (@Cash.Proof.normAtom ℝ qq7 qq2) qq44
                                                         have qq46 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps))
                                                         have qq47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) qq46 (@Eq.refl Bool true)
                                                         have qq48 := Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) (Cash.Proof.normMul _ _ _ _ _ qq45 qq39 qq47)
                                                         have qq49 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps)) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                                         have qq50 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ qq7 qq2 2) qq42) (Cash.Proof.normNeg _ _ _ qq48 qq49) (@Cash.Proof.aj ℝ _ _ _)
                                                         have qq52 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) qq40 rfl
                                                         have qq53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) qq46 rfl
                                                         have qq54 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq5 1
                                                           (Cash.Proof.pre qq2 1 Cash.Proof.eps)))
                                                         have qq56 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq57 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq5 1 (Cash.Proof.pre qq2 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq58 := Cash.Proof.both _ _ _ _ _ _ _ qq56 qq57 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq59 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq2) (@Cash.Proof.normAtom ℝ qq7 (log qq2))
                                                         have qq60 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq61 := Cash.Proof.left0 _ _ _ _ _ qq60 (@Cash.Proof.azl ℝ qq7 qq28)
                                                         have qq62 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq63 := @Cash.Proof.azl ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
                                                         have qq64 := @Cash.L.topD ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))
                                                         have qq65 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq66 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq67 := Cash.Proof.both _ _ _ _ _ _ _ qq65 qq66 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         let qq72 := Cash.Proof.node (Cash.Proof.node qq27 qq9) qq29
                                                         have qq73 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                         have qq74 := Cash.Proof.both _ _ _ _ _ _ _ qq62 qq73 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq75 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq8) qq59 (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) qq44
                                                           (@Cash.Proof.ajs ℝ qq7 qq9 qq27) (Cash.Proof.left0 _ _ _ _ _ qq74 qq63)
                                                         have qq76 := @Cash.L.weaken ℝ _ qq28 1 3 rfl (Cash.L.refute _ _ qq37)
                                                         have qq77 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                         have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq65 qq77 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq79 := Cash.Proof.both _ _ _ _ _ _ _ qq78 qq66 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
                                                         have qq81 := fun (qq71 : Cash.L.D qq72 3) => Cash.L.orClash _ _ _ _ qq75 qq76 (Cash.L.negD _ _ _ qq79 qq71)
                                                         have qq82 := @Cash.L.unpackD ℝ qq7 qq72 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq81)
                                                         have qq83 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)
                                                         have qq84 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq83 rfl
                                                         have qq85 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps)
                                                         have qq86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq85 (@Eq.refl Bool true)
                                                         have qq87 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq8) 1 Cash.Proof.eps))
                                                         have qq88 := @Cash.Proof.epsR ℝ qq7 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)
                                                         have qq89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq88 (@Eq.refl Bool true)
                                                         have qq90 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq2) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                           (Cash.L.Lg qq8) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
                                                         have qq91 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq84 qq86 qq87) qq89 qq90
                                                         have qq94 := fun (qq1 : ¬qq2 / 2 ≤ qq5 * qq2 / 2) => have qq51 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq50 (@Cash.Proof.negLE ℝ _ _ _ qq1) :);
                                                           have qq55 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq52 qq53 qq54) (Cash.L.packD _ _ qq51) :); have qq69 := (fun
                                                           (qq26 : Cash.L.D qq30 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq7 Cash.L.Rules.realLaw qq28) qq59 qq61 (Cash.Proof.left0 _ _ _ _ _ qq62 qq63) _ _ 2 5
                                                           (Cash.L.refute _ _ qq37) qq64 (Cash.L.negD _ _ _ qq58 qq55) (Cash.L.negD _ _ _ qq67 qq26) (@Eq.refl Bool true) :); have qq70 := (@Cash.L.unpackD ℝ qq7 qq30 Cash.Proof.Kind.gt
                                                           (Cash.L.refute _ _ qq69) :); have qq92 := (Cash.Proof.hadd _ _ _ _ _ qq70 (Cash.Proof.heqMul _ _ _ qq82 qq91) (@Cash.Proof.both ℝ _ qq27 qq29 _ _ _ _ _
                                                           (@Cash.Proof.right0 ℝ _ _ _ qq27 _ _ qq65 (@Cash.Proof.azl ℝ _ _)) qq66 (@Cash.Proof.azr ℝ _ _)) :); have qq93 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq25 qq92 qq77 :);
                                                           (Cash.Proof.hfalse qq93 :)
                                                         exact Classical.byContradiction qq94)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 _ _ _ _
     have qq2 := @NumberField.to_charZero _ _ qqi4
     have qq3 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qqi2 S P K qqi3 x) (@Batch.lanes_ne _ _ qqi2 S P K qqi3 y)
     have qq4 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) m
     have qq9 := fun (qq1 : ¬log (Nat.cast (Finset.card B)) - Nat.cast m * Band.ell b - Nat.cast (finrank ℚ K) * Nat.cast m * rexp (-g) ≤ Batch.e (Batch.On.batch z)) => have qq5 : (0 : ℝ) ≤ (Nat.cast m) := (qq4 :);
       have qq6 : ((Batch.e (Batch.On.batch z)) : ℝ) < (log (Nat.cast (Finset.card B)) - Nat.cast m * Band.ell b - Nat.cast (finrank ℚ K) * Nat.cast m * rexp (-g)) := ((not_le.mp qq1) :); have qq7 : (0 : ℝ) ≤ (Nat.cast m) := (qq4 :);
       (lt_irrefl _ (by linear_combination 2 * (mul_nonneg (sub_nonneg.mpr qq5) (sub_nonneg.mpr e)) + 2 * qq6 + 2 * (mul_nonneg (sub_nonneg.mpr qq7) (sub_nonneg.mpr slack)) + 2 * e₂ + 2 * e₁ + 2 * start : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq9)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 _ _ _ _
     have qq2 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qqi2 S P K qqi3 x) (@Batch.lanes_ne _ _ qqi2 S P K qqi3 y)
     have qq3 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) m
     have qq6 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have qq7 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have qq11 := fun (qq8 : ¬1 ≤ C - paint D) => have qq9 : ((C - paint D) : ℝ) < 1 := ((not_le.mp qq8) :); (lt_irrefl _ (by linear_combination qq9 + c : (0 : ℝ) < 0) :)
     have qq12 := @le_rfl ℝ instPreorder (load K (paint D) (Band.ell b) m w g)
     have qq13 := @add_le_add _ _ _ qq7 (@covariant_swap_add_of_covariant_add _ _ _ qq7) _ _ _ _ qq12 (Classical.byContradiction qq11)
     have qq17 := fun (qq14 : ¬paint D ≤ C) => have qq15 : (C : ℝ) < (paint D) := ((not_le.mp qq14) :); (lt_irrefl _ (by linear_combination c + qq15 : (0 : ℝ) < 0) :)
     have qq18 := @load_slack _ _ qqi4 _ _ _ w _ m (Classical.byContradiction qq17) (Band.ell_pos b) r hg
     have qq20 := @Cash.Proof.epsL ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b) (nat_lit 1) (@Cash.Proof.eps ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))
     have qq21 := @Cash.Proof.preL _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) _ _ _ 1 qq20
     have qq22 := @Cash.Proof.mLeaf _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
     have qq23 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m)
     have qq24 := @Cash.Proof.normZero ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     have qq25 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.z ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
     have qq26 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq24 qq25
     have qq27 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
     have qq28 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq23 qq26 qq27
     have qq29 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.ge _ _ _ qq28 qq3
     have qq30 := @Cash.L.packD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq29
     have qq31 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b)
     have qq32 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq24 qq25
     have qq33 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
     have qq34 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq31 qq32 qq33
     have qq35 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq34 (Band.mu_pos b)
     have qq36 := @Cash.L.packD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq35
     have qq37 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) (nat_lit 1) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq38 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) (nat_lit 1) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq39 := @Cash.Proof.normMul _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq23 qq31 qq22
     have qq40 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq39 qq38
     have qq41 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Nat.cast m) (nat_lit 1) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Band.mu b) (nat_lit 1) (@Cash.Proof.eps ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })))))
     have qq42 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ qq24 qq40 qq41
     have qq47 := fun (qq19 : ¬0 ≤ Nat.cast m * Band.mu b) => have qq43 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ qq42 (Cash.Proof.negLE _ _ _ qq19) :);
       have qq44 := (@Cash.L.packD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ qq43 :); have qq45 := (@Cash.L.negD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ 1 qq37 qq44 :);
       (@Cash.L.Product.conflict _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ qq22 5 1 2 qq30 qq36 qq45 rfl :)
     have qq48 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ qq6 (le_trans qq13 qq18) (Classical.byContradiction qq47)
     have qq50 := @IsDomain.toIsCancelMulZero _ _ Real.instIsDomain
     have qq51 := @IsCancelMulZero.toIsLeftCancelMulZero _ _ _ qq50
     have qq52 := @congrArg _ Prop _ _ (fun _a => _a = Nat.cast (Fintype.card N) * 0) (@lanes_h _ _ qqi2 S P K qqi3 _ _ qq2 v)
     have qq53 := @congrArg _ Prop _ _ (fun _a => _a = Nat.cast (Fintype.card N) * 0) vh
     have qq54 := @mul_zero ℝ instMulZeroClassOfSemiring (Nat.cast (Fintype.card N))
     have qq55 := id (@congrArg _ Prop _ _ (fun _a => 0 = _a) qq54)
     have qq56 := Eq.mpr (id qq52) (Eq.mpr (id qq53) (Eq.mpr qq55 rfl))
     have qq57 := @mul_left_cancel₀ _ _ _ qq51 _ _ _ (LT.lt.ne' (@lane_pos _ _ qq2)) qq56
     have qq60 := fun (qq1 : ¬Batch.h (Batch.On.batch z) ≤ Nat.cast m * Band.mu b * load K C (Band.ell b) m w g) => have qq4 : (0 : ℝ) ≤ (Nat.cast m) := (qq3 :);
       have qq5 : ((Nat.cast m * Band.mu b * load K C (Band.ell b) m w g) : ℝ) < (Batch.h (Batch.On.batch z)) := ((not_le.mp qq1) :);
       have qq49 : ((Nat.cast m * Band.mu b * (load K (paint D) (Band.ell b) m w g + 1)) : ℝ) ≤ (Nat.cast m * Band.mu b * load K C (Band.ell b) m w g) := (qq48 :); have qq58 : ((Batch.h (Batch.On.batch v)) : ℝ) = 0 := (qq57 :);
       (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr qq4) (sub_nonneg.mpr money)) + h₁ + qq5 + qq49 + h₂ + qq58 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq60)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
