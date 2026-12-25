-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Sealed
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tariff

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

variable {I : Type} [Laws P]

theorem joint_cap [Fintype I] (x : Desk P α) (f : I → α → A) :
    x.H (fun a i => f i a) ≤ ∑ i, x.H (f i) := by
  have h := cold_sum x 0 Finset.univ (d := fun _ => 1) (fun _ => zero_le_one) f
  simp only [zero_add,cold_zero,one_mul] at h
  change cold x (Test.exact 1 _) ≤ _
  apply le_trans _ h
  refine cold_mono x (Test.exact_le.mpr fun _ _ t => funext fun i => ?_)
  exact t.eq (Test.le_sum (T := fun j => Test.exact 1 (f j)) (Finset.mem_univ i))

variable [Spectrum.WAPI] [IsGalois ℚ K]

open NumberField

theorem dock (ι : K →+* F) (x : Desk P α) (t : Finset I)
    (f : I → α → 𝓞 K) (b : I → Band) :
    ∃ y : Desk P α, y.Dom id x id ∧ x.Carries id y id ∧
      x.e ≤ y.e + ∑ i ∈ t, (b i).ell ∧
      ∀ i ∈ t, PowerTag ι (b i) 1 y (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨x,.refl _ _,.refl _ _, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨y,d,c,e,m⟩ := ih
    obtain ⟨z,h⟩ := Sensors.sensor y (b i) (RingOfIntegers.mapRingHom ι ∘ f i)
    refine ⟨z,h.dom.trans d,c.trans h.carry,?_,?_⟩
    · rw [Finset.sum_insert hi,←add_assoc]; (set_option backward.isDefEq.respectTransparency false in
                                             rename_i qi1 qi2 qi3 _ _ _ _
                                             have q5 := fun (q1 : ¬Desk.e x ≤ Desk.e z + Band.ell (b i) + ∑ x ∈ t, Band.ell (b x)) => have q2 : ((Desk.e z + Band.ell (b i) + ∑ x ∈ t, Band.ell (b x)) : ℝ) < (Desk.e x) := ((not_le.mp q1) :);
                                               have q3 : ((Desk.e y - Desk.e z) : ℝ) ≤ (Band.ell (b i)) := ((@SensorStep.loss _ _ qi2 _ _ _ _ _ _ _ h) :); (lt_irrefl _ (by linear_combination e + q2 + q3 : (0 : ℝ) < 0) :)
                                             exact Classical.byContradiction q5)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|in_t
      · exact PowerTag.one_iff.mpr h.tag
      exact (m j in_t).carry (h.carry.comp (f j))

theorem land [Fintype N] (ι : K →+* F) (x : Desk P α) (t : Finset I)
    (f : I → α → N → 𝓞 K) (b : I → Band) (r : ∀ i, (b i).b ≤ 2*(b i).a)
    {ε : ℝ} (p : 0 < ε) :
    ∃ (c : I → Band) (y : Desk P α), (∀ i, b i ⊆ c i ∧ 2*(c i).a < (c i).b) ∧
      y.Dom id x id ∧ x.Carries id y id ∧
      x.e ≤ y.e + lanes N * (t.card * log 2 + ε) ∧
      ∀ i ∈ t, Mark ι (c i) 1 y (f i) := by
  let δ := ε / (t.card + 1 : ℝ)
  have q : 0 < δ := by unfold δ; positivity
  have big (a : ℝ) (h : 0 < a) : 2*a < 2*a*exp δ := by (set_option backward.isDefEq.respectTransparency false in
                                                        have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let qq5 := Cash.Proof.pre a 1 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps)
                                                        let qq6 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq5)) 1 Cash.Proof.eps
                                                        let qq7 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq6
                                                        let qq8 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                        let qq9 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq8)) 1 Cash.Proof.eps
                                                        let qq10 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq9
                                                        have qq11 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ qq8)
                                                        have qq12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                                        have qq14 := @Cash.Proof.epsL ℝ qq4 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps)
                                                        have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 qq14) rfl
                                                        have qq16 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                        have qq17 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8)
                                                        have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 a) qq16 qq17
                                                        have qq19 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 h
                                                        have qq20 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps))
                                                        have qq21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (rexp δ)) qq16 qq20
                                                        have qq22 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq21 (And.left (Cash.L.Rules.exp δ))
                                                        have qq24 := fun (qq13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq5) 6) => Cash.L.Product.conflict _ _ _ qq15 1 1 _ (Cash.L.packD _ _ qq19) (Cash.L.packD _ _ qq22) qq13 rfl
                                                        have qq25 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq12 (Cash.L.refute _ _ qq24)
                                                        have qq26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                                        have qq27 := @Cash.L.topD ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq8)
                                                        have qq28 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq26 qq27
                                                        have qq29 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq4 qq8) rfl
                                                        have qq30 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq4 2) (@Cash.Proof.normAtom ℝ qq4 a) qq29
                                                        have qq31 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have qq32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ qq30 (@Cash.Proof.normAtom ℝ qq4 (rexp δ)) (@Cash.Proof.mLeaf ℝ _ qq8 _ qq5 _ _ _
                                                          (Cash.Proof.preL a _ _ _ 1 qq14) rfl)) qq31
                                                        have qq33 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq8) (Cash.Proof.leaf ⟨0, 2, 0⟩ qq5)
                                                        have qq35 := @Cash.Proof.cLeaf ℝ qq4 qq5 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                        have qq36 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                        have qq37 := Cash.Proof.both _ _ _ _ _ _ _ qq35 qq36 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                        have qq38 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq5) rfl
                                                        have qq39 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                                        have qq40 := Cash.Proof.mulL _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.aj ℝ _ _ _)
                                                        have qq42 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                                        have qq43 := Cash.Proof.mulL _ _ _ _ _ _ qq12 qq42 (@Cash.Proof.aj ℝ _ _ _)
                                                        have qq47 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq48 := @Cash.Proof.cLeaf ℝ qq4 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq47 qq48 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                        have qq51 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                                                        have qq52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 δ) qq16 qq51
                                                        have qq53 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq52 q
                                                        let qq55 := Cash.Proof.node qq7 (Cash.Proof.node qq10 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps)))
                                                        have qq56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL a _ _ _ 1 qq14) rfl
                                                        have qq57 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq4 (rexp δ)) (@Cash.Proof.normAtom ℝ qq4 (log (rexp δ)))
                                                        have qq58 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ qq5)
                                                        have qq59 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                                                        have qq60 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have qq61 := Cash.Proof.both _ _ _ _ _ _ _ qq48 qq60 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                                        have qq62 := Cash.Proof.left1 _ _ _ _ _ qq61 (@Cash.Proof.azr ℝ qq4 qq7)
                                                        have qq63 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq11 qq57 qq58 qq56 qq59 qq62
                                                        have qq65 := fun (qq54 : Cash.L.D qq55 3) => Cash.L.orClash _ _ _ _ qq63 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq12 (@Cash.L.weaken ℝ _ _ 1 3 rfl
                                                          (Cash.L.refute _ _ qq24))) qq54
                                                        have qq66 := @Cash.L.unpackD ℝ qq4 qq55 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq65)
                                                        have qq67 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) qq55
                                                        have qq68 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq53)) qq66 qq67
                                                        have qq69 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq70 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log (rexp δ))) qq69
                                                        have qq71 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                                                        have qq72 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 δ) qq70 qq71
                                                        have qq73 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq72 (And.right (Cash.L.Rules.exp δ))
                                                        have qq74 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre δ 1 Cash.Proof.eps)
                                                        have qq75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq74 rfl
                                                        have qq76 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps)
                                                        have qq77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq76 rfl
                                                        have qq78 := Cash.Proof.mulL _ _ _ _ _ _ qq75 qq77 (@Cash.Proof.aj ℝ _ _ _)
                                                        have qq79 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq73)) qq78
                                                        have qq80 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have qq81 := Cash.Proof.both _ _ _ _ _ _ _ qq80 (@Cash.Proof.left1 ℝ _ qq7 _ _ qq10 _ (@Cash.Proof.left1 ℝ _ qq10 _ _ _ qq10 qq60 (@Cash.Proof.azr ℝ _ qq10))
                                                          (@Cash.Proof.aj ℝ _ qq7 qq10)) (@Cash.Proof.azl ℝ _ _)
                                                        have qq82 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq68 qq79 qq81
                                                        have qq84 := fun (qq1 : ¬2 * a < 2 * a * rexp δ) => have qq34 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq30 qq32 qq33)
                                                          (Cash.Proof.negLT _ _ _ qq1) :); have qq41 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 1⟩) rfl) qq40 (Cash.L.negD _ _ 5 qq37 (Cash.L.packD _ _ qq34)) :);
                                                          have qq44 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq4 (⟨2, 0, 0⟩) rfl) qq43 qq41 :); have qq46 := (fun (qq3 : Cash.L.D (Cash.Proof.node qq7 qq10) 1) =>
                                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq11 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq8 _ _ rfl) (@Cash.Proof.azr ℝ _ _))
                                                          (@Cash.Proof.left1 ℝ _ qq7 qq10 _ _ qq7 (@Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl) (@Cash.Proof.azr ℝ _ qq7)) _ _ _ _ qq25 qq28 qq44 qq3 rfl :); have qq50 := (@Cash.L.unpackD ℝ qq4
                                                          (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq6) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ qq49 (Cash.L.refute _ _ qq46)) :);
                                                          have qq83 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq50 qq82 (@Cash.Proof.both ℝ _ _ _ qq7 qq10 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq6 _ _ rfl) (@Cash.Proof.cLeaf ℝ _ qq9 _ _ rfl)
                                                          (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq83 :)
                                                        exact Classical.byContradiction qq84)
  let c : I → Band := fun i => ⟨(b i).a,2*(b i).a*exp δ,(b i).pos,
    (lt_of_lt_of_le ((b i).lt) (r i)).trans (big _ (b i).pos)⟩
  have w (i) : (c i).ell = log 2 + δ := by
    simp only [Band.ell,c]; (set_option backward.isDefEq.respectTransparency false in
                             have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let qq3 := (b i).a
                             let qq4 := log (2 * qq3 * rexp δ / qq3)
                             let qq6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             let qq7 := Cash.Proof.pre qq3 1 Cash.Proof.eps
                             let qq8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps)
                             let qq9 := Cash.Proof.pre (log qq3) 1 Cash.Proof.eps
                             let qq10 := Cash.Proof.node (Cash.Proof.node qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)
                             have qq11 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                             have qq12 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)
                             have qq13 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 qq7) rfl
                             have qq14 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normAtom ℝ qq6 (log qq3))
                             have qq15 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
                             have qq16 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq17 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq18 := Cash.Proof.left1 _ _ _ _ _ qq17 (@Cash.Proof.azr ℝ qq6 qq8)
                             have qq19 := Cash.Proof.both _ _ _ _ _ _ _ qq18 qq16 (@Cash.Proof.azr ℝ qq6 qq8)
                             have qq20 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq11 qq14 qq12 qq13 qq15 qq19
                             have qq21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq7) rfl
                             have qq22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq23 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq7)
                             have qq24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq22 qq23
                             have qq25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq24 (Band.pos (b i))
                             have qq26 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq21 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ qq25))
                             have qq27 := fun (qq5 : Cash.L.D qq10 3) => Cash.L.orClash _ _ _ _ qq20 qq26 qq5
                             have qq28 := @Cash.L.unpackD ℝ qq6 qq10 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq27)
                             have qq29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq9) rfl
                             have qq30 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                             have qq31 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq30 rfl
                             have qq32 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps)
                             have qq33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq32 (@Eq.refl Bool true)
                             have qq34 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                               ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                             have qq35 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                               (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
                             have qq36 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq33 qq31 qq34) qq29 qq35
                             have qq37 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log (rexp δ))) qq37
                             have qq39 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                             have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 δ) qq38 qq39
                             have qq41 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq40 (And.right (Cash.L.Rules.exp δ))
                             have qq42 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq28 qq36) (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq41)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                               (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                             let qq44 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps)))) 1 Cash.Proof.eps
                             let qq45 := Cash.Proof.node (Cash.Proof.node qq8 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                             have qq46 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 (rexp δ)) (@Cash.Proof.normAtom ℝ qq6 (log (rexp δ)))
                             have qq47 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps)))
                             have qq48 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps)
                             have qq49 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq48) rfl
                             have qq50 := @Cash.Proof.aj ℝ qq6 qq8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                             have qq51 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq52 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq53 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44)
                             have qq54 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44)
                             have qq55 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq52 qq53) qq51 qq54
                             have qq56 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq12 qq46 qq47 qq49 qq50 qq55
                             let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps))
                             have qq59 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps))
                             have qq60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (rexp δ)) qq22 qq59
                             have qq61 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq60 (And.left (Cash.L.Rules.exp δ))
                             have qq62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq3 _ _ _ 1 qq48) rfl
                             have qq64 := fun (qq57 : Cash.L.D qq58 6) => Cash.L.Product.conflict _ _ _ qq62 1 1 _ (Cash.L.packD _ _ qq25) (Cash.L.packD _ _ qq61) qq57 (@Eq.refl Bool true)
                             have qq65 := @Cash.L.weaken ℝ _ qq58 1 3 rfl (Cash.L.refute _ _ qq64)
                             have qq66 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 Cash.Proof.eps))
                             have qq67 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq66 (@Eq.refl Bool true)
                             have qq68 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq67 qq65
                             have qq69 := @Cash.Proof.cLeaf ℝ qq6 qq44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq70 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ qq7)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq71 := Cash.Proof.both _ _ _ _ _ _ _ qq70 qq69 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq72 := Cash.Proof.both _ _ _ _ _ _ _ qq71 qq37 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq74 := fun (qq43 : Cash.L.D qq45 3) => Cash.L.orClash _ _ _ _ qq56 qq68 (Cash.L.negD _ _ _ qq72 qq43)
                             have qq75 := @Cash.L.unpackD ℝ qq6 qq45 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq74)
                             have qq76 := Cash.L.packD _ _ (@Cash.L.linkSame ℝ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _)) qq11 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ qq17
                               (@Cash.Proof.azl ℝ _ _)))
                             have qq77 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq78 := Cash.Proof.both _ _ _ _ _ _ _ qq17 qq77 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq79 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                               (log 2) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq78 qq76)
                             have qq80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq30 rfl
                             have qq81 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)
                             have qq82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq81 rfl
                             have qq83 := Cash.Proof.mulL _ _ _ _ _ _ qq80 qq82 (@Cash.Proof.aj ℝ _ _ _)
                             have qq84 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                             have qq85 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44)
                               (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                             have qq86 := @Cash.Proof.aj ℝ qq6 qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                               ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))))
                             have qq87 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq84 qq85) qq86
                             have qq88 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node
                               (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp δ)) 1 Cash.Proof.eps))
                             have qq89 := Cash.Proof.hadd _ _ _ _ _ qq75 (Cash.Proof.heqMul _ _ _ qq79 qq83) (Cash.Proof.left0 _ _ _ _ _ qq87 qq88)
                             have qq90 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps))
                             have qq91 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq92 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps)))
                             have qq93 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                               (log 2) 1 Cash.Proof.eps)))
                             have qq94 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq52 qq90) (Cash.Proof.right0 _ _ _ _ _ qq91 qq92) qq93
                             have qq95 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
                             have qq96 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq44) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                               (log 2) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
                             have qq97 := Cash.Proof.both _ _ _ _ _ _ _ qq94 (Cash.Proof.left1 _ _ _ _ _ qq51 qq95) qq96
                             have qq98 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq42 qq89 qq97
                             have qq99 := @Cash.Proof.cLeaf ℝ qq6 qq9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log qq3)) qq99
                             have qq101 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log qq3⁻¹)) qq101
                             have qq103 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps))
                             have qq104 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq100 qq102 qq103) (And.right (And.right (Cash.L.Rules.inv qq3)))
                             have qq105 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq106 := Cash.Proof.both _ _ _ _ _ _ _ qq105 qq16 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps)
                             have qq108 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq107 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 qq106 (Cash.L.packD _ _ qq104))
                             have qq109 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (log qq3⁻¹) 1 Cash.Proof.eps)
                             have qq110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq109 rfl
                             have qq111 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq9) rfl
                             have qq112 := Cash.Proof.mulL _ _ _ _ _ _ qq110 qq111 (@Cash.Proof.aj ℝ _ _ _)
                             let qq114 := Cash.Proof.pre qq4 1 Cash.Proof.eps
                             let qq115 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq114
                             let qq116 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (Cash.Proof.node qq107 qq115)
                             have qq117 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps)
                             have qq118 := Cash.Proof.preL qq3 _ _ _ 1 (Cash.Proof.preL (rexp δ) _ _ _ 1 qq117)
                             have qq119 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq118 (@Eq.refl Bool true)
                             have qq120 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normMul ℝ _ _ qq3 _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ qq6 qq3) qq13) (@Cash.Proof.normAtom ℝ qq6
                               (rexp δ)) qq49) (@Cash.Proof.normAtom ℝ qq6 (qq3⁻¹)) qq119
                             have qq121 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ qq3) qq120) (@Cash.Proof.normAtom ℝ qq6 qq4)
                             have qq122 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq47 (@Cash.L.linkGiven ℝ _ _ _ _ qq107 (@Cash.Proof.invOther ℝ _ qq3 qq3 _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normAtom ℝ qq6 qq3)
                               (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ qq6 (log qq3⁻¹))) qq121 qq119 (@Cash.Proof.aj ℝ _ _ qq107) (@Cash.Proof.both ℝ _ _ _ _ qq107 _ _ _ qq69 (@Cash.Proof.left0 ℝ _ _ _ qq107 _ _ qq105
                               (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                             let qq124 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 (Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps)))
                             have qq126 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq3))
                             have qq132 := @Cash.Proof.cLeaf ℝ qq6 qq7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq133 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) qq132
                             have qq134 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq7)
                             have qq135 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) qq133 qq134
                             have qq138 := fun (qq131 : qq3 ≤ 0) => have qq136 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq135 qq131 :); have qq137 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq136) (Cash.L.negD _ _ 1 qq132
                               (Cash.L.packD _ _ qq25)) :); (Cash.L.botD _ qq137 :)
                             have qq139 := fun (qq125 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps)) 6) => have qq130 := (fun (qq127 : 0 < qq3⁻¹) => have qq128 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                               (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (qq3⁻¹)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq6) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq127 :);
                               have qq129 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq128) qq125 :); (Cash.L.botD _ qq129 :) :); (Or.elim (And.left qq126) qq130 qq138 :)
                             have qq140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq118 rfl
                             have qq142 := fun (qq123 : Cash.L.D qq124 6) => Cash.L.Product.conflict _ _ _ qq140 _ _ _ (Cash.L.refute _ _ qq64) (Cash.L.refute _ _ qq139) qq123 (@Eq.refl Bool true)
                             have qq143 := @Cash.L.weaken ℝ _ qq124 1 3 rfl (Cash.L.refute _ _ qq142)
                             have qq144 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq3 1 (Cash.Proof.pre (rexp δ) 1 (Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps)))
                             have qq145 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq144 (@Eq.refl Bool true)
                             have qq146 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq145 qq143
                             have qq147 := @Cash.Proof.cLeaf ℝ qq6 qq44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq148 := @Cash.Proof.cLeaf ℝ qq6 qq114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have qq149 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq148 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq150 := Cash.Proof.both _ _ _ _ _ _ _ qq147 qq149 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq152 := fun (qq113 : Cash.L.D qq116 3) => Cash.L.orClash _ _ _ _ qq122 qq146 (Cash.L.negD _ _ _ qq150 qq113)
                             have qq153 := @Cash.L.unpackD ℝ qq6 qq116 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq152)
                             have qq154 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9)
                             have qq155 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq115
                             have qq156 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq105 qq154) qq155
                             have qq157 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq44) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq9) qq115)
                             have qq158 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq108 qq112) qq153 (Cash.Proof.right1 _ _ _ _ _ qq156 qq157)
                             have qq159 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                             have qq160 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))
                             have qq161 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq69 qq159) qq160
                             have qq162 := Cash.Proof.right0 _ _ _ _ _ qq99 (@Cash.Proof.azl ℝ qq6 qq115)
                             have qq163 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) qq115
                             have qq164 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq98 qq158 (Cash.Proof.both _ _ _ _ _ _ _ qq161 qq162 qq163)
                             have qq168 := fun (qq166 : Cash.Proof.cmp Cash.Proof.Kind.gt qq4 (log 2 + δ)) => Cash.Proof.certify _ _ _ _ (@Cash.Proof.normSub ℝ _ _ qq4 _ qq115 _ (@Cash.Proof.normAdd ℝ _ _ δ _ _ _
                               (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ qq6 δ) (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ qq4 _ qq115 (@Cash.Proof.normAtom ℝ qq6 qq4) (@Cash.Proof.cLeaf ℝ _ qq114 _ _
                               (@Eq.refl Bool true))) qq163) qq166
                             have qq170 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (log 2)) (@Cash.Proof.normAtom ℝ qq6 δ) (@Cash.Proof.ajs ℝ _ _ _)
                             have qq171 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre δ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have qq172 := Cash.Proof.both _ _ _ _ _ _ _ qq171 qq77 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                             have qq173 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq114) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                               (log 2) 1 Cash.Proof.eps)))
                             have qq174 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq4) (Cash.Proof.normNeg _ _ _ qq170 qq172) qq173
                             have qq175 := fun (qq169 : Cash.Proof.cmp Cash.Proof.Kind.gt (log 2 + δ) qq4) => Cash.Proof.certify _ _ _ _ qq174 qq169
                             have qq180 := fun (qq1 : ¬qq4 = log 2 + δ) => have qq176 := (Or.imp qq168 qq175 (Cash.Proof.neCases _ _ _ qq1) :); have qq178 := (fun (qq165 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                               ⟨1, 0, 0⟩ (Cash.Proof.pre δ 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log 2) 1 Cash.Proof.eps))) qq115) 4) => Cash.L.orClash _ _ _ _ qq176 (@Cash.L.weaken ℝ _ _ 4 6
                               (@Eq.refl Bool true) qq165) (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ qq115 _ _ _ _ _ qq172 qq148 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.L.weaken ℝ _ _ 4 5 (@Eq.refl Bool true) qq165)) :);
                               have qq179 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ Cash.Proof.Kind.eq qq164) (Cash.L.refute _ _ qq178) :); (Cash.L.botD _ qq179 :)
                             exact Classical.byContradiction qq180)
  obtain ⟨y,d,e,h,m⟩ := dock ι x (t ×ˢ (Finset.univ : Finset N))
    (fun j a => f j.1 a j.2) (fun j => c j.1)
  refine ⟨c,y,?_,d,e,h.trans ?_,fun i hi l =>
    m (i,l) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)⟩
  · exact fun i => ⟨Band.subset_iff.mpr ⟨le_rfl, (r i).trans (big _ (b i).pos).le⟩,
      big _ (b i).pos⟩
  · simp only [w,Finset.sum_const,Finset.card_product,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul]
    have lo : t.card * δ ≤ ε := by (set_option backward.isDefEq.respectTransparency false in
                                    let qq2 : ℝ := Nat.cast (Finset.card t)
                                    let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    let qq5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)
                                    let qq6 := Cash.Proof.pre (Cash.L.Lg qq5) 1 Cash.Proof.eps
                                    let qq7 := qq2 + 1
                                    let qq8 := Cash.Proof.pre (log qq7) 1 Cash.Proof.eps
                                    have qq9 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq10 := Cash.Proof.right0 _ _ _ _ _ qq9 (@Cash.Proof.azl ℝ qq4 qq5)
                                    let qq12 := qq7⁻¹
                                    let qq13 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                    have qq14 := Cash.Proof.preL qq2 _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                                    have qq15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR ε _ _ _ 1 qq14) (@Eq.refl Bool true)
                                    let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 qq13)
                                    have qq18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps)
                                    have qq20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 ε) qq18 (@Cash.Proof.azr ℝ qq4 qq19)
                                    have qq21 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq20 p
                                    have qq23 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq4 qq7))
                                    have qq29 := @Cash.Proof.ajs ℝ qq4 qq5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                    have qq30 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normOne ℝ qq4) qq29
                                    have qq31 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq32 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    have qq34 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps)))
                                    have qq35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (Cash.Proof.normNeg _ _ _ qq30 qq33) qq34
                                    have qq38 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
                                    have qq39 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    have qq40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq39 (@Cash.Proof.azr ℝ qq4 qq5)
                                    have qq41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq40 (@Cash.Rules.natNonneg ℝ qq4 (Finset.card t))
                                    have qq43 := fun (qq37 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) qq5) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ qq7 _ _ qq30
                                      (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) qq29 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq37 qq38 (Cash.L.packD _ _ qq41) (@Cash.L.topD ℝ _ _) rfl
                                    have qq45 := fun (qq28 : qq7 ≤ 0) => have qq36 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq35 qq28 :); have qq44 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq36) (Cash.L.negD _ _ _ qq33
                                      (Cash.L.refute _ _ qq43)) :); (Cash.L.botD _ qq44 :)
                                    have qq46 := fun (qq22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq13) 6) => have qq27 := (fun (qq24 : 0 < qq12) => have qq25 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                      (@Cash.Proof.normSub ℝ _ qq12 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq24 :);
                                      have qq26 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ qq25) qq22 :); (Cash.L.botD _ qq26 :) :); (Or.elim (And.left qq23) qq27 qq45 :)
                                    have qq47 := Cash.Proof.preL ε _ _ _ 1 (@Cash.Proof.epsL ℝ qq4 qq13)
                                    have qq48 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq47 rfl
                                    have qq50 := fun (qq16 : Cash.L.D qq17 6) => Cash.L.Product.conflict _ _ _ qq48 1 _ _ (Cash.L.packD _ _ qq21) (Cash.L.refute _ _ qq46) qq16 (@Eq.refl Bool true)
                                    let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre ε 1 (Cash.Proof.pre qq2 1 qq13))
                                    have qq53 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq54 := Cash.Proof.left1 _ _ _ _ _ qq53 (@Cash.Proof.azr ℝ qq4 qq52)
                                    have qq55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Eq.trans ℝ _ _ qq17 (@Cash.Rules.div_rule ℝ _ ε qq7) (@Cash.Proof.normMul ℝ _ ε qq12 qq19 _ qq17 (@Cash.Proof.normAtom ℝ qq4 ε)
                                      (@Cash.Proof.normAtom ℝ _ qq12) qq48)) qq15
                                    have qq56 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre ε 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq57 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 ε) qq56
                                    have qq58 := @Cash.Proof.aj ℝ qq4 qq52 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre ε 1 Cash.Proof.eps))
                                    have qq60 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    let qq61 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps)
                                    have qq62 := Cash.Proof.left1 _ _ _ _ _ qq60 (@Cash.Proof.azr ℝ qq4 qq61)
                                    let qq63 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)
                                    let qq64 := Cash.Proof.node qq61 qq63
                                    have qq71 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq72 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq73 := Cash.Proof.both _ _ _ _ _ _ _ qq71 qq72 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    let qq74 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq6
                                    let qq75 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                    let qq82 := Cash.Proof.pre (Cash.L.Lg qq17) 1 Cash.Proof.eps
                                    let qq83 := Cash.Proof.node qq61 (Cash.Proof.node qq74 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq82))
                                    have qq84 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq82)
                                    have qq85 := @Cash.Proof.cLeaf ℝ qq4 qq6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq86 := @Cash.Proof.cLeaf ℝ qq4 qq82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq87 := Cash.Proof.both _ _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    have qq88 := Cash.Proof.left1 _ _ _ _ _ qq87 (@Cash.Proof.azr ℝ qq4 qq61)
                                    have qq89 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq5) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq17)
                                      (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq52) qq15 qq84 qq88
                                    have qq93 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps)
                                    have qq94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq93 (@Eq.refl Bool true)
                                    have qq95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq6) rfl
                                    have qq96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq82) rfl
                                    have qq97 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq82))
                                    have qq98 := Cash.Proof.mulL _ _ _ _ _ _ qq94 (Cash.Proof.mulL _ _ _ _ _ _ qq95 qq96 qq84) qq97
                                    let qq100 := Cash.Proof.pre (log qq7⁻¹) 1 Cash.Proof.eps
                                    let qq101 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq82) (Cash.Proof.node qq63 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq100))
                                    have qq102 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ qq7 qq7 _ _ qq30 qq30 (@Cash.Proof.normAtom ℝ _ qq12)) (@Cash.Proof.normAtom ℝ _ _)
                                    let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq100
                                    have qq104 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) qq103
                                    have qq105 := @Cash.Proof.cLeaf ℝ qq4 qq100 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have qq106 := Cash.Proof.both _ _ _ _ _ _ _ qq60 qq105 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
                                    have qq107 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq82)
                                    have qq108 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq19) qq102 (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq17) qq48 qq104
                                      (Cash.Proof.left1 _ _ _ _ _ qq106 qq107)
                                    have qq109 := @Cash.L.weaken ℝ _ qq17 1 3 rfl (Cash.L.refute _ _ qq50)
                                    have qq110 := fun (qq99 : Cash.L.D qq101 3) => Cash.L.orClash _ _ _ _ qq108 qq109 qq99
                                    have qq111 := @Cash.L.unpackD ℝ qq4 qq101 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq110)
                                    have qq112 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq82) rfl
                                    have qq113 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq100) rfl
                                    have qq114 := @Cash.Proof.epsR ℝ qq4 (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)
                                    have qq115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) qq114 (@Eq.refl Bool true)
                                    have qq116 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq82) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) qq103)
                                    have qq117 := Cash.Proof.mulL _ _ _ _ _ _ qq112 (Cash.Proof.mulL _ _ _ _ _ _ qq115 qq113 qq104) qq116
                                    have qq118 := @Cash.Proof.cLeaf ℝ qq4 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 (log qq7)) qq118
                                    have qq120 := @Cash.Proof.cLeaf ℝ qq4 qq100 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq121 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq120
                                    have qq122 := @Cash.Proof.ajs ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq100)
                                    have qq123 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq119 qq121 qq122) (And.right (And.right (Cash.L.Rules.inv qq7)))
                                    have qq124 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq103 qq75 _ _ _ qq105 qq72 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (Cash.L.packD _ _ qq123)
                                    have qq125 := @Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq103 qq75) Cash.Proof.Kind.eq qq124
                                    have qq126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq100) rfl
                                    have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq4 qq8) rfl
                                    have qq128 := Cash.Proof.mulL _ _ _ _ _ _ qq126 qq127 (@Cash.Proof.aj ℝ _ _ _)
                                    have qq129 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                    have qq130 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                    have qq131 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq120 qq129) qq130
                                    have qq132 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq82) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8))
                                    have qq133 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq111 qq117) (Cash.Proof.heqMul _ _ _ qq125 qq128) (Cash.Proof.left1 _ _ _ _ _ qq131 qq132)
                                    have qq134 := @Cash.Proof.cLeaf ℝ qq4 qq82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have qq135 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6)
                                    have qq136 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8))
                                    have qq137 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq134 qq135) qq136
                                    have qq138 := @Cash.Proof.aj ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.node (Cash.Proof.leaf
                                      ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)))
                                    have qq142 := fun (qq1 : ¬qq2 * δ ≤ ε) => have qq59 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq55 qq57 qq58) (Cash.Proof.negLE _ _ _ qq1) :); have qq66 := (fun
                                      (qq51 : Cash.L.D qq52 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq52) (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq19) qq54 qq62 _ 1 1 _ qq51
                                      (Cash.L.packD _ _ qq21) (Cash.L.packD _ _ qq59) (@Cash.L.topD ℝ qq4 qq64) (@Eq.refl Bool true) :); have qq68 := (fun (qq11 : Cash.L.D qq5 6) => Cash.L.Product.conflict _ _ _ qq15 _ _ _ qq11
                                      (Cash.L.refute _ _ qq50) (Cash.L.refute _ _ qq66) rfl :); have qq70 := (fun (qq3 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq6) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)) 5) =>
                                      Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq5) (@Cash.L.linkGiven ℝ _ _ qq7 _ _ (@Cash.Proof.normAdd ℝ _ qq2 _ qq5 _ _ (@Cash.Proof.normAtom ℝ _ qq2)
                                      (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ qq5 _)) (@Cash.Proof.normAtom ℝ _ _)) qq10 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq8 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 2 _
                                      (Cash.L.refute _ _ qq68) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 1 qq31 qq38) qq3 rfl :); have qq76 := (@Cash.L.unpackD ℝ qq4 (Cash.Proof.node qq74 qq75) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ qq73
                                      (Cash.L.refute _ _ qq70)) :); have qq79 := (fun (qq77 : Cash.L.D qq64 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq52)
                                      (@Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw qq19) qq54 qq62 _ 1 1 _ (@Cash.L.topD ℝ qq4 qq52) (Cash.L.packD _ _ qq21) (Cash.L.packD _ _ qq59) qq77 rfl :);
                                      have qq80 := (@Cash.L.unpackD ℝ qq4 qq64 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq79) :); have qq90 := (@Cash.L.weaken ℝ _ qq52 1 3 rfl (Cash.L.refute _ _ qq66) :); have qq91 := (fun
                                      (qq81 : Cash.L.D qq83 3) => Cash.L.orClash _ _ _ _ qq89 qq90 qq81 :); have qq92 := (@Cash.L.unpackD ℝ qq4 qq83 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq91) :);
                                      have qq139 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq92 qq98) qq133 (Cash.Proof.left1 _ _ _ _ _ qq137 qq138) :);
                                      have qq140 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq80 qq139 (@Cash.Proof.both ℝ _ qq61 qq63 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ _ _ qq63 _ _
                                      (@Cash.Proof.right0 ℝ _ _ _ qq63 _ _ qq60 qq129) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.azl ℝ _ _)) :); have qq141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq76 qq140
                                      (@Cash.Proof.both ℝ _ qq74 qq75 _ _ _ _ _ qq85 qq118 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) :); (Cash.Proof.hfalse qq141 :)
                                    exact Classical.byContradiction qq142)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 _ _ _ _ _ qqi3
     have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq3 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Fintype.card N)
     have qq7 := fun (qq1 : ¬Desk.e y + Nat.cast (Finset.card t) * Nat.cast (Fintype.card N) * (log 2 + δ) ≤ Desk.e y + Nat.cast (Fintype.card N) * (Nat.cast (Finset.card t) * log 2 + ε)) =>
       have qq4 : (0 : ℝ) ≤ (Nat.cast (Fintype.card N)) := (qq3 :); have qq5 : ((Desk.e y + Nat.cast (Fintype.card N) * (Nat.cast (Finset.card t) * log 2 + ε)) : ℝ) < (Desk.e y + Nat.cast (Finset.card t) * Nat.cast
                                                                      (Fintype.card N) * (log 2 + δ)) := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr qq4) (sub_nonneg.mpr lo)) + qq5 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq7)

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
