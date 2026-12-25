-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Flowering
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Spin
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.IField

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

open Analytic NumberField

/-- Propagation from gate engines to the sharp packet estimates and analytic
elimination conclusion. Constants uniform in ambient field. -/
theorem propagate [Spectrum.WAPI] : Propagate := by
  obtain ⟨K,_,_,_,sqrt,lift⟩ := common_field
  have : IsTotallyComplex K := tc_of_i sqrt
  intro C h
  have pc := Studio.cutRate_pos C h
  let k := paint (Studio.cutRate C h) + 1
  have pk : 1 ≤ k := by unfold k paint; (set_option backward.isDefEq.respectTransparency false in
                                         have q4 := fun (q1 : ¬1 ≤ 100000000 * Studio.cutRate C h + 1) => have q2 : ((100000000 * Studio.cutRate C h + 1) : ℝ) < 1 := ((not_le.mp q1) :);
                                           (lt_irrefl _ (by linear_combination pc + (1 / 100000000) * q2 : (0 : ℝ) < 0) :)
                                         exact Classical.byContradiction q4)
  refine ⟨k + 8 * lint K + k * lint K ^ 6, by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 _
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                               let q3 := lint K
                                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               let q6 := Cash.Proof.pre q3 6 Cash.Proof.eps
                                               let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k 1 q6)
                                               have q8 := Cash.Proof.preL k _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                                               let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre k 1 Cash.Proof.eps)
                                               have q12 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q13 := Cash.Proof.left0 _ _ _ _ _ q12 (@Cash.Proof.azl ℝ q5 q11)
                                               have q14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                               have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre k 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre k 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q19 := Cash.Proof.both _ _ _ _ _ _ _ q12 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q20 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ k _ q11 _ _ (@Cash.Proof.normAtom ℝ _ k) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q15)
                                                 (@Cash.Proof.ajs ℝ _ q11 _)) pk
                                               have q21 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q20))
                                               have q23 := fun (q10 : Cash.L.D q11 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q11) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q13
                                                 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q10 q14 q21 (@Cash.L.topD ℝ _ _) rfl
                                               have q24 := Cash.Proof.preB q3 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                               have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q24 rfl
                                               have q27 := fun (q4 : Cash.L.D q7 2) => Cash.L.Product.conflict _ _ _ q9 _ 5 _ (Cash.L.refute _ _ q23) (Cash.L.packD _ _ (Cash.Proof.hsq _ _ q25)) q4 rfl
                                               have q28 := @Cash.L.unpackD ℝ q5 q7 Cash.Proof.Kind.ge (Cash.L.refute _ _ q27)
                                               have q29 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                               have q30 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                               have q31 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q32 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                               have q33 := Cash.L.log2Upper _ _ q30 (Cash.Proof.left1 _ _ _ _ _ q31 q32)
                                               have q34 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q35 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q35 rfl
                                               have q37 := Cash.Proof.mulL _ _ _ _ _ _ q34 q36 (@Cash.Proof.aj ℝ _ _ _)
                                               have q38 := Cash.L.posScaleD _ _ _ 1 q29 q37 (Cash.L.packD _ _ q33)
                                               have q39 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q38
                                               have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1109035504, 0, 0⟩) (⟨1109035504, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1109035504, 0, 0⟩) (⟨0, 1600000000, 0⟩) q35 rfl
                                               have q42 := Cash.Proof.mulL _ _ _ _ _ _ q40 q41 (@Cash.Proof.aj ℝ _ _ _)
                                               have q43 := Cash.Proof.hmul _ _ _ _ _ q39 (@Cash.Proof.hpos ℝ q5 (⟨1109035504, 0, 0⟩) rfl) q42
                                               have q44 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                               have q45 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                               have q46 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q47 := Cash.L.log2Lower _ _ q30 (Cash.Proof.left0 _ _ _ _ _ q45 q46)
                                               have q48 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q49 := Cash.Proof.both _ _ _ _ _ _ _ q45 q48 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q50 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q35 rfl
                                               have q52 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj ℝ _ _ _)
                                               have q53 := Cash.L.posScaleD _ _ _ 2 q44 q52 (Cash.L.negD _ _ 1 q49 (Cash.L.packD _ _ q47))
                                               have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                               have q55 := Cash.Proof.both _ _ _ _ _ _ _ q15 q54 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q56 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q55 q53)
                                               have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1109035488, 0, 0⟩) (⟨0, 1109035488, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q58 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1109035488, 0, 0⟩) (⟨1600000000, 0, 0⟩) q35 rfl
                                               have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ _ _ _)
                                               have q60 := Cash.Proof.hmul _ _ _ _ _ q56 (@Cash.Proof.hpos ℝ q5 (⟨1109035488, 0, 0⟩) rfl) q59
                                               have q61 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                               have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 2) q61
                                               have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q62 (@Cash.Proof.ajs ℝ _ _ _)
                                               have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 (And.left (@lint_bound _ _ qi2))
                                               have q65 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q66 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q68 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q69 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                               have q70 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q69 rfl
                                               have q71 := Cash.Proof.mulL _ _ _ _ _ _ q68 q70 (@Cash.Proof.aj ℝ _ _ _)
                                               have q72 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl) q71 (Cash.L.negD _ _ 5 q67 (Cash.L.packD _ _ q64))
                                               have q73 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q74 := Cash.Proof.both _ _ _ _ _ _ _ q15 q73 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q75 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))) Cash.Proof.Kind.ge
                                                 (Cash.L.negD _ _ _ q74 q72)
                                               have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨16, 0, 0⟩) (⟨8, 0, 0⟩) q69 rfl
                                               have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj ℝ _ _ _)
                                               have q79 := Cash.Proof.hmul _ _ _ _ _ q75 (@Cash.Proof.hpos ℝ q5 (⟨16, 0, 0⟩) rfl) q78
                                               have q80 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 1109035488, 0⟩) (⟨0, 16, 0⟩) (⟨0, 1109035504, 0⟩) rfl
                                               have q81 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8, 0, 0⟩
                                                 (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                               have q82 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1109035504, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)))
                                               have q83 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q60 q79 (Cash.Proof.both _ _ _ _ _ _ _ q80 q81 q82)
                                               have q84 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q43 q83 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.right0 ℝ _ _ _ _ _ _
                                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _))
                                               have q85 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                               have q86 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) q85 rfl
                                               have q87 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 8) (@Cash.Proof.normAtom ℝ q5 q3) q86
                                               have q88 := @Cash.Proof.ajs ℝ q5 q11 (Cash.Proof.leaf ⟨8, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                               have q89 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k) q87 q88
                                               have q90 := Cash.Proof.preB q3 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                                               have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
                                               have q92 := Cash.Proof.powSucc _ _ _ _ _ (@Cash.Proof.powDouble ℝ _ q3 1 _ _ (@Cash.Proof.normPowOne ℝ _ q3 _ (@Cash.Proof.normAtom ℝ q5 q3)) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
                                                 (@Cash.Proof.preB ℝ _ q3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)) rfl)) (@Cash.Proof.normAtom ℝ q5 q3) q91
                                               have q93 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 k) (Cash.Proof.powDouble _ _ _ _ q92 q25) q9
                                               have q94 := Cash.Proof.normAdd _ _ _ _ _ q89 q93 (@Cash.Proof.left1 ℝ _ _ q11 q7 _ _ (@Cash.Proof.ajs ℝ _ q11 q7) (@Cash.Proof.aj ℝ _ _ _))
                                               have q95 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                               have q96 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre k 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q97 := Cash.Proof.both _ _ _ _ _ _ _ q96 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q98 := Cash.Proof.both _ _ _ _ _ _ _ q95 q97 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) (Cash.Proof.normNeg _ _ _ q94 q98) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have q101 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q11) Cash.Proof.Kind.ge q21
                                               have q102 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                               have q103 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k 1 q6))
                                               have q104 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 8, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre k 1 q6))
                                               have q105 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q15 q102) (Cash.Proof.left1 _ _ _ _ _ q16 q103) q104
                                               have q109 := fun (q1 : (¬1 ≤ k + 8 * q3 + k * q3 ^ 6 :)) => have q100 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q99 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                 have q106 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q100)) q101 q105 :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q84 q106
                                                 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q95 (@Cash.Proof.azl ℝ _ _)) :); have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q28 q107 q96 :); (Cash.Proof.hfalse q108 :)
                                               exact Classical.byContradiction q109),?_⟩
  intro F _ _ _ i S P law harvest gauss destruction engines
  have : IsTotallyComplex F := tc_of_i i
  obtain ⟨ι⟩ := lift i
  have s : Studio P ι C := ⟨h,engines ι⟩
  have f (j : F →+* F) : Studio P j C := ⟨h,engines j⟩
  exact ⟨Payload.packets pk le_rfl (s.cut.payload pc le_rfl)
      (fun j => (f j).cut.payload pc le_rfl), s.calibrate.2⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
