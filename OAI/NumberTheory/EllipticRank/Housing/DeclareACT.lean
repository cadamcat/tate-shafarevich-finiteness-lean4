-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Housing.Pack
public import OAI.NumberTheory.EllipticRank.Housing.Canon
public import OAI.NumberTheory.EllipticRank.Housing.PanelFrame

@[expose] public section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Housing

open OAI.NumberTheory.EllipticRank Wind Apex ACT

/-- The seven special axes for ACT (vertical plus tags). -/
def mutableAxes (d : ℕ) : Finset (Option (Axis d)) :=
  (Finset.univ : Finset (Option Tag)).image (Option.map Sum.inr)

def actSpec (e : Env) : Spec (Axis e.d) where
  q := e.s^2
  h := e.eps * e.s^10
  δ := e.delta
  P := 1 / e.s^100
  axes := mutableAxes e.d

@[simp] theorem none_mem (e : Env) : none ∈ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem tag_mem (e : Env) (i : Tag) : some (.inr i) ∈ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem ball_not_mem (e : Env) (i : Fin e.d) : some (.inl i) ∉ (actSpec e).axes := by
  simp [actSpec, mutableAxes]

@[simp] theorem axes_card (e : Env) : (actSpec e).axes.card = 7 := by
  unfold actSpec mutableAxes
  dsimp
  rw [Finset.card_image_of_injective]
  · simp [Tag]
  · exact Option.map_injective Sum.inr_injective

variable {e : Env} {S : Stock e.d}

set_option maxHeartbeats 4000000 in
theorem valid_spec (v : e.Valid) : (actSpec e).Valid := by
  constructor
  all_goals first | exact none_mem _ | rw [axes_card]; decide | dsimp [actSpec]; (first
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                     have q4 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q3) rfl
                                                                                     have q5 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                     have q6 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q5
                                                                                     have q7 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q8 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q6 q7
                                                                                     have q9 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q8 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q10 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.Proof.hsq _ _ q4)
                                                                                     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q12 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s)
                                                                                     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q14 := RankCircuits.Cash.Proof.normNeg _ _ _ (RankCircuits.Cash.Proof.powDouble _ _ _ _ q12 q4) q13
                                                                                     have q15 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps))
                                                                                     have q16 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q14 q15
                                                                                     have q20 := fun (q1 : (¬0 < e.s ^ 2 :)) => have q17 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q16
                                                                                       (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q18 := (RankCircuits.Cash.L.negD _ _ 5 q11 (RankCircuits.Cash.L.packD _ _ q17) :);
                                                                                       (RankCircuits.Cash.L.Product.conflict _ _ _ q4 1 1 _ (RankCircuits.Cash.L.packD _ _ q9) (RankCircuits.Cash.L.packD _ _ q9)
                                                                                          (RankCircuits.Cash.L.intersect _ 5 6 q10 q18) rfl :)
                                                                                     exact Classical.byContradiction q20)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                                     let q4 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q5 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                                                                     let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                                     let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q8 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 5⟩ q7)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q9 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q6
                                                                                     have q10 := @RankCircuits.Cash.L.linkOne ℝ q4 RankCircuits.Cash.L.Rules.realLaw
                                                                                     have q11 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q12 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl
                                                                                     have q13 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl
                                                                                     have q14 := @RankCircuits.Cash.Proof.epsL ℝ q4 RankCircuits.Cash.Proof.eps
                                                                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q14 rfl
                                                                                     have q16 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q17 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
                                                                                       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.epsL ℝ _ _) rfl)
                                                                                       (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q11 q12 q13 q15 q16
                                                                                     have q18 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨8, 0, 0⟩) rfl
                                                                                     have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) q14 rfl
                                                                                     have q20 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                     have q21 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q17 q17 q18 q18 q19 q20
                                                                                     have q22 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨125, 0, 0⟩) rfl
                                                                                     have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨125, 0, 0⟩) (⟨15625, 0, 0⟩) q14 rfl
                                                                                     have q24 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                     have q25 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q26 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨25, 0, 0⟩) rfl
                                                                                     have q27 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl
                                                                                     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨25, 0, 0⟩) (⟨5, 0, 0⟩) (⟨125, 0, 0⟩) q14 rfl
                                                                                     have q29 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q30 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
                                                                                       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q14 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q25 q26 q27 q28 q29
                                                                                     have q31 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q30 q30 q22 q22 q23 q24
                                                                                     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨64, 0, 0⟩) rfl
                                                                                     have q33 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨15625, 0, 0⟩) rfl
                                                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) q14 rfl
                                                                                     have q35 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q21 q31 q32 q33 q34 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                     have q36 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999999⟩) rfl
                                                                                     have q37 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000000, 0, 0⟩) rfl
                                                                                     have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                     have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                                                                     have q41 := @RankCircuits.Cash.Proof.azl ℝ q4 RankCircuits.Cash.Proof.z
                                                                                     have q42 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q40 q41
                                                                                     have q43 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q10 q35 q36 q37 q38 q42
                                                                                     have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                                                                     have q45 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q44 (@RankCircuits.Cash.Proof.azl ℝ q4 q6)
                                                                                     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 999999⟩) q14 rfl
                                                                                     have q47 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl
                                                                                     have q48 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q36 q46 (RankCircuits.Cash.L.packD _ _ q47)
                                                                                     have q49 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                                                                     have q51 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q49 q50 q41
                                                                                     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q53 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q44 q52 q41
                                                                                     have q54 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s)
                                                                                     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q14) rfl
                                                                                     have q56 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q54 q55
                                                                                     have q57 := @RankCircuits.Cash.Rules.div_rule ℝ q4 1 ((10 ^ 6 : ℝ) :)
                                                                                     have q58 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 10)
                                                                                     have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨100, 0, 0⟩) q14 rfl
                                                                                     have q60 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q58 q59
                                                                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨10, 0, 0⟩) (⟨1000, 0, 0⟩) q14 rfl
                                                                                     have q62 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q60 (@RankCircuits.Cash.Proof.normNat ℝ q4 10) q61
                                                                                     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000000, 0, 0⟩) q14 rfl
                                                                                     have q64 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q62 q63
                                                                                     have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q66 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) (RankCircuits.Cash.Proof.invConst _ _ _ q64 q65) q46
                                                                                     have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) rfl
                                                                                     have q68 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q57 q66) q67
                                                                                     have q69 := @RankCircuits.Cash.Proof.ajs ℝ q4 q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q70 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q56 q68 q69
                                                                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                                                     have q74 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1000000, 0⟩ q5)
                                                                                     have q75 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q38 q73 q74
                                                                                     have q77 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) q14 rfl
                                                                                     have q78 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q5) rfl
                                                                                     have q79 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 999999⟩ RankCircuits.Cash.Proof.eps) q6
                                                                                     have q80 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79
                                                                                     have q82 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨6, 0, 0⟩) rfl
                                                                                     have q83 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q83 rfl
                                                                                     have q85 := @RankCircuits.Cash.Proof.epsR ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) (⟨6, 0, 0⟩) q85 rfl
                                                                                     have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) (@Eq.refl Bool true)
                                                                                     let q88 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                     have q89 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q88
                                                                                     have q90 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q86 q87 q89
                                                                                     have q91 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q88)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q90 q84 q91
                                                                                     have q96 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                                                     have q97 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q98 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q99 := RankCircuits.Cash.L.log2Upper _ _ q11 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q97 q98)
                                                                                     have q100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q83 rfl
                                                                                     have q102 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q103 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q96 q102 (RankCircuits.Cash.L.packD _ _ q99)
                                                                                     have q104 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q103
                                                                                     have q105 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨332504719337114318973, 0, 2083324999999⟩) rfl
                                                                                     have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨332504719337114318973, 0, 2083324999999⟩)
                                                                                       (⟨332504719337114318973, 0, 2083324999999⟩) q14 rfl
                                                                                     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨332504719337114318973, 0, 2083324999999⟩)
                                                                                       (⟨0, 19188116125068, 83332⟩) q83 rfl
                                                                                     have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q109 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q104 q105 q108
                                                                                     let q111 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                                                                     let q112 := RankCircuits.Cash.Proof.pre e.s 1 q111
                                                                                     let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                                                                                     let q114 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q114
                                                                                     let q116 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q111
                                                                                     let q117 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q116) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                                                                     let q119 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q120 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117)) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q119)
                                                                                     have q121 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q116
                                                                                     have q122 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q118
                                                                                     have q123 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q113
                                                                                     have q124 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q4 q111)
                                                                                     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q124 rfl
                                                                                     let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                                                                     have q127 := @RankCircuits.Cash.Proof.aj ℝ q4 q126 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q119)
                                                                                     have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q130 := @RankCircuits.Cash.Proof.left1 ℝ _ q115 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117) q126 RankCircuits.Cash.Proof.z q115 q129
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q115)
                                                                                     have q131 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q128 (@RankCircuits.Cash.Proof.azr ℝ q4 q115)
                                                                                     have q132 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q121 q122 q123 q125 q127 q131
                                                                                     have q135 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q14
                                                                                     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q135 rfl
                                                                                     let q138 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q139 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q138
                                                                                     have q140 := @RankCircuits.Cash.L.linkAtom ℝ q4 RankCircuits.Cash.L.Rules.realLaw q139
                                                                                     have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                                                     have q142 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q139 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q139 q141 (@RankCircuits.Cash.Proof.azl ℝ q4 q139)
                                                                                     have q143 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1000, 0, 0⟩) rfl
                                                                                     have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q14 rfl
                                                                                     have q145 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q143 q144 (RankCircuits.Cash.L.packD _ _ q47)
                                                                                     have q146 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 999⟩) rfl
                                                                                     have q147 := @RankCircuits.Cash.Proof.normAtom ℝ q4 (Nat.cast e.d)
                                                                                     have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                     have q149 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q4 1000) q148
                                                                                     have q150 := @RankCircuits.Cash.Proof.ajs ℝ q4 q139 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q151 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q147 q149 q150
                                                                                     have q152 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q151 (And.left (Env.Valid.scales v))
                                                                                     have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q154 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q141 q153 q41
                                                                                     have q155 := RankCircuits.Cash.L.negD _ _ 5 q154 (RankCircuits.Cash.L.packD _ _ q152)
                                                                                     have q156 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q157 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                                                                     have q158 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q156 q157 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q159 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q146 q158 q155
                                                                                     have q160 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q138 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                                                                     have q161 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q49 q160 q41
                                                                                     have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q14 rfl
                                                                                     have q163 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q138) rfl
                                                                                     have q164 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q139
                                                                                     have q165 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q162 q163 q164
                                                                                     have q166 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q143 q165 (RankCircuits.Cash.L.negD _ _ _ q161 q159)
                                                                                     have q167 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨3, 0, 0⟩) rfl
                                                                                     have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q85 rfl
                                                                                     have q169 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q83 rfl
                                                                                     let q170 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q139) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) (@Eq.refl Bool true)
                                                                                     let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q170
                                                                                     have q173 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q172
                                                                                     have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q169 q171 q173
                                                                                     have q175 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q172)
                                                                                     have q176 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q168 q174 q175
                                                                                     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q170 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                                                     have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q178 q179 q41
                                                                                     have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q177 q180 q41
                                                                                     let q182 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q170))
                                                                                     have q183 := RankCircuits.Cash.L.negD _ _ _ q181 (@RankCircuits.Cash.L.topD ℝ q4 q182)
                                                                                     have q184 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q167 q176 q183
                                                                                     have q185 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q14 rfl
                                                                                     have q186 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q17 q30 q18 q22 q185 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                     have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q189 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q172 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q172 q188 (@RankCircuits.Cash.Proof.azl ℝ q4 q172)
                                                                                     have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q189 (@RankCircuits.Cash.Proof.azl ℝ q4 q172)
                                                                                     have q192 := fun (q137 : RankCircuits.Cash.L.D q139 (nat_lit 6)) =>
                                                                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q140 q186 q142 q190 _ _ _ _ q137 q145 q166 q184 (@Eq.refl Bool true)
                                                                                     have q194 := fun (q134 : RankCircuits.Cash.L.D q116 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q136 _ _ _ (RankCircuits.Cash.L.refute _ _ q192)
                                                                                       (RankCircuits.Cash.L.refute _ _ q192) q134 rfl
                                                                                     have q195 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q4) q41
                                                                                     have q196 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q195 (@RankCircuits.Cash.Proof.azr ℝ q4 q118)
                                                                                     have q197 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q196 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q199 := fun (q133 : RankCircuits.Cash.L.D q113 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q125 _ 1 _ (RankCircuits.Cash.L.refute _ _ q194)
                                                                                       (RankCircuits.Cash.L.packD _ _ q197) q133 rfl
                                                                                     have q200 := @RankCircuits.Cash.L.weaken ℝ _ q113 1 3 rfl (RankCircuits.Cash.L.refute _ _ q199)
                                                                                     have q202 := fun (q110 : RankCircuits.Cash.L.D q120 3) => RankCircuits.Cash.L.orClash _ _ _ _ q132 q200 q110
                                                                                     have q203 := @RankCircuits.Cash.L.unpackD ℝ q4 q120 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q202)
                                                                                     have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q119) (@Eq.refl Bool true)
                                                                                     have q205 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q114) rfl
                                                                                     have q206 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q117) (@Eq.refl Bool true)
                                                                                     let q207 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q114
                                                                                     let q208 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q117
                                                                                     have q209 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q205 q206 (@RankCircuits.Cash.Proof.aj ℝ q4 q207 q208)
                                                                                     have q210 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q207 q208) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q119)
                                                                                     have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q209 q204 q210
                                                                                     have q212 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q109 (RankCircuits.Cash.Proof.heqMul _ _ _ q203 q211)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q207 q208 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q207)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q208)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q213 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 83332⟩) rfl
                                                                                     have q214 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q214 rfl
                                                                                     have q216 := @RankCircuits.Cash.Proof.epsL ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q216 rfl
                                                                                     have q218 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                                                                     have q219 := @RankCircuits.Cash.Proof.azr ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨83333, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q218 q219
                                                                                     have q221 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q11 q25 q13 q27 q215 q217 q220 (@Eq.refl Bool true)
                                                                                     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 83332⟩) (⟨1, 0, 0⟩) q85 rfl
                                                                                     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 193493, 0⟩) (⟨1, 0, 83332⟩) (⟨0, 193493, 83332⟩) q83 rfl
                                                                                     have q224 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q225 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q213 q224 (RankCircuits.Cash.L.packD _ _ q221)
                                                                                     have q226 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 193493, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q225
                                                                                     have q227 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q170 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q170 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q229 := @RankCircuits.Cash.Proof.left1 ℝ _ q126 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q170) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q170) RankCircuits.Cash.Proof.z q126 q228 (@RankCircuits.Cash.Proof.azr ℝ q4 q126)
                                                                                     have q230 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q140 q121 q136 q227 q229
                                                                                     have q231 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q230)
                                                                                     have q232 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q117) rfl
                                                                                     have q233 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) rfl
                                                                                     let q234 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 2⟩ q170
                                                                                     have q235 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q117) q234
                                                                                     have q236 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q232 q233 q235
                                                                                     have q237 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 q119 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q238 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q239 := @RankCircuits.Cash.Proof.left1 ℝ _ q88 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q119) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q119) RankCircuits.Cash.Proof.z q88 q238 (@RankCircuits.Cash.Proof.azr ℝ q4 q88)
                                                                                     have q240 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q122 q9 q55 q237 q239
                                                                                     have q241 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q240)
                                                                                     have q242 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 5⟩) (⟨0, 1, 5⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q7) rfl
                                                                                     have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 5⟩) (⟨1, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q119) rfl
                                                                                     let q244 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 5⟩ q7
                                                                                     have q245 := @RankCircuits.Cash.Proof.aj ℝ q4 q244 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q119)
                                                                                     have q246 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q242 q243 q245
                                                                                     have q247 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q231 q236) (RankCircuits.Cash.Proof.heqMul _ _ _ q241 q246)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q234 q244 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q244) (@RankCircuits.Cash.Proof.ajs ℝ _ q234 _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q248 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q226 q247 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q234 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q234)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q249 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q117 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                                                     have q250 := @RankCircuits.Cash.Proof.right0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q117) q244 q208 RankCircuits.Cash.Proof.z q244 q249
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ q4 q244)
                                                                                     have q251 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q244
                                                                                     have q252 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q250 q251
                                                                                     let q253 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨332504719337114318973, 0, 2083324999999⟩ RankCircuits.Cash.Proof.eps) q207
                                                                                     let q254 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q244
                                                                                     have q255 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q252 (@RankCircuits.Cash.Proof.aj ℝ q4 q253 q254)
                                                                                     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q119 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                                                     have q257 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 19188116125068, 83332⟩) (⟨0, 193493, 83332⟩) (⟨0, 19188116318561, 83332⟩) rfl
                                                                                     have q258 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 19188116318561, 83332⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q257 q258
                                                                                     have q260 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 19188116318561, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q234
                                                                                     have q261 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q259 q260
                                                                                     have q262 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q253 q254) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 19188116318561, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q234)
                                                                                     have q263 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q255 q261 q262
                                                                                     have q264 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q212 q248 q263
                                                                                     have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q268 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q267 (@RankCircuits.Cash.Proof.azl ℝ q4 q113)
                                                                                     have q269 := @RankCircuits.Cash.L.topD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q270 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q147) q136
                                                                                     have q271 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q270 (@RankCircuits.Cash.Proof.normAtom ℝ q4 e.s) q125
                                                                                     have q272 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q273 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q113 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q112) q271 q272
                                                                                     have q274 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q4) q273 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q275 := And.left (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q276 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q274 q275
                                                                                     have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q278 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q112) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q113 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q49 q277 q41
                                                                                     have q279 := RankCircuits.Cash.L.negD _ _ 5 q278 (RankCircuits.Cash.L.packD _ _ q276)
                                                                                     have q281 := fun (q266 : RankCircuits.Cash.L.D q115 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q123 q10 q268
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q4 q115) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q199) q269 q279 q266 rfl
                                                                                     have q282 := RankCircuits.Cash.L.negD _ _ _ q265 (RankCircuits.Cash.L.refute _ _ q281)
                                                                                     have q283 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q114) RankCircuits.Cash.Proof.Kind.ge q282
                                                                                     have q284 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨1, 0, 2⟩) rfl
                                                                                     have q285 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q114) rfl
                                                                                     have q286 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q283 q284 q285
                                                                                     have q287 := @RankCircuits.Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                     have q289 := @RankCircuits.Cash.Proof.azl ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q290 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q288 q289
                                                                                     have q291 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q11 q290)
                                                                                     have q292 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q288 q178 q41
                                                                                     have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q83 rfl
                                                                                     have q295 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q294 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q296 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q287 q295 (RankCircuits.Cash.L.negD _ _ 1 q292 q291)
                                                                                     have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q298 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q49 q297 q41
                                                                                     have q299 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q298 q296)
                                                                                     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨332504719337114318973, 0, 2083324999999⟩)
                                                                                       (⟨0, 332504719337114318973, 2083324999999⟩) q14 rfl
                                                                                     have q301 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨332504719337114318973, 0, 2083324999999⟩) (⟨19188116401894, 0, 83332⟩) q83 rfl
                                                                                     have q302 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q300 q301 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q303 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q299 q105 q302
                                                                                     have q304 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q286 q303
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q307 := fun (q305 : RankCircuits.Cash.L.D q182 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q140 q186 q142 q190 _ _ _ _
                                                                                       (@RankCircuits.Cash.L.topD ℝ q4 q139) q145 q166 (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q167 q176
                                                                                       (@RankCircuits.Cash.L.negD ℝ _ q182 _ 1 q181 q305)) rfl
                                                                                     have q308 := RankCircuits.Cash.L.negD _ _ _ q181 (RankCircuits.Cash.L.refute _ _ q307)
                                                                                     have q309 := @RankCircuits.Cash.L.unpackD ℝ q4 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1, 0, 2⟩ q170))) RankCircuits.Cash.Proof.Kind.ge q308
                                                                                     have q310 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q85 rfl
                                                                                     have q311 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q83 rfl
                                                                                     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨2, 0, 0⟩) (⟨2, 0, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q4 q170) rfl
                                                                                     have q313 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q311 q312 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q314 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 2⟩ q170
                                                                                     have q315 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314)
                                                                                     have q316 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q310 q313 q315
                                                                                     have q317 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q309 q13 q316
                                                                                     let q318 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 332504719337114318973, 2083324999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q114)
                                                                                     have q319 := @RankCircuits.Cash.Proof.aj ℝ q4 q318 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q320 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨19188116401894, 0, 83332⟩) (⟨0, 2, 0⟩) (⟨19188116235228, 0, 83332⟩) rfl
                                                                                     have q321 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨19188116235228, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314
                                                                                     have q322 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q320 q321
                                                                                     have q323 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.node q318 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨19188116235228, 0, 83332⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q314)
                                                                                     have q324 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q319 q322 q323
                                                                                     have q325 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q304 q317 q324
                                                                                     have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 RankCircuits.Cash.Proof.eps (⟨332504719337114318973, 0, 2083324999999⟩)
                                                                                       (⟨0, 332504719337114318973, 2083324999999⟩) rfl
                                                                                     have q327 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q114 (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                                                                     have q328 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q326 q327 q41
                                                                                     have q329 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q330 := @RankCircuits.Cash.Proof.aj ℝ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q244
                                                                                     have q331 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q329 q330
                                                                                     let q332 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q244
                                                                                     have q333 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q328 q331 (@RankCircuits.Cash.Proof.azl ℝ q4 q332)
                                                                                     have q334 := @RankCircuits.Cash.Proof.aLeaf ℝ q4 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 19188116318561, 83332⟩) (⟨19188116235228, 0, 83332⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q4 q170 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                                                                                     have q336 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q334 q335 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                                                                                     have q337 := @RankCircuits.Cash.Proof.aj ℝ q4 q332 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q338 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q333 q336 q337
                                                                                     have q339 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q264 q325 q338
                                                                                     have q341 := fun (q1 : (¬e.s ^ 2 ≤ 1 / 10 ^ 6 :)) => have q71 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q70
                                                                                       (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :); have q72 := (RankCircuits.Cash.L.negD _ _ 1 q53 (RankCircuits.Cash.L.packD _ _ q71) :);
                                                                                       have q76 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q37 q75 q72 :); have q81 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q36 q80
                                                                                       (RankCircuits.Cash.L.negD _ _ _ q51 q76) :); have q94 := (fun (q3 : RankCircuits.Cash.L.D q8 6) =>
                                                                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q43 q45 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q4 q6) q48 q81
                                                                                       (RankCircuits.Cash.L.posScaleD _ _ _ _ q82 q92 q3) rfl :); have q95 := (@RankCircuits.Cash.L.unpackD ℝ q4 q8 RankCircuits.Cash.Proof.Kind.gt
                                                                                       (RankCircuits.Cash.L.refute _ _ q94) :); have q340 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q95 q339
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q332 _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q244 _ _ _ q177 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q7 _ _
                                                                                       (@Eq.refl Bool true)) q41) q178 q41) :); (RankCircuits.Cash.Proof.hfalse q340 :)
                                                                                     exact Classical.byContradiction q341)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q3 := RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps
                                                                                     have q4 := RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q3)
                                                                                     have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                                                     have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                     have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q6
                                                                                     have q8 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.eps) q7 q8
                                                                                     have q10 := And.right (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 (And.left (And.right (And.right q10)))
                                                                                     have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q13) rfl
                                                                                     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q13) rfl
                                                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q13) rfl
                                                                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q13) rfl
                                                                                     have q21 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q22 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q7 q21
                                                                                     have q23 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q22 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q25 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q20 1 1 _ (RankCircuits.Cash.L.packD _ _ q23) (RankCircuits.Cash.L.packD _ _ q23) q19 rfl
                                                                                     have q27 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _ (RankCircuits.Cash.L.refute _ _ q25) (RankCircuits.Cash.L.refute _ _ q25) q17 rfl
                                                                                     have q29 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ 1 _ (RankCircuits.Cash.L.refute _ _ q27) (RankCircuits.Cash.L.packD _ _ q23) q15 rfl
                                                                                     have q31 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                                                                                       (RankCircuits.Cash.L.refute _ _ q29) (RankCircuits.Cash.L.refute _ _ q29) q12 rfl
                                                                                     have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.eps 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q33 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s)
                                                                                     have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q33 q20
                                                                                     have q35 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q18
                                                                                     have q36 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q35 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q16
                                                                                     have q37 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q14
                                                                                     have q38 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.eps) q37 q5
                                                                                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.eps 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q40 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q38 q39)
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                                     have q44 := fun (q1 : (¬0 < e.eps * e.s ^ 10 :)) => have q41 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q40
                                                                                       (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q42 := (RankCircuits.Cash.L.negD _ _ 5 q32 (RankCircuits.Cash.L.packD _ _ q41) :);
                                                                                       (RankCircuits.Cash.L.Product.conflict _ _ _ q5 1 _ 6 (RankCircuits.Cash.L.packD _ _ q11) (RankCircuits.Cash.L.refute _ _ q31) q42 rfl :)
                                                                                     exact Classical.byContradiction q44)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q4 := RankCircuits.Cash.Proof.pre e.M 10 RankCircuits.Cash.Proof.eps
                                                                                     let q5 := RankCircuits.Cash.Proof.pre e.eps 1 q4
                                                                                     let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                                     let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                     have q9 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q6
                                                                                     have q10 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                                                                     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q12 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q3 q6)
                                                                                     have q14 := RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q4)
                                                                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     have q16 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                                     have q17 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q16
                                                                                     let q18 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q19 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q17 (@RankCircuits.Cash.Proof.azr ℝ q3 q18)
                                                                                     have q20 := And.right (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q21 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q19 (And.left (And.right (And.right q20)))
                                                                                     let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                     have q24 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                     have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 5 5 q24) rfl
                                                                                     let q27 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 5 RankCircuits.Cash.Proof.eps)
                                                                                     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 4 1 q24) rfl
                                                                                     let q30 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 4 RankCircuits.Cash.Proof.eps)
                                                                                     have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 2 2 q24) rfl
                                                                                     let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 2 RankCircuits.Cash.Proof.eps)
                                                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.M _ _ _ 1 1 q24) rfl
                                                                                     let q36 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.M 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q37 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q36
                                                                                     let q38 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q39 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q38
                                                                                     have q40 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q41 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q40 (@RankCircuits.Cash.Proof.azr ℝ q3 q36)
                                                                                     have q43 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                                                                                     have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q24) rfl
                                                                                     have q45 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q43 q44
                                                                                     have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q24) rfl
                                                                                     have q47 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q45 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q46
                                                                                     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q24) rfl
                                                                                     have q49 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q48
                                                                                     have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 1 q24) rfl
                                                                                     have q51 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q49 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q50
                                                                                     have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 7 7 q24) rfl
                                                                                     have q53 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q51 q52
                                                                                     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 14 1 q24) rfl
                                                                                     have q55 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q53 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q54
                                                                                     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 15 15 q24) rfl
                                                                                     have q57 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q56
                                                                                     have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 30 1 q24) rfl
                                                                                     have q59 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q57 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q58
                                                                                     have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 31 31 q24) rfl
                                                                                     have q61 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q59 q60
                                                                                     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 62 62 q24) rfl
                                                                                     have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q61 q62
                                                                                     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 124 1 q24) rfl
                                                                                     have q65 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q64
                                                                                     have q66 := RankCircuits.Cash.Proof.preB e.s _ _ _ 125 125 q24
                                                                                     have q67 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q66 rfl
                                                                                     have q68 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q65 q67
                                                                                     have q69 := RankCircuits.Cash.Proof.preB e.s _ _ _ 250 250 q24
                                                                                     have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                                     have q71 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q68 q70
                                                                                     have q72 := RankCircuits.Cash.Proof.preB e.s _ _ _ 500 500 q24
                                                                                     have q73 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q72 rfl
                                                                                     have q74 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q71 q73
                                                                                     let q75 := e.s ^ 1000
                                                                                     let q76 := q75⁻¹
                                                                                     have q77 := RankCircuits.Cash.Proof.invOther _ _ _ _ q74 q74 (@RankCircuits.Cash.Proof.normAtom ℝ q3 q76)
                                                                                     have q78 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q75⁻¹)
                                                                                     let q80 := RankCircuits.Cash.Proof.pre q76 1 RankCircuits.Cash.Proof.eps
                                                                                     have q81 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q3 q75)
                                                                                     have q87 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q88 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps))
                                                                                     have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q74 q87) q88
                                                                                     let q93 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 500 RankCircuits.Cash.Proof.eps)
                                                                                     let q95 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 250 RankCircuits.Cash.Proof.eps)
                                                                                     let q97 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 125 RankCircuits.Cash.Proof.eps)
                                                                                     let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 124 RankCircuits.Cash.Proof.eps)
                                                                                     let q101 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 62 RankCircuits.Cash.Proof.eps)
                                                                                     let q103 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 31 RankCircuits.Cash.Proof.eps)
                                                                                     let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 30 RankCircuits.Cash.Proof.eps)
                                                                                     let q107 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 15 RankCircuits.Cash.Proof.eps)
                                                                                     let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 14 RankCircuits.Cash.Proof.eps)
                                                                                     let q111 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 7 RankCircuits.Cash.Proof.eps)
                                                                                     let q113 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
                                                                                     let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
                                                                                     let q117 := RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps
                                                                                     let q118 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q117
                                                                                     let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q120 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q17 (@RankCircuits.Cash.Proof.azr ℝ q3 q119)
                                                                                     have q121 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q120 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q123 := fun (q116 : RankCircuits.Cash.L.D q118 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q44 1 1 _ (RankCircuits.Cash.L.packD _ _ q121)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q116 rfl
                                                                                     have q125 := fun (q114 : RankCircuits.Cash.L.D q115 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ 1 _ (RankCircuits.Cash.L.refute _ _ q123)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q114 rfl
                                                                                     have q127 := fun (q112 : RankCircuits.Cash.L.D q113 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q48 _ _ _ (RankCircuits.Cash.L.refute _ _ q125)
                                                                                       (RankCircuits.Cash.L.refute _ _ q125) q112 rfl
                                                                                     have q129 := fun (q110 : RankCircuits.Cash.L.D q111 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ 1 _ (RankCircuits.Cash.L.refute _ _ q127)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q110 rfl
                                                                                     have q131 := fun (q108 : RankCircuits.Cash.L.D q109 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q52 _ _ _ (RankCircuits.Cash.L.refute _ _ q129)
                                                                                       (RankCircuits.Cash.L.refute _ _ q129) q108 rfl
                                                                                     have q133 := fun (q106 : RankCircuits.Cash.L.D q107 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ 1 _ (RankCircuits.Cash.L.refute _ _ q131)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q106 rfl
                                                                                     have q135 := fun (q104 : RankCircuits.Cash.L.D q105 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q133)
                                                                                       (RankCircuits.Cash.L.refute _ _ q133) q104 rfl
                                                                                     have q137 := fun (q102 : RankCircuits.Cash.L.D q103 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ 1 _ (RankCircuits.Cash.L.refute _ _ q135)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q102 rfl
                                                                                     have q139 := fun (q100 : RankCircuits.Cash.L.D q101 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q60 _ _ _ (RankCircuits.Cash.L.refute _ _ q137)
                                                                                       (RankCircuits.Cash.L.refute _ _ q137) q100 rfl
                                                                                     have q141 := fun (q98 : RankCircuits.Cash.L.D q99 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q139)
                                                                                       (RankCircuits.Cash.L.refute _ _ q139) q98 rfl
                                                                                     have q143 := fun (q96 : RankCircuits.Cash.L.D q97 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q64 _ 1 _ (RankCircuits.Cash.L.refute _ _ q141)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q96 rfl
                                                                                     have q145 := fun (q94 : RankCircuits.Cash.L.D q95 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q67 _ _ _ (RankCircuits.Cash.L.refute _ _ q143)
                                                                                       (RankCircuits.Cash.L.refute _ _ q143) q94 rfl
                                                                                     have q147 := fun (q92 : RankCircuits.Cash.L.D q93 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q70 _ _ _ (RankCircuits.Cash.L.refute _ _ q145)
                                                                                       (RankCircuits.Cash.L.refute _ _ q145) q92 rfl
                                                                                     have q149 := fun (q91 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre e.s 1000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q73 _ _ _
                                                                                       (RankCircuits.Cash.L.refute _ _ q147) (RankCircuits.Cash.L.refute _ _ q147) q91 rfl
                                                                                     have q150 := RankCircuits.Cash.L.negD _ _ _ q87 (RankCircuits.Cash.L.refute _ _ q149)
                                                                                     have q152 := fun (q86 : q75 ≤ 0) => have q90 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q89 q86 :);
                                                                                       have q151 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q90) q150 :); (RankCircuits.Cash.L.botD _ q151 :)
                                                                                     have q153 := fun (q79 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) 6) => have q85 := (fun (q82 : 0 < q76) =>
                                                                                       have q83 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q76 _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.normAtom ℝ q3 q76) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q16)
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) q82 :); have q84 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q83) q79 :);
                                                                                       (RankCircuits.Cash.L.botD _ q84 :) :); (Or.elim (And.left (And.right q81)) q85 q152 :)
                                                                                     have q154 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q3 q80) (@Eq.refl Bool true)
                                                                                     have q155 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q76 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (@RankCircuits.Cash.Proof.normOne ℝ q3) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q76) q154
                                                                                     have q156 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 1 q75) q155
                                                                                     have q157 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q158 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q75) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q80) q156 q157
                                                                                     have q159 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.zmin) q158 (@RankCircuits.Cash.Proof.ajs ℝ _ q38 _)
                                                                                     have q160 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q159 (And.left q20)
                                                                                     have q161 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q162 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q163 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre e.zmin 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q161 q162 q16
                                                                                     have q164 := RankCircuits.Cash.L.negD _ _ 5 q163 (RankCircuits.Cash.L.packD _ _ q160)
                                                                                     have q165 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q157 q40 q16
                                                                                     have q166 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q161 (@RankCircuits.Cash.Proof.azl ℝ q3 q38)
                                                                                     let q167 := RankCircuits.Cash.Proof.pre (Real.log q75⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q168 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q169 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q38) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q170 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q169
                                                                                     have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q168 (@RankCircuits.Cash.Proof.azr ℝ q3 q170)
                                                                                     let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q167
                                                                                     let q173 := RankCircuits.Cash.Proof.node q170 q172
                                                                                     have q175 := fun (q42 : RankCircuits.Cash.L.D q38 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q39
                                                                                       (RankCircuits.Cash.L.linkGiven _ _ _ q77 q78) q166 q171 _ _ 5 _ q42 (RankCircuits.Cash.L.refute _ _ q153) (RankCircuits.Cash.L.negD _ _ 6 q165 q164)
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q173) (@Eq.refl Bool true)
                                                                                     have q176 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q36 _ _
                                                                                       (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q38 _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.zmin) q162)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q36 _)) (And.left (And.right q20))
                                                                                     have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q178 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q36) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q179 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q178
                                                                                     have q180 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q177 (@RankCircuits.Cash.Proof.azr ℝ q3 q179)
                                                                                     let q181 := RankCircuits.Cash.Proof.node q179 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q169)
                                                                                     have q183 := fun (q35 : RankCircuits.Cash.L.D q36 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q39 q41 q180 _ _ 5 _ q35
                                                                                       (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.packD _ _ q176) (@RankCircuits.Cash.L.topD ℝ q3 q181) (@Eq.refl Bool true)
                                                                                     have q185 := fun (q32 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q34 _ _ _ (RankCircuits.Cash.L.refute _ _ q183)
                                                                                       (RankCircuits.Cash.L.refute _ _ q183) q32 rfl
                                                                                     have q187 := fun (q29 : RankCircuits.Cash.L.D q30 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _ (RankCircuits.Cash.L.refute _ _ q185)
                                                                                       (RankCircuits.Cash.L.refute _ _ q185) q29 rfl
                                                                                     have q189 := fun (q26 : RankCircuits.Cash.L.D q27 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q28 _ _ _ (RankCircuits.Cash.L.refute _ _ q187)
                                                                                       (RankCircuits.Cash.L.refute _ _ q183) q26 rfl
                                                                                     have q191 := fun (q22 : RankCircuits.Cash.L.D q23 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q189)
                                                                                       (RankCircuits.Cash.L.refute _ _ q189) q22 rfl
                                                                                     have q193 := fun (q13 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 1 _ _ (RankCircuits.Cash.L.packD _ _ q21)
                                                                                       (RankCircuits.Cash.L.refute _ _ q191) q13 rfl
                                                                                     have q194 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q195 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.M)
                                                                                     have q196 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q195 q34
                                                                                     have q197 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q196 q31
                                                                                     have q198 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q197 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.M) q28
                                                                                     have q199 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q198 q25
                                                                                     have q200 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q199 q15
                                                                                     have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q202 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q200 q201)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q203 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q202 (And.right (And.right (And.right q20)))
                                                                                     have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q206 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q205 q16
                                                                                     have q207 := RankCircuits.Cash.L.negD _ _ 5 q206 (RankCircuits.Cash.L.packD _ _ q203)
                                                                                     have q209 := fun (q2 : RankCircuits.Cash.L.D q8 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q10 q12
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q8) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q193) q194 q207 q2 rfl
                                                                                     have q210 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q211 := RankCircuits.Cash.L.negD _ _ _ q210 (RankCircuits.Cash.L.refute _ _ q209)
                                                                                     have q212 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) RankCircuits.Cash.Proof.Kind.ge q211
                                                                                     have q213 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                                                                     have q214 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q216 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q217 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q215 q216
                                                                                     have q218 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q214 q217)
                                                                                     have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                     have q220 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q221 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q220 rfl
                                                                                     have q222 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q221 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q223 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q213 q222 q218
                                                                                     have q224 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q223
                                                                                     have q225 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨534808373440286840034789, 0, 55803124999⟩) rfl
                                                                                     have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨534808373440286840034789, 0, 55803124999⟩)
                                                                                       (⟨534808373440286840034789, 0, 55803124999⟩) q24 rfl
                                                                                     have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨534808373440286840034789, 0, 55803124999⟩)
                                                                                       (⟨0, 246900920857648992, 17856⟩) q220 rfl
                                                                                     have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q229 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q224 q225 q228
                                                                                     have q230 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q33
                                                                                     have q231 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q178 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q178 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q233 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q234 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q233
                                                                                     have q235 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q232 (@RankCircuits.Cash.Proof.azr ℝ q3 q234)
                                                                                     have q236 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q37 q230 q34 q231 q235
                                                                                     have q237 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q236)
                                                                                     have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q233) (@Eq.refl Bool true)
                                                                                     have q239 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q178) rfl
                                                                                     let q240 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q233
                                                                                     let q241 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 0⟩ q178
                                                                                     have q242 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q238 q239 (@RankCircuits.Cash.Proof.aj ℝ q3 q240 q241)
                                                                                     have q243 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                                                                     let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                                                                                     have q245 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q244
                                                                                     let q246 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                                                                                     have q247 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q246
                                                                                     have q248 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q24) rfl
                                                                                     let q249 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q244) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q250 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q249 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q251 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q252 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q246) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q252
                                                                                     have q254 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q251 (@RankCircuits.Cash.Proof.azl ℝ q3 q253)
                                                                                     have q255 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q245 q247 q248 q250 q254
                                                                                     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q257 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q251 q256 q16
                                                                                     have q258 := RankCircuits.Cash.L.negD _ _ 4 q257 (RankCircuits.Cash.L.packD _ _ q255)
                                                                                     have q259 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) (@Eq.refl Bool true)
                                                                                     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                                                                                     let q261 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q249
                                                                                     let q262 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q252
                                                                                     have q263 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q259 q260 (@RankCircuits.Cash.Proof.aj ℝ q3 q261 q262)
                                                                                     have q264 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q263 q258
                                                                                     have q265 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q261 q262) RankCircuits.Cash.Proof.Kind.eq q264
                                                                                     have q266 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                                                                     have q267 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q252) rfl
                                                                                     let q268 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q249
                                                                                     let q269 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q252
                                                                                     have q270 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q266 q267 (@RankCircuits.Cash.Proof.aj ℝ q3 q268 q269)
                                                                                     have q271 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q237 q242) (RankCircuits.Cash.Proof.heqMul _ _ _ q265 q270)
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q240 q241 _ _ _ (@RankCircuits.Cash.Proof.right0 ℝ _ q268 q269 q240 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q240 q268)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q269)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q241))
                                                                                     let q273 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q103) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q274 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q273
                                                                                     let q275 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q105) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q276 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q119) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q277 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q276
                                                                                     let q278 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q274 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q275)) q277
                                                                                     have q279 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q105
                                                                                     have q280 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q119
                                                                                     have q281 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q103
                                                                                     let q282 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q275
                                                                                     let q283 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q276
                                                                                     have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q276 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q286 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azr ℝ q3 q274)
                                                                                     have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q274)
                                                                                     have q288 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q279 q280 q281 q58 (@RankCircuits.Cash.Proof.aj ℝ q3 q282 q283) q287
                                                                                     have q289 := @RankCircuits.Cash.L.weaken ℝ _ q103 1 3 rfl (RankCircuits.Cash.L.refute _ _ q137)
                                                                                     have q291 := fun (q272 : RankCircuits.Cash.L.D q278 3) => RankCircuits.Cash.L.orClash _ _ _ _ q288 q289 q272
                                                                                     have q292 := @RankCircuits.Cash.L.unpackD ℝ q3 q278 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q291)
                                                                                     have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320, 0⟩) (⟨0, 320, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q273) (@Eq.refl Bool true)
                                                                                     have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 320, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q275) rfl
                                                                                     let q296 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 0⟩ q273
                                                                                     let q297 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ q275
                                                                                     have q298 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q295 (@RankCircuits.Cash.Proof.aj ℝ q3 q296 q297)
                                                                                     have q299 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q296 q297) (RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ q276)
                                                                                     have q300 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q298 q293 q299
                                                                                     have q301 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q271 (RankCircuits.Cash.Proof.heqMul _ _ _ q292 q300)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q241 _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q269 q296 q297 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q296)
                                                                                       (@RankCircuits.Cash.Proof.ajs ℝ _ q269 q297) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q241 _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q303 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q18) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q304 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q305 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q304
                                                                                     let q306 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q303) q305
                                                                                     let q307 := RankCircuits.Cash.Proof.node q8 q306
                                                                                     have q308 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q18
                                                                                     have q309 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q23
                                                                                     let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q303
                                                                                     let q311 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q304
                                                                                     have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q304 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q314 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q312 q313 q16
                                                                                     have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q314 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q316 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q308 q309 q9 q15 (@RankCircuits.Cash.Proof.aj ℝ q3 q310 q311) q315
                                                                                     have q317 := @RankCircuits.Cash.L.weaken ℝ _ q6 1 3 rfl (RankCircuits.Cash.L.refute _ _ q193)
                                                                                     have q319 := fun (q302 : RankCircuits.Cash.L.D q307 3) => RankCircuits.Cash.L.orClash _ _ _ _ q316 q317 q302
                                                                                     have q320 := @RankCircuits.Cash.L.unpackD ℝ q3 q307 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q319)
                                                                                     let q322 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q115) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q323 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q322
                                                                                     let q324 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q118) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q325 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q324
                                                                                     let q326 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q323 q325) q277
                                                                                     have q327 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q118
                                                                                     have q328 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q115
                                                                                     have q329 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q327 q280 q328 q46 (@RankCircuits.Cash.Proof.aj ℝ _ _ q283)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q277 _ q283 q323 _ q323 (@RankCircuits.Cash.Proof.left1 ℝ _ q323 q325 _ _ q323
                                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q324 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q323)) q284 (@RankCircuits.Cash.Proof.azr ℝ _ q323))
                                                                                     have q330 := @RankCircuits.Cash.L.weaken ℝ _ q115 1 3 rfl (RankCircuits.Cash.L.refute _ _ q125)
                                                                                     have q332 := fun (q321 : RankCircuits.Cash.L.D q326 3) => RankCircuits.Cash.L.orClash _ _ _ _ q329 q330 q321
                                                                                     have q333 := @RankCircuits.Cash.L.unpackD ℝ q3 q326 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q332)
                                                                                     have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q335 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560, 0⟩) (⟨0, 2560, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q322) (@Eq.refl Bool true)
                                                                                     have q336 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                                                                                     let q337 := RankCircuits.Cash.Proof.leaf ⟨0, 2560, 0⟩ q322
                                                                                     let q338 := RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ q324
                                                                                     have q339 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q335 q336 (@RankCircuits.Cash.Proof.aj ℝ q3 q337 q338)
                                                                                     have q340 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q337 q338) (RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ q276)
                                                                                     have q341 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q339 q334 q340
                                                                                     let q343 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                                                                     let q344 := RankCircuits.Cash.Proof.pre e.s 1 q343
                                                                                     let q345 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q344
                                                                                     let q346 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q345) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q347 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q346
                                                                                     let q348 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q343
                                                                                     let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q348) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q350 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q347 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349)) q277
                                                                                     have q351 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q348
                                                                                     have q352 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q345
                                                                                     have q353 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q343)
                                                                                     have q354 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q353 rfl
                                                                                     let q355 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q349
                                                                                     have q356 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q357 := @RankCircuits.Cash.Proof.left1 ℝ _ q347 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349) q355 RankCircuits.Cash.Proof.z q347 q356
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q347)
                                                                                     have q358 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q357 q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q347)
                                                                                     have q359 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q351 q280 q352 q354 (@RankCircuits.Cash.Proof.aj ℝ q3 q355 q283) q358
                                                                                     have q362 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q24
                                                                                     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q362 rfl
                                                                                     let q365 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q366 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q365
                                                                                     have q367 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q366
                                                                                     have q368 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q369 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                                                                                     have q370 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                                                                                     have q371 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q24 rfl
                                                                                     have q372 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                                                                                     have q373 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                                                                     have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q24 rfl
                                                                                     have q375 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q376 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q24 rfl
                                                                                     have q377 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q378 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q214 q214 q373 q373 q376 q377
                                                                                     have q379 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q378 q214 q372 q373 q374 q375
                                                                                     have q380 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q381 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q379 q368 q369 q370 q371 q380
                                                                                     have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                                                     have q383 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q366 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q366 q382 (@RankCircuits.Cash.Proof.azl ℝ q3 q366)
                                                                                     have q384 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                                                                                     have q385 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q24 rfl
                                                                                     have q386 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                                     have q387 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q384 q385 (RankCircuits.Cash.L.packD _ _ q386)
                                                                                     have q388 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                                                                                     have q389 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                                                                                     have q390 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                     have q391 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q390
                                                                                     have q392 := @RankCircuits.Cash.Proof.ajs ℝ q3 q366 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q393 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q389 q391 q392
                                                                                     have q394 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q393 (And.left (Env.Valid.scales v))
                                                                                     have q395 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q365 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q396 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q395 q16
                                                                                     have q397 := RankCircuits.Cash.L.negD _ _ 5 q396 (RankCircuits.Cash.L.packD _ _ q394)
                                                                                     have q398 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                     have q399 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q365) rfl
                                                                                     have q400 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q398 q399 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q401 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q388 q400 q397
                                                                                     have q402 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q365 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                                                                     have q403 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q402 q16
                                                                                     have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q24 rfl
                                                                                     have q405 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q365) rfl
                                                                                     have q406 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q366
                                                                                     have q407 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q404 q405 q406
                                                                                     have q408 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q384 q407 (RankCircuits.Cash.L.negD _ _ _ q403 q401)
                                                                                     have q409 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                                                                     let q411 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q366) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q411 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q413 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q410 q412 q16
                                                                                     have q414 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q413 q16
                                                                                     let q415 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q411))
                                                                                     have q416 := RankCircuits.Cash.L.negD _ _ _ q414 (@RankCircuits.Cash.L.topD ℝ q3 q415)
                                                                                     have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q418 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     let q419 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q411
                                                                                     have q420 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q418 (@RankCircuits.Cash.Proof.azl ℝ q3 q419)
                                                                                     have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q417 q420 (@RankCircuits.Cash.Proof.azl ℝ q3 q419)
                                                                                     have q423 := fun (q364 : RankCircuits.Cash.L.D q366 (nat_lit 6)) =>
                                                                                       RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q367 q381 q383 q421 _ _ _ 7 q364 q387 q408 q416 (@Eq.refl Bool true)
                                                                                     have q425 := fun (q361 : RankCircuits.Cash.L.D q348 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q363 _ _ _ (RankCircuits.Cash.L.refute _ _ q423)
                                                                                       (RankCircuits.Cash.L.refute _ _ q423) q361 rfl
                                                                                     have q427 := fun (q360 : RankCircuits.Cash.L.D q345 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q354 _ 1 _ (RankCircuits.Cash.L.refute _ _ q425)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q360 rfl
                                                                                     have q428 := @RankCircuits.Cash.L.weaken ℝ _ q345 1 3 rfl (RankCircuits.Cash.L.refute _ _ q427)
                                                                                     have q430 := fun (q342 : RankCircuits.Cash.L.D q350 3) => RankCircuits.Cash.L.orClash _ _ _ _ q359 q428 q342
                                                                                     have q431 := @RankCircuits.Cash.L.unpackD ℝ q3 q350 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q430)
                                                                                     have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10008, 0, 0⟩) (⟨0, 10008, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10008, 0, 0⟩) (⟨10008, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q346) rfl
                                                                                     have q434 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10008, 0, 0⟩) (⟨0, 10008, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q349) (@Eq.refl Bool true)
                                                                                     let q435 := RankCircuits.Cash.Proof.leaf ⟨10008, 0, 0⟩ q346
                                                                                     let q436 := RankCircuits.Cash.Proof.leaf ⟨0, 10008, 0⟩ q349
                                                                                     have q437 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q433 q434 (@RankCircuits.Cash.Proof.aj ℝ q3 q435 q436)
                                                                                     have q438 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q435 q436) (RankCircuits.Cash.Proof.leaf ⟨0, 10008, 0⟩ q276)
                                                                                     have q439 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q437 q432 q438
                                                                                     have q440 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨2560, 0, 0⟩) (⟨0, 10008, 0⟩) (⟨0, 7448, 0⟩) rfl
                                                                                     let q441 := RankCircuits.Cash.Proof.node q337 q435
                                                                                     let q442 := RankCircuits.Cash.Proof.node q436 q338
                                                                                     have q443 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q337 q435) (@RankCircuits.Cash.Proof.ajs ℝ q3 q338 q436)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q442)
                                                                                     have q444 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q441 q442) (RankCircuits.Cash.Proof.leaf ⟨0, 7448, 0⟩ q276)
                                                                                     have q445 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q443 q440 q444
                                                                                     have q446 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q333 q341) (RankCircuits.Cash.Proof.heqMul _ _ _ q431 q439) q445
                                                                                     have q447 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ q320 q446 (@RankCircuits.Cash.Proof.both ℝ _ q8 q306 _ _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q441 q442 q8 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q8 q441) (@RankCircuits.Cash.Proof.aj ℝ _ _ q442))
                                                                                       (@RankCircuits.Cash.Proof.ajs ℝ _ q306 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q448 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q240 q268) q296
                                                                                     let q449 := RankCircuits.Cash.Proof.node q8 q441
                                                                                     let q450 := RankCircuits.Cash.Proof.node q297 q269
                                                                                     let q451 := RankCircuits.Cash.Proof.node q448 q449
                                                                                     let q452 := RankCircuits.Cash.Proof.node q450 q442
                                                                                     have q453 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q448 q449) (@RankCircuits.Cash.Proof.aj ℝ q3 q450 q442)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q451 q452)
                                                                                     have q454 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨320, 0, 0⟩) (⟨0, 7448, 0⟩) (⟨0, 7128, 0⟩) rfl
                                                                                     let q455 := RankCircuits.Cash.Proof.leaf ⟨0, 7128, 0⟩ q276
                                                                                     have q456 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.aj ℝ q3 q455 q241)
                                                                                     let q457 := RankCircuits.Cash.Proof.node q455 q241
                                                                                     have q458 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q456 (@RankCircuits.Cash.Proof.aj ℝ q3 q457 q306)
                                                                                     have q459 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q451 q452) (RankCircuits.Cash.Proof.node q457 q306)
                                                                                     have q460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q453 q458 q459
                                                                                     have q461 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q301 q447 q460
                                                                                     have q462 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨534808373440286840034789, 0, 55803124999⟩ RankCircuits.Cash.Proof.eps) q451
                                                                                     let q463 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨534808373440286840034789, 0, 55803124999⟩ RankCircuits.Cash.Proof.eps) q451
                                                                                     have q464 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q462 (@RankCircuits.Cash.Proof.aj ℝ q3 q463 q452)
                                                                                     have q465 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 246900920857648992, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q241
                                                                                     let q466 := RankCircuits.Cash.Proof.node q241 (RankCircuits.Cash.Proof.leaf ⟨0, 246900920857648992, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q467 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q465 (@RankCircuits.Cash.Proof.aj ℝ q3 q455 q466)
                                                                                     let q468 := RankCircuits.Cash.Proof.node q455 q466
                                                                                     have q469 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q467 (@RankCircuits.Cash.Proof.aj ℝ q3 q468 q306)
                                                                                     have q470 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q463 q452) (RankCircuits.Cash.Proof.node q468 q306)
                                                                                     have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q464 q469 q470
                                                                                     have q472 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q229 q461 q471
                                                                                     let q474 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q97) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q475 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q474
                                                                                     let q476 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q477 := RankCircuits.Cash.Proof.node q475 (RankCircuits.Cash.Proof.node q277 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q476))
                                                                                     have q478 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q99
                                                                                     have q479 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q97
                                                                                     let q480 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q476
                                                                                     have q481 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q476 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q482 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q284 q481 q16
                                                                                     have q483 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q482 (@RankCircuits.Cash.Proof.azr ℝ q3 q475)
                                                                                     have q484 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q478 q280 q479 q64 (@RankCircuits.Cash.Proof.ajs ℝ q3 q480 q283) q483
                                                                                     have q485 := @RankCircuits.Cash.L.weaken ℝ _ q97 1 3 rfl (RankCircuits.Cash.L.refute _ _ q143)
                                                                                     have q487 := fun (q473 : RankCircuits.Cash.L.D q477 3) => RankCircuits.Cash.L.orClash _ _ _ _ q484 q485 q473
                                                                                     have q488 := @RankCircuits.Cash.L.unpackD ℝ q3 q477 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q487)
                                                                                     have q489 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 80, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q474) (@Eq.refl Bool true)
                                                                                     have q490 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q491 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q476) rfl
                                                                                     have q492 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q490 q491 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q493 := RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q474
                                                                                     let q494 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q476
                                                                                     have q495 := @RankCircuits.Cash.Proof.aj ℝ q3 q493 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q276) q494)
                                                                                     have q496 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q489 q492 q495
                                                                                     have q497 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 35713⟩) rfl
                                                                                     have q498 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q499 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q498 rfl
                                                                                     have q500 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q501 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q500 rfl
                                                                                     have q502 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                                                     have q503 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q504 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q502 q503
                                                                                     have q505 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q214 q368 q373 q370 q499 q501 q504 (@Eq.refl Bool true)
                                                                                     have q506 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q507 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q506 rfl
                                                                                     have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q220 rfl
                                                                                     have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q507 q508 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q510 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q497 q509 (RankCircuits.Cash.L.packD _ _ q505)
                                                                                     have q511 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q510
                                                                                     have q512 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20016, 0, 0⟩) rfl
                                                                                     have q513 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20016, 0, 0⟩) (⟨20016, 0, 0⟩) q506 rfl
                                                                                     have q514 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨20016, 0, 0⟩) (⟨0, 2489750208, 17856⟩) q220 rfl
                                                                                     have q515 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q513 q514 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q516 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q511 q512 q515
                                                                                     have q517 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q488 q496) q516
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q493 _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q493 _) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q494 _ _ _
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q494)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q518 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q101
                                                                                     have q519 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q273 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q520 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q273 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q521 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q101) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q522 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q521
                                                                                     have q523 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q520 (@RankCircuits.Cash.Proof.azl ℝ q3 q522)
                                                                                     have q524 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q281 q518 q60 q519 q523
                                                                                     have q525 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q521 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q526 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q520 q525 q16
                                                                                     have q527 := RankCircuits.Cash.L.negD _ _ 4 q526 (RankCircuits.Cash.L.packD _ _ q524)
                                                                                     have q528 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q273) rfl
                                                                                     have q529 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q521) rfl
                                                                                     let q530 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q521
                                                                                     have q531 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q528 q529 (@RankCircuits.Cash.Proof.aj ℝ q3 q274 q530)
                                                                                     have q532 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q531 q527
                                                                                     have q533 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q274 q530) RankCircuits.Cash.Proof.Kind.eq q532
                                                                                     have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320, 0, 0⟩) (⟨320, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q273) rfl
                                                                                     have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨320, 0, 0⟩) (⟨0, 160, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q521) rfl
                                                                                     let q536 := RankCircuits.Cash.Proof.leaf ⟨320, 0, 0⟩ q273
                                                                                     let q537 := RankCircuits.Cash.Proof.leaf ⟨0, 160, 0⟩ q521
                                                                                     have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q535 (@RankCircuits.Cash.Proof.aj ℝ q3 q536 q537)
                                                                                     let q540 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q107) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q541 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q540
                                                                                     let q542 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q109) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q543 := RankCircuits.Cash.Proof.node q541 (RankCircuits.Cash.Proof.node q277 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q542))
                                                                                     have q544 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q109
                                                                                     have q545 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q107
                                                                                     let q546 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q542
                                                                                     have q547 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q542 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q284 q547 q16
                                                                                     have q549 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q548 (@RankCircuits.Cash.Proof.azr ℝ q3 q541)
                                                                                     have q550 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q544 q280 q545 q54 (@RankCircuits.Cash.Proof.ajs ℝ q3 q546 q283) q549
                                                                                     have q551 := @RankCircuits.Cash.L.weaken ℝ _ q107 1 3 rfl (RankCircuits.Cash.L.refute _ _ q133)
                                                                                     have q553 := fun (q539 : RankCircuits.Cash.L.D q543 3) => RankCircuits.Cash.L.orClash _ _ _ _ q550 q551 q539
                                                                                     have q554 := @RankCircuits.Cash.L.unpackD ℝ q3 q543 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q553)
                                                                                     have q555 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q540) (@Eq.refl Bool true)
                                                                                     have q556 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q557 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q542) rfl
                                                                                     have q558 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q556 q557 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q559 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ q540
                                                                                     let q560 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q542
                                                                                     have q561 := @RankCircuits.Cash.Proof.aj ℝ q3 q559 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q276) q560)
                                                                                     have q562 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q555 q558 q561
                                                                                     have q563 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q533 q538) (RankCircuits.Cash.Proof.heqMul _ _ _ q554 q562)
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q559 _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q536 q537 q559 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q537 q559)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q536 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q564 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q113
                                                                                     have q565 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q322 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q566 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q322 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q567 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q113) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q568 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q567
                                                                                     have q569 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q566 (@RankCircuits.Cash.Proof.azl ℝ q3 q568)
                                                                                     have q570 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q328 q564 q48 q565 q569
                                                                                     have q571 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q572 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q566 q571 q16
                                                                                     have q573 := RankCircuits.Cash.L.negD _ _ 4 q572 (RankCircuits.Cash.L.packD _ _ q570)
                                                                                     have q574 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q322) rfl
                                                                                     have q575 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) rfl
                                                                                     let q576 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q567
                                                                                     have q577 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q574 q575 (@RankCircuits.Cash.Proof.aj ℝ q3 q323 q576)
                                                                                     have q578 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q577 q573
                                                                                     have q579 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q323 q576) RankCircuits.Cash.Proof.Kind.eq q578
                                                                                     have q580 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560, 0, 0⟩) (⟨2560, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q322) rfl
                                                                                     have q581 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2560, 0, 0⟩) (⟨0, 1280, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) rfl
                                                                                     let q582 := RankCircuits.Cash.Proof.leaf ⟨2560, 0, 0⟩ q322
                                                                                     let q583 := RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ q567
                                                                                     have q584 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q580 q581 (@RankCircuits.Cash.Proof.aj ℝ q3 q582 q583)
                                                                                     have q585 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q563 (RankCircuits.Cash.Proof.heqMul _ _ _ q579 q584)
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ q536 _ q582 q583 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q536 q582)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q583) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q586 := RankCircuits.Cash.Proof.node q493 (RankCircuits.Cash.Proof.leaf ⟨20016, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q587 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q537 q559) q583
                                                                                     let q588 := RankCircuits.Cash.Proof.node q536 q582
                                                                                     let q589 := RankCircuits.Cash.Proof.node q586 q587
                                                                                     have q590 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q586 q587) (@RankCircuits.Cash.Proof.aj ℝ q3 q588 q589)
                                                                                     have q591 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨80, 0, 0⟩) (⟨640, 0, 0⟩) (⟨720, 0, 0⟩) rfl
                                                                                     have q592 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2489750208, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q560
                                                                                     let q593 := RankCircuits.Cash.Proof.leaf ⟨720, 0, 0⟩ q276
                                                                                     let q594 := RankCircuits.Cash.Proof.node q560 (RankCircuits.Cash.Proof.leaf ⟨0, 2489750208, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q591 q592 (@RankCircuits.Cash.Proof.aj ℝ q3 q593 q594)
                                                                                     let q596 := RankCircuits.Cash.Proof.node q593 q594
                                                                                     have q597 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q595 (@RankCircuits.Cash.Proof.aj ℝ q3 q596 q494)
                                                                                     have q598 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q588 q589) (RankCircuits.Cash.Proof.node q596 q494)
                                                                                     have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q597 q598
                                                                                     have q600 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q517 q585 q599
                                                                                     have q601 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q95
                                                                                     have q602 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q93
                                                                                     let q603 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q95) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q604 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q603 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q605 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q603 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q606 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q93) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q607 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q606
                                                                                     have q608 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q605 (@RankCircuits.Cash.Proof.azr ℝ q3 q607)
                                                                                     have q609 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q601 q602 q70 q604 q608
                                                                                     have q610 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q609)
                                                                                     have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20, 0⟩) (⟨0, 20, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q606) (@Eq.refl Bool true)
                                                                                     have q612 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 20, 0⟩) (⟨40, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q603) (@Eq.refl Bool true)
                                                                                     let q613 := RankCircuits.Cash.Proof.leaf ⟨0, 20, 0⟩ q606
                                                                                     let q614 := RankCircuits.Cash.Proof.leaf ⟨40, 0, 0⟩ q603
                                                                                     have q615 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q611 q612 (@RankCircuits.Cash.Proof.aj ℝ q3 q613 q614)
                                                                                     have q616 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q540 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q540 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q618 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q540) q282 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q540) RankCircuits.Cash.Proof.z q282 q617 (@RankCircuits.Cash.Proof.azl ℝ q3 q282)
                                                                                     have q619 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q545 q279 q56 q616 q618
                                                                                     have q620 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q621 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q617 q620 q16
                                                                                     have q622 := RankCircuits.Cash.L.negD _ _ 4 q621 (RankCircuits.Cash.L.packD _ _ q619)
                                                                                     have q623 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q540) rfl
                                                                                     have q624 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q275) rfl
                                                                                     let q625 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q275
                                                                                     have q626 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q623 q624 (@RankCircuits.Cash.Proof.aj ℝ q3 q541 q625)
                                                                                     have q627 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q626 q622
                                                                                     have q628 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q541 q625) RankCircuits.Cash.Proof.Kind.eq q627
                                                                                     have q629 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640, 0, 0⟩) (⟨640, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q540) rfl
                                                                                     have q630 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨640, 0, 0⟩) (⟨0, 320, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q275) rfl
                                                                                     let q631 := RankCircuits.Cash.Proof.leaf ⟨640, 0, 0⟩ q540
                                                                                     let q632 := RankCircuits.Cash.Proof.leaf ⟨0, 320, 0⟩ q275
                                                                                     have q633 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@RankCircuits.Cash.Proof.aj ℝ q3 q631 q632)
                                                                                     let q635 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q636 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q635) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q637 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q636
                                                                                     let q638 := RankCircuits.Cash.Proof.node q253 (RankCircuits.Cash.Proof.node q637 q310)
                                                                                     have q639 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q635
                                                                                     have q640 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR e.s _ _ _ 10 q640) rfl
                                                                                     have q642 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q643 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q636
                                                                                     have q644 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q312 (@RankCircuits.Cash.Proof.azr ℝ q3 q643)
                                                                                     have q645 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q642 q644 (@RankCircuits.Cash.Proof.azl ℝ q3 q643)
                                                                                     have q646 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q308 q247 q639 q641 (@RankCircuits.Cash.Proof.ajs ℝ q3 q310 q253) q645
                                                                                     have q650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q24) rfl
                                                                                     let q652 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                                                                                     have q653 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q24) rfl
                                                                                     have q655 := fun (q651 : RankCircuits.Cash.L.D q652 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q653 _ _ _ (RankCircuits.Cash.L.refute _ _ q123)
                                                                                       (RankCircuits.Cash.L.refute _ _ q123) q651 rfl
                                                                                     have q657 := fun (q649 : RankCircuits.Cash.L.D q244 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q650 _ 1 _ (RankCircuits.Cash.L.refute _ _ q655)
                                                                                       (RankCircuits.Cash.L.packD _ _ q121) q649 rfl
                                                                                     have q659 := fun (q648 : RankCircuits.Cash.L.D q246 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q248 _ _ _ (RankCircuits.Cash.L.refute _ _ q657)
                                                                                       (RankCircuits.Cash.L.refute _ _ q657) q648 rfl
                                                                                     have q661 := fun (q647 : RankCircuits.Cash.L.D q635 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q641 1 _ _ (RankCircuits.Cash.L.packD _ _ q21)
                                                                                       (RankCircuits.Cash.L.refute _ _ q659) q647 rfl
                                                                                     have q662 := @RankCircuits.Cash.L.weaken ℝ _ q635 1 3 rfl (RankCircuits.Cash.L.refute _ _ q661)
                                                                                     have q663 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q636 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q303 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q665 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 q664 q16
                                                                                     have q666 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q256 q665 q16
                                                                                     have q668 := fun (q634 : RankCircuits.Cash.L.D q638 3) => RankCircuits.Cash.L.orClash _ _ _ _ q646 q662 (RankCircuits.Cash.L.negD _ _ _ q666 q634)
                                                                                     have q669 := @RankCircuits.Cash.L.unpackD ℝ q3 q638 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q668)
                                                                                     have q670 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q628 q633) q669 (@RankCircuits.Cash.Proof.right0 ℝ _ q253 _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.left1 ℝ _ q631 q632 q253 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q632 q253) (@RankCircuits.Cash.Proof.aj ℝ _ q631 _))
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q671 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q610 q615) q670
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q613 q614 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q631 _ q613 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q613 _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q631 _)) (@RankCircuits.Cash.Proof.aj ℝ _ q614 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q672 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q411 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q673 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q411 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q674 := @RankCircuits.Cash.Proof.left1 ℝ _ q355 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q411) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q411) RankCircuits.Cash.Proof.z q355 q673 (@RankCircuits.Cash.Proof.azr ℝ q3 q355)
                                                                                     have q675 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q367 q351 q363 q672 q674
                                                                                     have q676 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q675)
                                                                                     have q677 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10008, 0, 0⟩) (⟨10008, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q349) rfl
                                                                                     have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10008, 0, 0⟩) (⟨0, 20016, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q411) rfl
                                                                                     let q679 := RankCircuits.Cash.Proof.leaf ⟨10008, 0, 0⟩ q349
                                                                                     let q680 := RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ q411
                                                                                     have q681 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q677 q678 (@RankCircuits.Cash.Proof.aj ℝ q3 q679 q680)
                                                                                     let q683 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q652) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q684 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q261 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q683)) q277
                                                                                     have q685 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q652
                                                                                     let q686 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q683
                                                                                     have q687 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q683 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q688 := @RankCircuits.Cash.Proof.left1 ℝ _ q261 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q683) q686 RankCircuits.Cash.Proof.z q261 q687
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q261)
                                                                                     have q689 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q688 q284 (@RankCircuits.Cash.Proof.azr ℝ q3 q261)
                                                                                     have q690 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q685 q280 q245 q650 (@RankCircuits.Cash.Proof.aj ℝ q3 q686 q283) q689
                                                                                     have q691 := @RankCircuits.Cash.L.weaken ℝ _ q244 1 3 rfl (RankCircuits.Cash.L.refute _ _ q657)
                                                                                     have q693 := fun (q682 : RankCircuits.Cash.L.D q684 3) => RankCircuits.Cash.L.orClash _ _ _ _ q690 q691 q682
                                                                                     have q694 := @RankCircuits.Cash.L.unpackD ℝ q3 q684 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q693)
                                                                                     have q695 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q696 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q249) rfl
                                                                                     have q697 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q683) (@Eq.refl Bool true)
                                                                                     let q698 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q249
                                                                                     let q699 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q683
                                                                                     have q700 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q696 q697 (@RankCircuits.Cash.Proof.aj ℝ q3 q698 q699)
                                                                                     let q701 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q276
                                                                                     have q702 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q698 q699) q701
                                                                                     have q703 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q700 q695 q702
                                                                                     have q704 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q676 q681) (RankCircuits.Cash.Proof.heqMul _ _ _ q694 q703)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q679 q680 _ q701 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q698 q699 q679 _ _
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q679 q699) (@RankCircuits.Cash.Proof.aj ℝ _ q698 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ q680 q701)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q705 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q346 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q707 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q3 q345)
                                                                                     have q708 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q389) q363
                                                                                     have q709 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q708 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q354
                                                                                     have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q344 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q711 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q345 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q344) q709 q710
                                                                                     have q712 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q711 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q713 := And.left (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q714 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q712 q713
                                                                                     have q715 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q344 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q716 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q344) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q345 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q204 q715 q16
                                                                                     have q717 := RankCircuits.Cash.L.negD _ _ 5 q716 (RankCircuits.Cash.L.packD _ _ q714)
                                                                                     have q719 := fun (q706 : RankCircuits.Cash.L.D q347 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q352 q10 q707
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q347) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q427) q194 q717 q706 rfl
                                                                                     have q720 := RankCircuits.Cash.L.negD _ _ _ q705 (RankCircuits.Cash.L.refute _ _ q719)
                                                                                     have q721 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q346) RankCircuits.Cash.Proof.Kind.ge q720
                                                                                     have q722 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10008, 0, 0⟩) rfl
                                                                                     have q723 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10008, 0, 0⟩) (⟨0, 10008, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q346) rfl
                                                                                     have q724 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q721 q722 q723
                                                                                     have q725 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q704 q724
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q698 _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q698 _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q726 := RankCircuits.Cash.Proof.node q613 (RankCircuits.Cash.Proof.node q632 q253)
                                                                                     let q727 := RankCircuits.Cash.Proof.node q679 q699
                                                                                     let q728 := RankCircuits.Cash.Proof.node q726 q727
                                                                                     have q729 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q726 q727) (@RankCircuits.Cash.Proof.aj ℝ q3 q631 q728)
                                                                                     let q730 := RankCircuits.Cash.Proof.leaf ⟨0, 10008, 0⟩ q346
                                                                                     let q731 := RankCircuits.Cash.Proof.node q698 q730
                                                                                     let q732 := RankCircuits.Cash.Proof.node q631 q728
                                                                                     have q733 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q729 (@RankCircuits.Cash.Proof.aj ℝ q3 q731 q732)
                                                                                     let q734 := RankCircuits.Cash.Proof.node q637 q680
                                                                                     have q735 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q637 q680) (@RankCircuits.Cash.Proof.aj ℝ q3 q734 q310)
                                                                                     let q736 := RankCircuits.Cash.Proof.node q701 q614
                                                                                     let q737 := RankCircuits.Cash.Proof.node q734 q310
                                                                                     have q738 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q614 q701) q735 (@RankCircuits.Cash.Proof.aj ℝ q3 q736 q737)
                                                                                     have q739 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q731 q732) (RankCircuits.Cash.Proof.node q736 q737)
                                                                                     have q740 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q733 q738 q739
                                                                                     have q741 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q671 q725 q740
                                                                                     have q742 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q540 (⟨0, 640, 0⟩) (⟨640, 0, 0⟩) rfl
                                                                                     have q743 := @RankCircuits.Cash.Proof.left1 ℝ _ q537 q559 q631 RankCircuits.Cash.Proof.z q537 q742 (@RankCircuits.Cash.Proof.azr ℝ q3 q537)
                                                                                     let q744 := RankCircuits.Cash.Proof.node q537 q583
                                                                                     have q745 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.node q537 q559) q583 q631 q537 q744 q743
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q537 q583)
                                                                                     have q746 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q745 (@RankCircuits.Cash.Proof.aj ℝ q3 q586 q744)
                                                                                     let q747 := RankCircuits.Cash.Proof.node q586 q744
                                                                                     have q748 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q746 (@RankCircuits.Cash.Proof.aj ℝ q3 q747 q728)
                                                                                     let q749 := RankCircuits.Cash.Proof.node q698 q536
                                                                                     let q750 := RankCircuits.Cash.Proof.node q582 q730
                                                                                     have q751 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q536 q698) (@RankCircuits.Cash.Proof.aj ℝ q3 q582 q730)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q749 q750)
                                                                                     have q752 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q749 q750) (RankCircuits.Cash.Proof.node q747 q728)
                                                                                     have q753 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q751 q748 q752
                                                                                     have q754 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨720, 0, 0⟩) (⟨2, 0, 0⟩) (⟨722, 0, 0⟩) rfl
                                                                                     let q755 := RankCircuits.Cash.Proof.leaf ⟨722, 0, 0⟩ q276
                                                                                     have q756 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.aj ℝ q3 q755 q614)
                                                                                     let q757 := RankCircuits.Cash.Proof.node q755 q614
                                                                                     have q758 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q756 (@RankCircuits.Cash.Proof.aj ℝ q3 q757 q594)
                                                                                     let q759 := RankCircuits.Cash.Proof.node q494 q310
                                                                                     have q760 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q494 q310) (@RankCircuits.Cash.Proof.aj ℝ q3 q734 q759)
                                                                                     have q761 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q757 q594) (RankCircuits.Cash.Proof.node q734 q759)
                                                                                     have q762 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q758 q760 q761
                                                                                     have q763 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q753 q762 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q764 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q600 q741 q763
                                                                                     have q765 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q322 (⟨0, 2560, 0⟩) (⟨2560, 0, 0⟩) rfl
                                                                                     have q766 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q346 (⟨10008, 0, 0⟩) (⟨0, 10008, 0⟩) rfl
                                                                                     have q767 := @RankCircuits.Cash.Proof.both ℝ _ q337 q435 q582 q730 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q765 q766 q16
                                                                                     have q768 := @RankCircuits.Cash.Proof.left1 ℝ _ q8 q441 q750 RankCircuits.Cash.Proof.z q8 q767 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q249 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have q770 := @RankCircuits.Cash.Proof.left1 ℝ _ q240 q268 q698 RankCircuits.Cash.Proof.z q240 q769 (@RankCircuits.Cash.Proof.azr ℝ q3 q240)
                                                                                     have q771 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q273 (⟨0, 320, 0⟩) (⟨320, 0, 0⟩) rfl
                                                                                     have q772 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q240 q268) q296 q698 q536 q240 RankCircuits.Cash.Proof.z q240 q770 q771
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q240)
                                                                                     have q773 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q772 q768 (@RankCircuits.Cash.Proof.aj ℝ q3 q240 q8)
                                                                                     have q774 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨534808373440286840034789, 0, 55803124999⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.node q240 q8)
                                                                                     have q775 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q773 q774
                                                                                     have q776 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q275 (⟨320, 0, 0⟩) (⟨0, 320, 0⟩) rfl
                                                                                     have q777 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q776 q642 q16
                                                                                     have q778 := @RankCircuits.Cash.Proof.right1 ℝ _ q613 (RankCircuits.Cash.Proof.node q632 q253) q450 RankCircuits.Cash.Proof.z q613 q777
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q613)
                                                                                     have q779 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q349 (⟨0, 10008, 0⟩) (⟨10008, 0, 0⟩) rfl
                                                                                     have q780 := @RankCircuits.Cash.Proof.right0 ℝ _ q679 q699 q436 RankCircuits.Cash.Proof.z q699 q779 (@RankCircuits.Cash.Proof.azl ℝ q3 q699)
                                                                                     let q781 := RankCircuits.Cash.Proof.node q699 q338
                                                                                     have q782 := @RankCircuits.Cash.Proof.left0 ℝ _ q436 q338 q727 q699 q781 q780 (@RankCircuits.Cash.Proof.aj ℝ q3 q699 q338)
                                                                                     have q783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q778 q782 (@RankCircuits.Cash.Proof.aj ℝ q3 q613 q781)
                                                                                     have q784 := @RankCircuits.Cash.Proof.aj ℝ q3 q747 (RankCircuits.Cash.Proof.node q613 q781)
                                                                                     have q785 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q783 q784
                                                                                     have q786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q775 q785 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q787 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨0, 7128, 0⟩) (⟨722, 0, 0⟩) (⟨0, 6406, 0⟩) rfl
                                                                                     let q788 := RankCircuits.Cash.Proof.leaf ⟨0, 6406, 0⟩ q276
                                                                                     have q789 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q787 (@RankCircuits.Cash.Proof.aj ℝ q3 q788 q614)
                                                                                     have q790 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246900920857648992, 17856⟩) (⟨0, 2489750208, 17856⟩)
                                                                                       (⟨0, 246900923347399200, 17856⟩) rfl
                                                                                     have q791 := @RankCircuits.Cash.Proof.aj ℝ q3 q241 (RankCircuits.Cash.Proof.leaf ⟨0, 246900923347399200, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q792 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q790 q791
                                                                                     let q793 := RankCircuits.Cash.Proof.node q241 (RankCircuits.Cash.Proof.leaf ⟨0, 246900923347399200, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q794 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q792 (@RankCircuits.Cash.Proof.aj ℝ q3 q560 q793)
                                                                                     have q795 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q788 q614) (RankCircuits.Cash.Proof.node q560 q793)
                                                                                     have q796 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q789 q794 q795
                                                                                     have q797 := @RankCircuits.Cash.Proof.right1 ℝ _ q494 q310 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q303) RankCircuits.Cash.Proof.z q494 q312
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q494)
                                                                                     have q798 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q797 (@RankCircuits.Cash.Proof.aj ℝ q3 q494 q305)
                                                                                     have q799 := @RankCircuits.Cash.Proof.aj ℝ q3 q734 (RankCircuits.Cash.Proof.node q494 q305)
                                                                                     have q800 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q798 q799
                                                                                     have q801 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q796 q800 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q802 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q786 q801 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q803 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q472 q764 q802
                                                                                     have q804 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q324 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q805 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q806 := @RankCircuits.Cash.Proof.left1 ℝ _ q686 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q324) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q324) RankCircuits.Cash.Proof.z q686 q805 (@RankCircuits.Cash.Proof.azr ℝ q3 q686)
                                                                                     have q807 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q327 q685 q653 q804 q806
                                                                                     have q808 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q807)
                                                                                     have q809 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q683) rfl
                                                                                     have q810 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                                                                                     let q811 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q683
                                                                                     let q812 := RankCircuits.Cash.Proof.leaf ⟨4, 0, 0⟩ q324
                                                                                     have q813 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q809 q810 (@RankCircuits.Cash.Proof.aj ℝ q3 q811 q812)
                                                                                     let q815 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q111) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q816 := RankCircuits.Cash.Proof.node q568 (RankCircuits.Cash.Proof.node q283 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q815))
                                                                                     have q817 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q111
                                                                                     have q818 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q819 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q815
                                                                                     have q820 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q284 (@RankCircuits.Cash.Proof.azl ℝ q3 q819)
                                                                                     have q821 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q818 q820 (@RankCircuits.Cash.Proof.azl ℝ q3 q819)
                                                                                     have q822 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q564 q280 q817 q50 (@RankCircuits.Cash.Proof.aj ℝ q3 q568 q283) q821
                                                                                     have q823 := @RankCircuits.Cash.L.weaken ℝ _ q111 1 3 rfl (RankCircuits.Cash.L.refute _ _ q129)
                                                                                     have q824 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q276 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q825 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q815 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q826 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q824 q825 q16
                                                                                     have q827 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q826 q16
                                                                                     have q829 := fun (q814 : RankCircuits.Cash.L.D q816 3) => RankCircuits.Cash.L.orClash _ _ _ _ q822 q823 (RankCircuits.Cash.L.negD _ _ _ q827 q814)
                                                                                     have q830 := @RankCircuits.Cash.L.unpackD ℝ q3 q816 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q829)
                                                                                     have q831 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q567) rfl
                                                                                     have q832 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q833 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1280, 0, 0⟩) (⟨0, 1280, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q815) rfl
                                                                                     have q834 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q832 q833 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q835 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ q567
                                                                                     let q836 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ q276
                                                                                     have q837 := @RankCircuits.Cash.Proof.aj ℝ q3 q835 (RankCircuits.Cash.Proof.node q836 (RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ q815))
                                                                                     have q838 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q831 q834 q837
                                                                                     have q839 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q808 q813) (RankCircuits.Cash.Proof.heqMul _ _ _ q830 q838)
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q835 _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q835) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q840 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q474 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q841 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q474 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q842 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q603)
                                                                                     have q843 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q841 q842
                                                                                     have q844 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q479 q601 q67 q840 q843
                                                                                     have q845 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q603 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q846 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q474) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q603)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q474) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q603) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q841 q845 q16
                                                                                     have q847 := RankCircuits.Cash.L.negD _ _ 4 q846 (RankCircuits.Cash.L.packD _ _ q844)
                                                                                     have q848 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q474) rfl
                                                                                     have q849 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q603) rfl
                                                                                     let q850 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q603
                                                                                     have q851 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q848 q849 (@RankCircuits.Cash.Proof.aj ℝ q3 q475 q850)
                                                                                     have q852 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q851 q847
                                                                                     have q853 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q475 q850) RankCircuits.Cash.Proof.Kind.eq q852
                                                                                     have q854 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80, 0, 0⟩) (⟨80, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q474) rfl
                                                                                     have q855 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨80, 0, 0⟩) (⟨0, 40, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q603) rfl
                                                                                     let q856 := RankCircuits.Cash.Proof.leaf ⟨80, 0, 0⟩ q474
                                                                                     let q857 := RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ q603
                                                                                     have q858 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q854 q855 (@RankCircuits.Cash.Proof.aj ℝ q3 q856 q857)
                                                                                     have q859 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q839 (RankCircuits.Cash.Proof.heqMul _ _ _ q853 q858)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q856 q857 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q835 _ q856 _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q835 q856)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q857) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q860 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q815 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q861 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q815 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q862 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q815) q546 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q815) RankCircuits.Cash.Proof.z q546 q861 (@RankCircuits.Cash.Proof.azl ℝ q3 q546)
                                                                                     have q863 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q817 q544 q52 q860 q862
                                                                                     have q864 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q542 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q865 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q861 q864 q16
                                                                                     have q866 := RankCircuits.Cash.L.negD _ _ 4 q865 (RankCircuits.Cash.L.packD _ _ q863)
                                                                                     have q867 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q815) rfl
                                                                                     have q868 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q542) rfl
                                                                                     have q869 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q867 q868 (@RankCircuits.Cash.Proof.aj ℝ _ q819 _)
                                                                                     have q870 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q869 q866
                                                                                     have q871 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q819 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 1⟩ q542)) RankCircuits.Cash.Proof.Kind.eq q870
                                                                                     have q872 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280, 0, 0⟩) (⟨1280, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q815) rfl
                                                                                     have q873 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1280, 0, 0⟩) (⟨0, 640, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q542) rfl
                                                                                     have q874 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q872 q873 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q875 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q606 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q876 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Real.log q75)
                                                                                     have q877 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q606 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q878 := RankCircuits.Cash.Proof.pre (Real.log q75) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q879 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q878
                                                                                     have q880 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q877 (@RankCircuits.Cash.Proof.azl ℝ q3 q879)
                                                                                     have q881 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q602 (RankCircuits.Cash.L.linkGiven _ _ _ q74 q876) q73 q875 q880
                                                                                     have q882 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q878 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q883 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q606) q879 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q606)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q878) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q877 q882 q16
                                                                                     have q884 := RankCircuits.Cash.L.negD _ _ 4 q883 (RankCircuits.Cash.L.packD _ _ q881)
                                                                                     have q885 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q606) rfl
                                                                                     have q886 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q878) (@Eq.refl Bool true)
                                                                                     let q887 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q878
                                                                                     have q888 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q885 q886 (@RankCircuits.Cash.Proof.aj ℝ q3 q607 q887)
                                                                                     have q889 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q888 q884
                                                                                     have q890 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q607 q887) RankCircuits.Cash.Proof.Kind.eq q889
                                                                                     have q891 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q606) rfl
                                                                                     have q892 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨20, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q878) rfl
                                                                                     let q893 := RankCircuits.Cash.Proof.leaf ⟨20, 0, 0⟩ q606
                                                                                     let q894 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q878
                                                                                     have q895 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q891 q892 (@RankCircuits.Cash.Proof.aj ℝ q3 q893 q894)
                                                                                     let q897 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q27) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q898 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q897
                                                                                     let q899 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q30) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q900 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q898 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q178)) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q899)
                                                                                     have q901 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q30
                                                                                     have q902 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q27
                                                                                     let q903 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q899
                                                                                     have q904 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q899 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q905 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q906 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q905 (@RankCircuits.Cash.Proof.azr ℝ q3 q898)
                                                                                     have q907 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q906 q904 (@RankCircuits.Cash.Proof.azr ℝ q3 q898)
                                                                                     have q908 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q901 q37 q902 q28 (@RankCircuits.Cash.Proof.ajs ℝ q3 q903 q179) q907
                                                                                     have q909 := @RankCircuits.Cash.L.weaken ℝ _ q27 1 3 rfl (RankCircuits.Cash.L.refute _ _ q189)
                                                                                     have q911 := fun (q896 : RankCircuits.Cash.L.D q900 3) => RankCircuits.Cash.L.orClash _ _ _ _ q908 q909 q896
                                                                                     have q912 := @RankCircuits.Cash.L.unpackD ℝ q3 q900 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q911)
                                                                                     have q913 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q899) rfl
                                                                                     have q914 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q897) (@Eq.refl Bool true)
                                                                                     have q915 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q178) rfl
                                                                                     let q916 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q897
                                                                                     let q917 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q178
                                                                                     have q918 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q914 q915 (@RankCircuits.Cash.Proof.aj ℝ q3 q916 q917)
                                                                                     let q919 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q899
                                                                                     have q920 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q916 q917) q919
                                                                                     have q921 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q918 q913 q920
                                                                                     let q922 := RankCircuits.Cash.Proof.node q894 q916
                                                                                     have q923 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q894 q916) (@RankCircuits.Cash.Proof.aj ℝ q3 q922 q917)
                                                                                     let q924 := RankCircuits.Cash.Proof.node q922 q917
                                                                                     have q925 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q923 (@RankCircuits.Cash.Proof.aj ℝ q3 q924 q919)
                                                                                     have q926 := @RankCircuits.Cash.Proof.aj ℝ q3 q893 (RankCircuits.Cash.Proof.node q924 q919)
                                                                                     have q927 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q925 q926
                                                                                     have q928 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q890 q895) (RankCircuits.Cash.Proof.heqMul _ _ _ q912 q921) q927
                                                                                     let q929 := RankCircuits.Cash.Proof.leaf ⟨0, 640, 0⟩ q542
                                                                                     let q930 := RankCircuits.Cash.Proof.node q929 q922
                                                                                     have q931 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q929 q922) (@RankCircuits.Cash.Proof.aj ℝ q3 q930 q917)
                                                                                     let q932 := RankCircuits.Cash.Proof.leaf ⟨1280, 0, 0⟩ q815
                                                                                     let q933 := RankCircuits.Cash.Proof.node q930 q917
                                                                                     have q934 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q931 (@RankCircuits.Cash.Proof.aj ℝ q3 q932 q933)
                                                                                     let q935 := RankCircuits.Cash.Proof.node q932 q933
                                                                                     have q936 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q934 (@RankCircuits.Cash.Proof.aj ℝ q3 q935 q919)
                                                                                     have q937 := @RankCircuits.Cash.Proof.aj ℝ q3 q893 (RankCircuits.Cash.Proof.node q935 q919)
                                                                                     have q938 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q936 q937
                                                                                     have q939 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q871 q874) q928 q938
                                                                                     have q942 := fun (q940 : RankCircuits.Cash.L.D q181 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q37 q39 q41 q180 _ _ 5 _
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q36) (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.packD _ _ q176) q940 rfl
                                                                                     have q943 := @RankCircuits.Cash.L.unpackD ℝ q3 q181 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q942)
                                                                                     have q944 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨10, 0, 0⟩) rfl
                                                                                     have q945 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q178) rfl
                                                                                     have q946 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q169) rfl
                                                                                     have q947 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q945 q946 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q948 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q943 q944 q947
                                                                                     have q949 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q950 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                     have q951 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q952 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q950 q951
                                                                                     have q953 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q214 q952)
                                                                                     have q954 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q955 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q950 q954 q16
                                                                                     have q956 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q24 rfl
                                                                                     have q957 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q220 rfl
                                                                                     have q958 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q956 q957 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q959 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q949 q958 (RankCircuits.Cash.L.negD _ _ 1 q955 q953)
                                                                                     have q960 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q961 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q204 q960 q16
                                                                                     have q962 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q961 q959)
                                                                                     have q963 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨534808373440286840034789, 0, 55803124999⟩)
                                                                                       (⟨0, 534808373440286840034789, 55803124999⟩) q24 rfl
                                                                                     have q964 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨534808373440286840034789, 0, 55803124999⟩)
                                                                                       (⟨246900924419676336, 0, 17856⟩) q220 rfl
                                                                                     have q965 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q963 q964 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q966 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q962 q225 q965
                                                                                     have q967 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q948 q966
                                                                                       (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q968 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q178 (⟨0, 2, 0⟩) (⟨10, 0, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                     let q969 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 0⟩ q178
                                                                                     have q970 := @RankCircuits.Cash.Proof.aj ℝ q3 q969 (RankCircuits.Cash.Proof.leaf ⟨246900924419676336, 0, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q971 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q968 q970
                                                                                     let q972 := RankCircuits.Cash.Proof.node q969 (RankCircuits.Cash.Proof.leaf ⟨246900924419676336, 0, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q973 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q971 (@RankCircuits.Cash.Proof.aj ℝ q3 q930 q972)
                                                                                     let q974 := RankCircuits.Cash.Proof.node q930 q972
                                                                                     have q975 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q973 (@RankCircuits.Cash.Proof.aj ℝ q3 q932 q974)
                                                                                     let q976 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q169
                                                                                     let q977 := RankCircuits.Cash.Proof.node q932 q974
                                                                                     let q978 := RankCircuits.Cash.Proof.node q919 q976
                                                                                     have q979 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q975 (@RankCircuits.Cash.Proof.aj ℝ q3 q919 q976) (@RankCircuits.Cash.Proof.aj ℝ q3 q977 q978)
                                                                                     have q980 := @RankCircuits.Cash.Proof.ajs ℝ q3 q893 (RankCircuits.Cash.Proof.leaf ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q981 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q893) (RankCircuits.Cash.Proof.node q977 q978)
                                                                                     have q982 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q980 q979 q981
                                                                                     have q983 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q939 q967 q982
                                                                                     have q984 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q815 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
                                                                                     have q985 := @RankCircuits.Cash.Proof.left1 ℝ _ q836 (RankCircuits.Cash.Proof.leaf ⟨0, 1280, 0⟩ q815) q932 RankCircuits.Cash.Proof.z q836 q984
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q836)
                                                                                     have q986 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q985 (@RankCircuits.Cash.Proof.aj ℝ q3 q836 q857)
                                                                                     let q987 := RankCircuits.Cash.Proof.node q836 q857
                                                                                     have q988 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q986 (@RankCircuits.Cash.Proof.aj ℝ q3 q987 q974)
                                                                                     let q989 := RankCircuits.Cash.Proof.node q987 q974
                                                                                     have q990 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q988 (@RankCircuits.Cash.Proof.aj ℝ q3 q989 q978)
                                                                                     let q991 := RankCircuits.Cash.Proof.node q811 q812
                                                                                     let q992 := RankCircuits.Cash.Proof.node q856 q835
                                                                                     let q993 := RankCircuits.Cash.Proof.node q893 q991
                                                                                     have q994 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q991 q893) (@RankCircuits.Cash.Proof.aj ℝ q3 q992 q993)
                                                                                     let q995 := RankCircuits.Cash.Proof.node q992 q993
                                                                                     have q996 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q995
                                                                                     have q997 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q994 q996
                                                                                     have q998 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q995) (RankCircuits.Cash.Proof.node q989 q978)
                                                                                     have q999 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q997 q990 q998
                                                                                     have q1000 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q859 q983 q999
                                                                                     have q1001 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q233 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1002 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q233 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1003 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q233) q903 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q233) RankCircuits.Cash.Proof.z q903 q1002 (@RankCircuits.Cash.Proof.azl ℝ q3 q903)
                                                                                     have q1004 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q230 q901 q31 q1001 q1003
                                                                                     have q1005 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q899 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1006 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1002 q1005 q16
                                                                                     have q1007 := RankCircuits.Cash.L.negD _ _ 4 q1006 (RankCircuits.Cash.L.packD _ _ q1004)
                                                                                     have q1008 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q233) rfl
                                                                                     have q1009 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q899) rfl
                                                                                     let q1010 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q899
                                                                                     have q1011 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1008 q1009 (@RankCircuits.Cash.Proof.aj ℝ q3 q234 q1010)
                                                                                     have q1012 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q1011 q1007
                                                                                     have q1013 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q234 q1010) RankCircuits.Cash.Proof.Kind.eq q1012
                                                                                     have q1014 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q233) rfl
                                                                                     have q1015 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q899) rfl
                                                                                     let q1016 := RankCircuits.Cash.Proof.leaf ⟨0, 4, 0⟩ q233
                                                                                     let q1017 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q899
                                                                                     have q1018 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1014 q1015 (@RankCircuits.Cash.Proof.aj ℝ q3 q1016 q1017)
                                                                                     let q1020 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q324
                                                                                     have q1021 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q117 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q1022 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1021 (@RankCircuits.Cash.Proof.azr ℝ q3 q635)
                                                                                     have q1023 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q1024 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1023 (@RankCircuits.Cash.Proof.azl ℝ q3 q643)
                                                                                     have q1025 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q45 q653
                                                                                     have q1026 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q1025 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q650
                                                                                     have q1027 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q1026 q248
                                                                                     have q1028 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q1027 q641
                                                                                     have q1029 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q117 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1030 := @RankCircuits.Cash.Proof.aj ℝ q3 q635 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q117)
                                                                                     have q1031 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q1028 (RankCircuits.Cash.Proof.normNeg _ _ _ q45 q1029) q1030
                                                                                     have q1033 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1034 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1033 q663 q16
                                                                                     have q1042 := fun (q1040 : RankCircuits.Cash.L.D q173 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q39
                                                                                       (RankCircuits.Cash.L.linkGiven _ _ _ q77 q78) q166 q171 _ _ 5 _ (@RankCircuits.Cash.L.topD ℝ q3 q38) (RankCircuits.Cash.L.refute _ _ q153)
                                                                                       (RankCircuits.Cash.L.negD _ _ 6 q165 q164) q1040 rfl
                                                                                     have q1043 := @RankCircuits.Cash.L.unpackD ℝ q3 q173 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q1042)
                                                                                     have q1044 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q169) rfl
                                                                                     have q1045 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
                                                                                     have q1046 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1044 q1045 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q1047 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1043 q944 q1046
                                                                                     have q1050 := fun (q1048 : RankCircuits.Cash.L.D q415 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q367 q381 q383 q421 _ _ _ 2
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q366) q387 q408 (@RankCircuits.Cash.L.negD ℝ _ q415 _ 1 q414 q1048) rfl
                                                                                     have q1051 := RankCircuits.Cash.L.negD _ _ _ q414 (RankCircuits.Cash.L.refute _ _ q1050)
                                                                                     have q1052 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q419)) RankCircuits.Cash.Proof.Kind.ge q1051
                                                                                     have q1053 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20016, 0, 0⟩) (⟨0, 20016, 0⟩) q506 rfl
                                                                                     have q1054 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨20016, 0, 0⟩) (⟨0, 60048, 0⟩) q220 rfl
                                                                                     have q1055 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20016, 0, 0⟩) (⟨20016, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q411) rfl
                                                                                     have q1056 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1054 q1055 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q1057 := RankCircuits.Cash.Proof.leaf ⟨20016, 0, 0⟩ q411
                                                                                     have q1058 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1057)
                                                                                     have q1059 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1053 q1056 q1058
                                                                                     have q1060 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q1052 q512 q1059
                                                                                     let q1061 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q169
                                                                                     let q1062 := RankCircuits.Cash.Proof.node q1061 q1057
                                                                                     let q1063 := RankCircuits.Cash.Proof.leaf ⟨0, 10, 0⟩ q167
                                                                                     have q1064 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1061 q1057) (@RankCircuits.Cash.Proof.aj ℝ q3 q1062 q1063)
                                                                                     let q1065 := RankCircuits.Cash.Proof.node q1062 q1063
                                                                                     have q1066 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1065
                                                                                     have q1067 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1064 q1066
                                                                                     have q1068 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1065)
                                                                                     have q1069 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1067 q1068
                                                                                     have q1070 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q1047 q1060 q1069
                                                                                     have q1071 := @RankCircuits.Cash.Proof.ajs ℝ q3 q325 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q1072 := RankCircuits.Cash.Proof.node q643 q1062
                                                                                     have q1073 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q643 q1062) (@RankCircuits.Cash.Proof.aj ℝ q3 q1072 q1063)
                                                                                     let q1074 := RankCircuits.Cash.Proof.node q1072 q1063
                                                                                     have q1075 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1074
                                                                                     have q1076 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1073 q1075
                                                                                     let q1077 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q325
                                                                                     have q1078 := @RankCircuits.Cash.Proof.aj ℝ q3 q1077 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1074)
                                                                                     have q1079 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1071 q1076 q1078
                                                                                     let q1081 := RankCircuits.Cash.Proof.node q1017 q1072
                                                                                     have q1082 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1017 q1072) (@RankCircuits.Cash.Proof.aj ℝ q3 q1081 q1063)
                                                                                     let q1083 := RankCircuits.Cash.Proof.node q1081 q1063
                                                                                     have q1084 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1083
                                                                                     have q1085 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1082 q1084
                                                                                     let q1086 := RankCircuits.Cash.Proof.node q1016 q1077
                                                                                     have q1087 := @RankCircuits.Cash.Proof.aj ℝ q3 q1086 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1083)
                                                                                     have q1088 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1016 q1077) q1085 q1087
                                                                                     have q1090 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q75))
                                                                                     have q1091 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1092 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q878) q172
                                                                                     have q1093 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q876 q882)
                                                                                       (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q1091) q1092
                                                                                     have q1094 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q1093 q1090
                                                                                     have q1095 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q878 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q1096 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167
                                                                                     have q1097 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q878) q172 q879 q1096 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1095 q168 q16
                                                                                     have q1098 := RankCircuits.Cash.L.negD _ _ 4 q1097 (RankCircuits.Cash.L.packD _ _ q1094)
                                                                                     have q1099 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q879 q1096) RankCircuits.Cash.Proof.Kind.eq q1098
                                                                                     have q1100 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q878) rfl
                                                                                     have q1101 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q167) rfl
                                                                                     let q1102 := RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q878
                                                                                     have q1103 := @RankCircuits.Cash.Proof.aj ℝ q3 q1102 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q167)
                                                                                     have q1104 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1100 q1101 q1103
                                                                                     have q1105 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1102
                                                                                     have q1106 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q167 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                     have q1107 := @RankCircuits.Cash.Proof.left1 ℝ _ q1081 q1063 (RankCircuits.Cash.Proof.leaf ⟨10, 0, 0⟩ q167) RankCircuits.Cash.Proof.z q1081 q1106
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q1081)
                                                                                     let q1108 := RankCircuits.Cash.Proof.node q1102 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q1109 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1105 q1107 (@RankCircuits.Cash.Proof.aj ℝ q3 q1108 q1081)
                                                                                     have q1110 := @RankCircuits.Cash.Proof.aj ℝ q3 q1086 (RankCircuits.Cash.Proof.node q1108 q1081)
                                                                                     have q1111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1109 q1110
                                                                                     have q1113 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q521 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1114 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q521 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1115 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q521) q480 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q521) RankCircuits.Cash.Proof.z q480 q1114 (@RankCircuits.Cash.Proof.azl ℝ q3 q480)
                                                                                     have q1116 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q518 q478 q62 q1113 q1115
                                                                                     have q1117 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q476 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1118 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1114 q1117 q16
                                                                                     have q1119 := RankCircuits.Cash.L.negD _ _ 4 q1118 (RankCircuits.Cash.L.packD _ _ q1116)
                                                                                     have q1120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q521) rfl
                                                                                     have q1121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q476) rfl
                                                                                     have q1122 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1120 q1121 (@RankCircuits.Cash.Proof.aj ℝ _ q522 _)
                                                                                     have q1123 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q1122 q1119
                                                                                     have q1124 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q522 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 1⟩ q476)) RankCircuits.Cash.Proof.Kind.eq q1123
                                                                                     have q1125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160, 0, 0⟩) (⟨160, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q521) rfl
                                                                                     have q1126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨160, 0, 0⟩) (⟨0, 80, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q476) rfl
                                                                                     have q1127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1125 q1126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q1128 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1129 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q276 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1130 := @RankCircuits.Cash.Proof.left1 ℝ _ q1020 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q276) q701 RankCircuits.Cash.Proof.z q1020 q1129
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q1020)
                                                                                     have q1131 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q280 q327 q44 q1128 q1130
                                                                                     have q1132 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q1131)
                                                                                     have q1133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2563, 0⟩) (⟨0, 2563, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q324) rfl
                                                                                     have q1134 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2563, 0⟩) (⟨5126, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q276) rfl
                                                                                     have q1135 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1133 q1134 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q1136 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1124 q1127) (RankCircuits.Cash.Proof.heqMul _ _ _ q1132 q1135)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q1137 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q897 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1138 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q897 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q1139 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q897
                                                                                     have q1140 := @RankCircuits.Cash.Proof.left0 ℝ _ q1139 q311 q916 RankCircuits.Cash.Proof.z q311 q1138 (@RankCircuits.Cash.Proof.azl ℝ q3 q311)
                                                                                     have q1141 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q902 q309 q25 q1137 q1140
                                                                                     have q1142 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q304 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q1143 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1138 q1142 q16
                                                                                     have q1144 := RankCircuits.Cash.L.negD _ _ 4 q1143 (RankCircuits.Cash.L.packD _ _ q1141)
                                                                                     have q1145 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q897) rfl
                                                                                     have q1146 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q304) rfl
                                                                                     let q1147 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q304
                                                                                     have q1148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q1145 q1146 (@RankCircuits.Cash.Proof.aj ℝ q3 q898 q1147)
                                                                                     have q1149 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q243 q1148 q1144
                                                                                     have q1150 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q898 q1147) RankCircuits.Cash.Proof.Kind.eq q1149
                                                                                     have q1151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q897) rfl
                                                                                     have q1152 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q304) rfl
                                                                                     have q1153 := @RankCircuits.Cash.Proof.mulL ℝ _ q898 q1147 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) q1139 q311
                                                                                       (RankCircuits.Cash.Proof.node q1139 q311) q1151 q1152 (@RankCircuits.Cash.Proof.aj ℝ q3 q1139 q311)
                                                                                     have q1154 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q1136 (RankCircuits.Cash.Proof.heqMul _ _ _ q1150 q1153)
                                                                                       (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q1139 q311 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q1139)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q311) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q1155 := RankCircuits.Cash.Proof.node q1102 q1139
                                                                                     have q1156 := @RankCircuits.Cash.Proof.aj ℝ q3 q1155 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q1157 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q1102 q1139) q1156
                                                                                     let q1158 := RankCircuits.Cash.Proof.leaf ⟨5126, 0, 0⟩ q276
                                                                                     let q1159 := RankCircuits.Cash.Proof.node q1155 (RankCircuits.Cash.Proof.leaf ⟨0, 60048, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q1160 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q1157 (@RankCircuits.Cash.Proof.aj ℝ q3 q1158 q1159)
                                                                                     let q1161 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 80, 0⟩ q476) q311
                                                                                     let q1162 := RankCircuits.Cash.Proof.node q1158 q1159
                                                                                     let q1163 := RankCircuits.Cash.Proof.node q1081 q1161
                                                                                     have q1164 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1160 (@RankCircuits.Cash.Proof.aj ℝ q3 q1081 q1161)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q1162 q1163)
                                                                                     have q1165 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q324 (⟨0, 1, 0⟩) (⟨0, 2563, 0⟩) (⟨0, 2564, 0⟩) rfl
                                                                                     let q1166 := RankCircuits.Cash.Proof.leaf ⟨160, 0, 0⟩ q521
                                                                                     have q1167 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1166
                                                                                     let q1168 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q1166
                                                                                     let q1169 := RankCircuits.Cash.Proof.leaf ⟨0, 2564, 0⟩ q324
                                                                                     have q1170 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1167 q1165 (@RankCircuits.Cash.Proof.aj ℝ q3 q1168 q1169)
                                                                                     let q1171 := RankCircuits.Cash.Proof.node q1168 q1169
                                                                                     have q1172 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1170 (@RankCircuits.Cash.Proof.aj ℝ q3 q1016 q1171)
                                                                                     have q1173 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1016 q1171) (RankCircuits.Cash.Proof.node q1162 q1163)
                                                                                     have q1174 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1172 q1164 q1173
                                                                                     have q1176 := @RankCircuits.Cash.Proof.aj ℝ q3 q856 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q1177 := RankCircuits.Cash.Proof.node q856 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q1178 := RankCircuits.Cash.Proof.node q1166 q835
                                                                                     have q1179 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1176 (@RankCircuits.Cash.Proof.ajs ℝ q3 q835 q1166)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q1177 q1178)
                                                                                     have q1180 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q324 (⟨4, 0, 0⟩) (⟨0, 2564, 0⟩) (⟨0, 2560, 0⟩) rfl
                                                                                     let q1181 := RankCircuits.Cash.Proof.leaf ⟨0, 2560, 0⟩ q324
                                                                                     have q1182 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1180 (@RankCircuits.Cash.Proof.aj ℝ q3 q811 q1181)
                                                                                     let q1183 := RankCircuits.Cash.Proof.node q811 q1181
                                                                                     have q1184 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1182 (@RankCircuits.Cash.Proof.aj ℝ q3 q893 q1183)
                                                                                     let q1185 := RankCircuits.Cash.Proof.node q1177 q1178
                                                                                     let q1186 := RankCircuits.Cash.Proof.node q893 q1183
                                                                                     have q1187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1179 q1184 (@RankCircuits.Cash.Proof.aj ℝ q3 q1185 q1186)
                                                                                     have q1188 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q1016
                                                                                     have q1189 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q1016) (RankCircuits.Cash.Proof.node q1185 q1186)
                                                                                     have q1190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1188 q1187 q1189
                                                                                     have q1191 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q878 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                     have q1192 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q897 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have q1193 := @RankCircuits.Cash.Proof.both ℝ _ q894 q916 q1102 q1139 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1191 q1192 q16
                                                                                     have q1194 := @RankCircuits.Cash.Proof.left1 ℝ _ q929 q922 q1155 RankCircuits.Cash.Proof.z q929 q1193 (@RankCircuits.Cash.Proof.azr ℝ q3 q929)
                                                                                     have q1195 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨246900924419676336, 0, 17856⟩) (⟨0, 60048, 0⟩)
                                                                                       (⟨246900923347399200, 0, 17856⟩) rfl
                                                                                     have q1196 := @RankCircuits.Cash.Proof.aj ℝ q3 q969 (RankCircuits.Cash.Proof.leaf ⟨246900923347399200, 0, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q1197 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q1195 q1196
                                                                                     let q1198 := RankCircuits.Cash.Proof.node q969 (RankCircuits.Cash.Proof.leaf ⟨246900923347399200, 0, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q1199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1194 q1197 (@RankCircuits.Cash.Proof.aj ℝ q3 q929 q1198)
                                                                                     have q1200 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q276 (⟨1280, 0, 0⟩) (⟨5126, 0, 0⟩) (⟨6406, 0, 0⟩) rfl
                                                                                     let q1201 := RankCircuits.Cash.Proof.leaf ⟨6406, 0, 0⟩ q276
                                                                                     have q1202 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q1200 (@RankCircuits.Cash.Proof.aj ℝ q3 q1201 q857)
                                                                                     have q1203 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q1201 q857) (RankCircuits.Cash.Proof.node q929 q1198)
                                                                                     have q1204 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1202 q1199 q1203
                                                                                     have q1205 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q899 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q1206 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q169 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                     have q1207 := @RankCircuits.Cash.Proof.right0 ℝ _ q1061 q1057 q976 RankCircuits.Cash.Proof.z q1057 q1206 (@RankCircuits.Cash.Proof.azl ℝ q3 q1057)
                                                                                     let q1208 := RankCircuits.Cash.Proof.node q643 q1057
                                                                                     have q1209 := @RankCircuits.Cash.Proof.right1 ℝ _ q643 q1062 q976 q1057 q1208 q1207 (@RankCircuits.Cash.Proof.aj ℝ q3 q643 q1057)
                                                                                     have q1210 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1205 q1209 (@RankCircuits.Cash.Proof.azl ℝ q3 q1208)
                                                                                     have q1211 := @RankCircuits.Cash.Proof.right0 ℝ _ q1081 q1161 q978 q1208 (RankCircuits.Cash.Proof.node q1208 q1161) q1210
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q3 q1208 q1161)
                                                                                     have q1212 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1204 q1211 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q1213 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1190 q1212 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q1215 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q521 (⟨0, 160, 0⟩) (⟨160, 0, 0⟩) rfl
                                                                                     have q1216 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q567 (⟨0, 1280, 0⟩) (⟨1280, 0, 0⟩) rfl
                                                                                     have q1217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1215 q1216 q16
                                                                                     have q1218 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q474 (⟨0, 80, 0⟩) (⟨80, 0, 0⟩) rfl
                                                                                     have q1219 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20016, 0, 0⟩) (⟨0, 20016, 0⟩) rfl
                                                                                     have q1220 := @RankCircuits.Cash.Proof.both ℝ _ q493 (RankCircuits.Cash.Proof.leaf ⟨20016, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q856 (RankCircuits.Cash.Proof.leaf ⟨0, 20016, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1218 q1219 q16
                                                                                     have q1221 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1220 q1217 q16
                                                                                     have q1222 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q606 (⟨0, 20, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                                     have q1223 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q683 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have q1224 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q324 (⟨2560, 0, 0⟩) (⟨0, 2560, 0⟩) rfl
                                                                                     have q1225 := @RankCircuits.Cash.Proof.both ℝ _ q699 q338 q811 q1181 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1223 q1224 q16
                                                                                     have q1226 := @RankCircuits.Cash.Proof.both ℝ _ q613 q781 q893 q1183 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1222 q1225 q16
                                                                                     have q1227 := @RankCircuits.Cash.Proof.both ℝ _ q747
                                                                                       (RankCircuits.Cash.Proof.node q613 q781) q1185 q1186 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1221 q1226 q16
                                                                                     have q1228 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨534808373440286840034789, 0, 55803124999⟩)
                                                                                       (⟨0, 534808373440286840034789, 55803124999⟩) rfl
                                                                                     have q1229 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q233 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                                                     have q1230 := @RankCircuits.Cash.Proof.left0 ℝ _ q240 q8 q1016 RankCircuits.Cash.Proof.z q8 q1229 (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     have q1231 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨534808373440286840034789, 0, 55803124999⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.node q240 q8) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 534808373440286840034789, 55803124999⟩ RankCircuits.Cash.Proof.eps) q1016 RankCircuits.Cash.Proof.z q8 q8 q1228 q1230
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     have q1232 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1231 q1227 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q1233 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q276 (⟨0, 6406, 0⟩) (⟨6406, 0, 0⟩) rfl
                                                                                     have q1234 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q603 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
                                                                                     have q1235 := @RankCircuits.Cash.Proof.both ℝ _ q788 q614 q1201 q857 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1233 q1234 q16
                                                                                     have q1236 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q542 (⟨640, 0, 0⟩) (⟨0, 640, 0⟩) rfl
                                                                                     have q1237 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q178 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                                                                     have q1238 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 246900923347399200, 17856⟩) (⟨246900923347399200, 0, 17856⟩) rfl
                                                                                     have q1239 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1237 q1238 q16
                                                                                     have q1240 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1236 q1239 q16
                                                                                     have q1241 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q788 q614) (RankCircuits.Cash.Proof.node q560 q793)
                                                                                       (RankCircuits.Cash.Proof.node q1201 q857)
                                                                                       (RankCircuits.Cash.Proof.node q929 q1198) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q1235 q1240 q16
                                                                                     have q1242 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q411 (⟨0, 20016, 0⟩) (⟨20016, 0, 0⟩) rfl
                                                                                     have q1243 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q663 q1242 q16
                                                                                     have q1244 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q476 (⟨80, 0, 0⟩) (⟨0, 80, 0⟩) rfl
                                                                                     have q1245 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1244 q313 q16
                                                                                     have q1246 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1243 q1245 q16
                                                                                     have q1247 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1241 q1246 q16
                                                                                     have q1248 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q1232 q1247 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q1250 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q1252 := fun (q1 : (¬e.eps * e.s ^ 10 ≤ e.s ^ 2 :)) => have q1032 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q1031
                                                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q1037 := (fun (q1019 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node q1020 q637) 5) =>
                                                                                       have q1035 := (@RankCircuits.Cash.L.negD ℝ _ (RankCircuits.Cash.Proof.node q1020 q637) (RankCircuits.Cash.Proof.node q325 q643) 5 q1034 q1019 :);
                                                                                       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q639 q327 q1022 q1024 _ _ 1 6 (@RankCircuits.Cash.L.topD ℝ q3 q635)
                                                                                       (RankCircuits.Cash.L.refute _ _ q123) (RankCircuits.Cash.L.packD _ _ q1032) q1035 (@Eq.refl Bool true) :) :);
                                                                                       have q1038 := (RankCircuits.Cash.L.negD _ _ _ q1034 (RankCircuits.Cash.L.refute _ _ q1037) :); have q1039 := (@RankCircuits.Cash.L.unpackD ℝ q3
                                                                                       (RankCircuits.Cash.Proof.node q325 q643) RankCircuits.Cash.Proof.Kind.gt q1038 :);
                                                                                       have q1080 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q1039 q1070 q1079 :);
                                                                                       have q1089 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q1013 q1018) q1080 q1088 :);
                                                                                       have q1112 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q1089 (RankCircuits.Cash.Proof.heqMul _ _ _ q1099 q1104) q1111 :);
                                                                                       have q1175 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q1112 q1154 q1174 :);
                                                                                       have q1214 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q1000 q1175 q1213 :);
                                                                                       have q1249 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q803 q1214 q1248 :);
                                                                                       have q1251 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q212 q1249 q1250 :); (RankCircuits.Cash.Proof.hfalse q1251 :)
                                                                                     exact Classical.byContradiction q1252)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q3 := RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps
                                                                                     have q4 := RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q3)
                                                                                     have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                                                     have q6 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                     have q7 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q6
                                                                                     have q8 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q9 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.eps) q7 q8
                                                                                     have q10 := And.right (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q11 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q9 (And.left (And.right (And.right q10)))
                                                                                     have q13 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                     have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 10 10 q13) rfl
                                                                                     have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q13) rfl
                                                                                     have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q13) rfl
                                                                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q13) rfl
                                                                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q13) rfl
                                                                                     have q23 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q7 q23
                                                                                     have q25 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q24 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q27 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q22 1 1 _ (RankCircuits.Cash.L.packD _ _ q25) (RankCircuits.Cash.L.packD _ _ q25) q21 rfl
                                                                                     have q29 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q27) (RankCircuits.Cash.L.refute _ _ q27) q19 rfl
                                                                                     have q31 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)) 6) =>
                                                                                       RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ 1 _ (RankCircuits.Cash.L.refute _ _ q29) (RankCircuits.Cash.L.packD _ _ q25) q17 rfl
                                                                                     have q33 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                                                                                       (RankCircuits.Cash.L.refute _ _ q31) (RankCircuits.Cash.L.refute _ _ q31) q15 rfl
                                                                                     have q35 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q3) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                                                                                       (RankCircuits.Cash.L.refute _ _ q33) (RankCircuits.Cash.L.refute _ _ q33) q12 rfl
                                                                                     have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.eps 1 q3) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q37 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s)
                                                                                     have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q37 q22
                                                                                     have q39 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q38 q20
                                                                                     have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q39 (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.s) q18
                                                                                     have q41 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q16
                                                                                     have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q41 q14
                                                                                     have q43 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 e.eps) q42 q5
                                                                                     have q44 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre e.eps 1 q3) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q45 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q43 q44)
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                                                                     have q49 := fun (q1 : ¬0 < Env.delta e) => have q46 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q45
                                                                                       (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q47 := (RankCircuits.Cash.L.negD _ _ 5 q36 (RankCircuits.Cash.L.packD _ _ q46) :);
                                                                                       (RankCircuits.Cash.L.Product.conflict _ _ _ q5 1 _ 6 (RankCircuits.Cash.L.packD _ _ q11) (RankCircuits.Cash.L.refute _ _ q35) q47 rfl :)
                                                                                     exact Classical.byContradiction q49)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q4 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                                                                     let q5 := RankCircuits.Cash.Proof.pre e.s 1 q4
                                                                                     let q6 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                                                     let q7 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q6) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                     have q9 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q6
                                                                                     have q10 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                                                                                     have q11 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q12 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q11 (@RankCircuits.Cash.Proof.azl ℝ q3 q6)
                                                                                     have q14 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q4)
                                                                                     have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                                                                                     let q17 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                                                     have q18 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                                                                                     have q19 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q18
                                                                                     have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                                     let q22 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q23 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                                                                     have q24 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q23
                                                                                     have q25 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q26 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                                                                                     have q27 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                                                                                     have q28 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q18 rfl
                                                                                     have q29 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                                                                                     have q31 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                                                                                     have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q18 rfl
                                                                                     have q33 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q34 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
                                                                                       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q18 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q29 q30 q31 q32 q33
                                                                                     have q35 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q36 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q34 q25 q26 q27 q28 q35
                                                                                     have q37 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                                                     have q38 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q23 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q23 q37 (@RankCircuits.Cash.Proof.azl ℝ q3 q23)
                                                                                     have q39 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                                                                                     have q40 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q18 rfl
                                                                                     have q41 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                                                                                     have q42 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q39 q40 (RankCircuits.Cash.L.packD _ _ q41)
                                                                                     have q43 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                                                                                     have q44 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                                                                                     have q45 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                     have q46 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q45
                                                                                     have q47 := @RankCircuits.Cash.Proof.ajs ℝ q3 q23 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q48 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q44 q46 q47
                                                                                     have q49 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q48 (And.left (Env.Valid.scales v))
                                                                                     have q50 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q51 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                                                                                     have q52 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q37 q50 q51
                                                                                     have q53 := RankCircuits.Cash.L.negD _ _ 5 q52 (RankCircuits.Cash.L.packD _ _ q49)
                                                                                     have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                                     have q55 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q22) rfl
                                                                                     have q56 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q57 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q43 q56 q53
                                                                                     have q58 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                                                                     have q60 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q59 q51
                                                                                     have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q18 rfl
                                                                                     have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q22) rfl
                                                                                     have q63 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q23
                                                                                     have q64 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q61 q62 q63
                                                                                     have q65 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q39 q64 (RankCircuits.Cash.L.negD _ _ _ q60 q57)
                                                                                     have q66 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q67 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q68 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q23) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q69 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                                                     have q70 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q67 (@RankCircuits.Cash.Proof.azr ℝ q3 q69)
                                                                                     have q71 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q70 q66 (@RankCircuits.Cash.Proof.azr ℝ q3 q69)
                                                                                     let q72 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q69 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q74 := fun (q21 : RankCircuits.Cash.L.D q23 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q36 q38 q71 _ _ _ _ q21 q42 q65
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q72) (@Eq.refl Bool true)
                                                                                     have q76 := fun (q16 : RankCircuits.Cash.L.D q17 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q74)
                                                                                       (RankCircuits.Cash.L.refute _ _ q74) q16 rfl
                                                                                     have q77 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q51
                                                                                     let q78 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q79 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q77 (@RankCircuits.Cash.Proof.azr ℝ q3 q78)
                                                                                     have q80 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q79 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q82 := fun (q13 : RankCircuits.Cash.L.D q6 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ 1 _ (RankCircuits.Cash.L.refute _ _ q76)
                                                                                       (RankCircuits.Cash.L.packD _ _ q80) q13 rfl
                                                                                     have q83 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q44) q20
                                                                                     have q85 := @RankCircuits.Cash.Proof.normMul ℝ _ ((Nat.cast e.d ^ 2 : ℝ) :) e.s q17 q78 q6 q84 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q15
                                                                                     have q86 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q87 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q6 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q5) q85 q86
                                                                                     have q88 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q87 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q89 := And.left (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q90 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q88 q89
                                                                                     have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q92 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q5) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q6 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q58 q91 q51
                                                                                     have q93 := RankCircuits.Cash.L.negD _ _ 5 q92 (RankCircuits.Cash.L.packD _ _ q90)
                                                                                     have q95 := fun (q2 : RankCircuits.Cash.L.D q8 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q9 q10 q12
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q8) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q82) q83 q93 q2 rfl
                                                                                     have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q97 := RankCircuits.Cash.L.negD _ _ _ q96 (RankCircuits.Cash.L.refute _ _ q95)
                                                                                     let q98 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                                                     have q99 := @RankCircuits.Cash.L.unpackD ℝ q3 q98 RankCircuits.Cash.Proof.Kind.ge q97
                                                                                     have q100 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                                                                                     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q102 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q103 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q101 q102
                                                                                     have q104 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q29 q103)
                                                                                     have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                                     have q106 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q106 rfl
                                                                                     have q108 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q105 q107 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q109 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q100 q108 q104
                                                                                     have q110 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q109
                                                                                     have q111 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨427504694996232486039, 0, 446424999999⟩) rfl
                                                                                     have q112 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨427504694996232486039, 0, 446424999999⟩) q18 rfl
                                                                                     have q113 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 446424999999⟩)
                                                                                       (⟨0, 24670355801124, 17856⟩) q106 rfl
                                                                                     have q114 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q112 q113 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q115 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q110 q111 q114
                                                                                     have q116 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                                                                                     let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                                                                                     have q118 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q117
                                                                                     let q119 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                                                                                     have q120 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q119
                                                                                     have q121 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q18) rfl
                                                                                     let q122 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q117) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q123 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q122 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q122 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q119) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q126 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q125
                                                                                     have q127 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q124 (@RankCircuits.Cash.Proof.azl ℝ q3 q126)
                                                                                     have q128 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q118 q120 q121 q123 q127
                                                                                     have q129 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q130 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q124 q129 q51
                                                                                     have q131 := RankCircuits.Cash.L.negD _ _ 4 q130 (RankCircuits.Cash.L.packD _ _ q128)
                                                                                     have q132 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q122) (@Eq.refl Bool true)
                                                                                     have q133 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                                                                     let q134 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q122
                                                                                     let q135 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q125
                                                                                     have q136 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@RankCircuits.Cash.Proof.aj ℝ q3 q134 q135)
                                                                                     have q137 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q116 q136 q131
                                                                                     have q138 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q134 q135) RankCircuits.Cash.Proof.Kind.eq q137
                                                                                     have q139 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q122) rfl
                                                                                     have q140 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                                                                     let q141 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q122
                                                                                     let q142 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q125
                                                                                     have q143 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q139 q140 (@RankCircuits.Cash.Proof.aj ℝ q3 q141 q142)
                                                                                     have q146 := fun (q144 : RankCircuits.Cash.L.D q72 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q24 q36 q38 q71 _ _ _ _
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q23) q42 q65 q144 rfl
                                                                                     have q147 := @RankCircuits.Cash.L.unpackD ℝ q3 q72 RankCircuits.Cash.Proof.Kind.ge (RankCircuits.Cash.L.refute _ _ q146)
                                                                                     have q148 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 6, 0⟩) q106 rfl
                                                                                     have q149 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q68) (@Eq.refl Bool true)
                                                                                     have q150 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q151 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q150 rfl
                                                                                     let q152 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q68
                                                                                     have q153 := @RankCircuits.Cash.Proof.aj ℝ q3 q152 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q154 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q149 q151 q153
                                                                                     have q155 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q152 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q156 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q154 q148 q155
                                                                                     have q157 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q147 q31 q156
                                                                                     have q158 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q78
                                                                                     let q159 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                                                                                     have q160 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q159
                                                                                     have q161 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q18) rfl
                                                                                     let q162 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q78) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q163 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q164 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q165 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q159) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q166 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                                                                                     have q167 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q164 (@RankCircuits.Cash.Proof.azr ℝ q3 q166)
                                                                                     have q168 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q158 q160 q161 q163 q167
                                                                                     have q169 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q168)
                                                                                     have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3, 7⟩) (⟨0, 3, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) (@Eq.refl Bool true)
                                                                                     have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 3, 7⟩) (⟨3, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                                                                     let q172 := RankCircuits.Cash.Proof.leaf ⟨0, 3, 7⟩ q165
                                                                                     let q173 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 3⟩ q162
                                                                                     have q174 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@RankCircuits.Cash.Proof.aj ℝ q3 q172 q173)
                                                                                     have q175 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q157 (RankCircuits.Cash.Proof.heqMul _ _ _ q169 q174)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q172 q173 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q152 _ q172 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q172)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q152 _)) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q173) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q176 := RankCircuits.Cash.Proof.node q142 q172
                                                                                     have q177 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q176
                                                                                     have q178 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q142 q172) q177
                                                                                     let q179 := RankCircuits.Cash.Proof.node q141 q152
                                                                                     let q180 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q176
                                                                                     have q181 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q141 q152) q178 (@RankCircuits.Cash.Proof.aj ℝ q3 q179 q180)
                                                                                     have q182 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q179 q180) (RankCircuits.Cash.Proof.node q173 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                     have q183 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q181 q182
                                                                                     have q184 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q138 q143) q175 q183
                                                                                     have q185 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q179
                                                                                     let q186 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q179
                                                                                     have q187 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.aj ℝ q3 q186 q180)
                                                                                     have q188 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 24670355801124, 17856⟩) (⟨0, 6, 0⟩) (⟨0, 24670355908266, 17856⟩) rfl
                                                                                     have q189 := @RankCircuits.Cash.Proof.aj ℝ q3 q173 (RankCircuits.Cash.Proof.leaf ⟨0, 24670355908266, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q190 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q188 q189
                                                                                     have q191 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q186 q180) (RankCircuits.Cash.Proof.node q173 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 24670355908266, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                     have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q190 q191
                                                                                     have q193 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q115 q184 q192
                                                                                     have q194 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 35713⟩) rfl
                                                                                     have q195 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q195 rfl
                                                                                     have q197 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q197 rfl
                                                                                     have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                                                     have q200 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q201 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q199 q200
                                                                                     have q202 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q29 q25 q31 q27 q196 q198 q201 (@Eq.refl Bool true)
                                                                                     have q203 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 35713⟩) (⟨1, 0, 0⟩) q150 rfl
                                                                                     have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 35713⟩) (⟨0, 124388, 17856⟩) q106 rfl
                                                                                     have q205 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q203 q204 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q206 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q194 q205 (RankCircuits.Cash.L.packD _ _ q202)
                                                                                     have q207 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 124388, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q206
                                                                                     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q150 rfl
                                                                                     have q209 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 124388, 17856⟩) (⟨2, 0, 0⟩) (⟨0, 248776, 17856⟩) q106 rfl
                                                                                     have q210 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q208 q209 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q211 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q207 q31 q210
                                                                                     have q212 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q17
                                                                                     have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q68 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q68 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q215 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q17) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
                                                                                     have q217 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q214 (@RankCircuits.Cash.Proof.azl ℝ q3 q216)
                                                                                     have q218 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q24 q212 q20 q213 q217
                                                                                     have q219 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q220 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q219 q51
                                                                                     have q221 := RankCircuits.Cash.L.negD _ _ 4 q220 (RankCircuits.Cash.L.packD _ _ q218)
                                                                                     have q222 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q68) rfl
                                                                                     have q223 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q215) rfl
                                                                                     let q224 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q215
                                                                                     have q225 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q222 q223 (@RankCircuits.Cash.Proof.aj ℝ q3 q69 q224)
                                                                                     have q226 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q116 q225 q221
                                                                                     have q227 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q69 q224) RankCircuits.Cash.Proof.Kind.eq q226
                                                                                     have q228 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q68) rfl
                                                                                     have q229 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q215) rfl
                                                                                     let q230 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q68
                                                                                     have q231 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q228 q229 (@RankCircuits.Cash.Proof.aj ℝ q3 q230 q216)
                                                                                     have q232 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q211 (RankCircuits.Cash.Proof.heqMul _ _ _ q227 q231)
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q230 q216 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q216)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ q230 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q234 := RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps
                                                                                     let q235 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 q234)
                                                                                     let q236 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q235) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q237 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q234
                                                                                     let q238 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q237) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q239 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q238
                                                                                     let q240 := RankCircuits.Cash.Proof.node q126 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) q239)
                                                                                     have q241 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q237
                                                                                     have q242 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q235
                                                                                     have q243 := RankCircuits.Cash.Proof.preR e.s _ _ _ 10 (@RankCircuits.Cash.Proof.epsR ℝ q3 q234)
                                                                                     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q243 rfl
                                                                                     have q245 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q238 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q247 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q236
                                                                                     have q248 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q246 (@RankCircuits.Cash.Proof.azr ℝ q3 q247)
                                                                                     have q249 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q245 q248 (@RankCircuits.Cash.Proof.azl ℝ q3 q247)
                                                                                     have q250 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q241 q120 q242 q244 (@RankCircuits.Cash.Proof.ajs ℝ q3 q239 q126) q249
                                                                                     have q252 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q77 (@RankCircuits.Cash.Proof.azr ℝ q3 q237)
                                                                                     have q253 := And.right (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q254 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q252 (And.left (And.right (And.right q253)))
                                                                                     have q257 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q18) rfl
                                                                                     let q259 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                                                                                     have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q18) rfl
                                                                                     have q263 := fun (q261 : RankCircuits.Cash.L.D q159 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q161 1 1 _ (RankCircuits.Cash.L.packD _ _ q80)
                                                                                       (RankCircuits.Cash.L.packD _ _ q80) q261 rfl
                                                                                     have q265 := fun (q258 : RankCircuits.Cash.L.D q259 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q260 _ _ _ (RankCircuits.Cash.L.refute _ _ q263)
                                                                                       (RankCircuits.Cash.L.refute _ _ q263) q258 rfl
                                                                                     have q267 := fun (q256 : RankCircuits.Cash.L.D q117 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q257 _ 1 _ (RankCircuits.Cash.L.refute _ _ q265)
                                                                                       (RankCircuits.Cash.L.packD _ _ q80) q256 rfl
                                                                                     have q269 := fun (q255 : RankCircuits.Cash.L.D q119 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q121 _ _ _ (RankCircuits.Cash.L.refute _ _ q267)
                                                                                       (RankCircuits.Cash.L.refute _ _ q267) q255 rfl
                                                                                     have q271 := fun (q251 : RankCircuits.Cash.L.D q235 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q244 1 _ _ (RankCircuits.Cash.L.packD _ _ q254)
                                                                                       (RankCircuits.Cash.L.refute _ _ q269) q251 rfl
                                                                                     have q272 := @RankCircuits.Cash.L.weaken ℝ _ q235 1 3 rfl (RankCircuits.Cash.L.refute _ _ q271)
                                                                                     have q273 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q274 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q238 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q275 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q273 q274 q51
                                                                                     have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q129 q275 q51
                                                                                     have q278 := fun (q233 : RankCircuits.Cash.L.D q240 3) => RankCircuits.Cash.L.orClash _ _ _ _ q250 q272 (RankCircuits.Cash.L.negD _ _ _ q276 q233)
                                                                                     have q279 := @RankCircuits.Cash.L.unpackD ℝ q3 q240 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q278)
                                                                                     have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                                                                     have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) rfl
                                                                                     have q282 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q238) rfl
                                                                                     have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q281 q282 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q284 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q236
                                                                                     have q285 := @RankCircuits.Cash.Proof.aj ℝ q3 q142 (RankCircuits.Cash.Proof.node q284 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q238))
                                                                                     have q286 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q283 q285
                                                                                     let q287 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 20 RankCircuits.Cash.Proof.eps)
                                                                                     have q288 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q287
                                                                                     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 10 10 q18) rfl
                                                                                     have q290 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q125 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q292 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q287) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q293 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q292
                                                                                     have q294 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q291 (@RankCircuits.Cash.Proof.azl ℝ q3 q293)
                                                                                     have q295 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q120 q288 q289 q290 q294
                                                                                     have q296 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q292 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q297 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q291 q296 q51
                                                                                     have q298 := RankCircuits.Cash.L.negD _ _ 4 q297 (RankCircuits.Cash.L.packD _ _ q295)
                                                                                     have q299 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                                                                     have q300 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q292) rfl
                                                                                     have q301 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q299 q300 (@RankCircuits.Cash.Proof.aj ℝ _ q126 _)
                                                                                     have q302 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q116 q301 q298
                                                                                     have q303 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q126 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 1⟩ q292)) RankCircuits.Cash.Proof.Kind.eq q302
                                                                                     have q304 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q125) rfl
                                                                                     have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 3⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q292) rfl
                                                                                     have q306 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q304 q305 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q308 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q259) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q309 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                                                                     let q310 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q308)) q309
                                                                                     have q311 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q259
                                                                                     let q312 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q308
                                                                                     let q313 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                                                                     have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q308 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q316 := @RankCircuits.Cash.Proof.left1 ℝ _ q134 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q308) q312 RankCircuits.Cash.Proof.z q134 q315
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q134)
                                                                                     have q317 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q316 q314 (@RankCircuits.Cash.Proof.azr ℝ q3 q134)
                                                                                     have q318 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q311 q158 q118 q257 (@RankCircuits.Cash.Proof.aj ℝ q3 q312 q313) q317
                                                                                     have q319 := @RankCircuits.Cash.L.weaken ℝ _ q117 1 3 rfl (RankCircuits.Cash.L.refute _ _ q267)
                                                                                     have q321 := fun (q307 : RankCircuits.Cash.L.D q310 3) => RankCircuits.Cash.L.orClash _ _ _ _ q318 q319 q307
                                                                                     have q322 := @RankCircuits.Cash.L.unpackD ℝ q3 q310 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q321)
                                                                                     have q323 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                                                                     have q324 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q122) rfl
                                                                                     have q325 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q308) (@Eq.refl Bool true)
                                                                                     let q326 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q122
                                                                                     let q327 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q308
                                                                                     have q328 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q324 q325 (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q327)
                                                                                     let q329 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q162
                                                                                     have q330 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q326 q327) q329
                                                                                     have q331 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q328 q323 q330
                                                                                     let q332 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q292
                                                                                     let q333 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 3⟩ q125
                                                                                     let q334 := RankCircuits.Cash.Proof.node q332 q327
                                                                                     have q335 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q332 q327) (@RankCircuits.Cash.Proof.aj ℝ q3 q333 q334)
                                                                                     let q336 := RankCircuits.Cash.Proof.node q333 q334
                                                                                     have q337 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q335 (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q336)
                                                                                     have q338 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q326 q336) q329
                                                                                     have q339 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q337 q338
                                                                                     have q340 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q303 q306) (RankCircuits.Cash.Proof.heqMul _ _ _ q322 q331) q339
                                                                                     let q342 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 20 q234)
                                                                                     let q343 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q342) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q344 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q343
                                                                                     let q345 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q344 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q292)) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q238)
                                                                                     have q346 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q342
                                                                                     have q347 := RankCircuits.Cash.Proof.preR e.s _ _ _ 20 (@RankCircuits.Cash.Proof.epsR ℝ q3 q234)
                                                                                     have q348 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
                                                                                     have q349 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q292 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q350 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q349 (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                                                                                     have q351 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q246 (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                                                                                     have q352 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q241 q288 q346 q348 (@RankCircuits.Cash.Proof.ajs ℝ q3 q239 q293) q351
                                                                                     have q356 := fun (q354 : RankCircuits.Cash.L.D q287 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q289 _ _ _ (RankCircuits.Cash.L.refute _ _ q269)
                                                                                       (RankCircuits.Cash.L.refute _ _ q269) q354 rfl
                                                                                     have q358 := fun (q353 : RankCircuits.Cash.L.D q342 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q348 1 _ _ (RankCircuits.Cash.L.packD _ _ q254)
                                                                                       (RankCircuits.Cash.L.refute _ _ q356) q353 rfl
                                                                                     have q359 := @RankCircuits.Cash.L.weaken ℝ _ q342 1 3 rfl (RankCircuits.Cash.L.refute _ _ q358)
                                                                                     have q361 := fun (q341 : RankCircuits.Cash.L.D q345 3) => RankCircuits.Cash.L.orClash _ _ _ _ q352 q359 q341
                                                                                     have q362 := @RankCircuits.Cash.L.unpackD ℝ q3 q345 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q361)
                                                                                     have q363 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q238) rfl
                                                                                     have q364 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q343) (@Eq.refl Bool true)
                                                                                     have q365 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q292) rfl
                                                                                     let q366 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q343
                                                                                     let q367 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q292
                                                                                     have q368 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q364 q365 (@RankCircuits.Cash.Proof.aj ℝ q3 q366 q367)
                                                                                     let q369 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q238
                                                                                     have q370 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q366 q367) q369
                                                                                     have q371 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q368 q363 q370
                                                                                     have q372 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q292 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                                                                     have q373 := @RankCircuits.Cash.Proof.left0 ℝ _ q332 q327 q367 RankCircuits.Cash.Proof.z q327 q372 (@RankCircuits.Cash.Proof.azl ℝ q3 q327)
                                                                                     let q374 := RankCircuits.Cash.Proof.node q333 q327
                                                                                     have q375 := @RankCircuits.Cash.Proof.left1 ℝ _ q333 q334 q367 q327 q374 q373 (@RankCircuits.Cash.Proof.aj ℝ q3 q333 q327)
                                                                                     let q376 := RankCircuits.Cash.Proof.node q326 q366
                                                                                     have q377 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q366) q375 (@RankCircuits.Cash.Proof.aj ℝ q3 q376 q374)
                                                                                     have q378 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q376 q374) (RankCircuits.Cash.Proof.node q329 q369)
                                                                                     have q379 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q377 (@RankCircuits.Cash.Proof.aj ℝ q3 q329 q369) q378
                                                                                     have q380 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q340 (RankCircuits.Cash.Proof.heqMul _ _ _ q362 q371) q379
                                                                                     have q381 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q125 (⟨0, 1, 7⟩) (⟨1, 0, 3⟩) (⟨1, 0, 7⟩) rfl
                                                                                     let q382 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q125
                                                                                     have q383 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q381 (@RankCircuits.Cash.Proof.aj ℝ q3 q382 q327)
                                                                                     let q384 := RankCircuits.Cash.Proof.node q382 q327
                                                                                     have q385 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q383 (@RankCircuits.Cash.Proof.aj ℝ q3 q376 q384)
                                                                                     have q386 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q238 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                                                                     have q387 := @RankCircuits.Cash.Proof.left1 ℝ _ q284 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q238) q369 RankCircuits.Cash.Proof.z q284 q386
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q3 q284)
                                                                                     have q388 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q387 (@RankCircuits.Cash.Proof.aj ℝ q3 q329 q284)
                                                                                     have q389 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q376 q384) (RankCircuits.Cash.Proof.node q329 q284)
                                                                                     have q390 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q385 q388 q389
                                                                                     have q391 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q279 q286) q380 q390
                                                                                     let q392 := RankCircuits.Cash.Proof.node q230 q366
                                                                                     have q393 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q230 q366) (@RankCircuits.Cash.Proof.aj ℝ q3 q326 q392)
                                                                                     let q394 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q216
                                                                                     let q395 := RankCircuits.Cash.Proof.node q326 q392
                                                                                     let q396 := RankCircuits.Cash.Proof.node q394 q384
                                                                                     have q397 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q393 (@RankCircuits.Cash.Proof.aj ℝ q3 q394 q384) (@RankCircuits.Cash.Proof.aj ℝ q3 q395 q396)
                                                                                     have q398 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q329
                                                                                     let q399 := RankCircuits.Cash.Proof.node q329 (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q400 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q398 (@RankCircuits.Cash.Proof.aj ℝ q3 q399 q284)
                                                                                     have q401 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q395 q396) (RankCircuits.Cash.Proof.node q399 q284)
                                                                                     have q402 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q397 q400 q401
                                                                                     have q403 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q232 q391 q402
                                                                                     have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q122 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                                     have q405 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q68 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have q406 := @RankCircuits.Cash.Proof.right0 ℝ _ q230 q366 q152 RankCircuits.Cash.Proof.z q366 q405 (@RankCircuits.Cash.Proof.azl ℝ q3 q366)
                                                                                     have q407 := @RankCircuits.Cash.Proof.both ℝ _ q141 q152 q326 q392 RankCircuits.Cash.Proof.z q366 q366 q404 q406 (@RankCircuits.Cash.Proof.azl ℝ q3 q366)
                                                                                     have q408 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q366
                                                                                     have q409 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q407 q408
                                                                                     have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q411 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q410 (@RankCircuits.Cash.Proof.azl ℝ q3 q216)
                                                                                     have q412 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q125 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                                                                     let q413 := RankCircuits.Cash.Proof.node q327 q172
                                                                                     have q414 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q412 (@RankCircuits.Cash.Proof.ajs ℝ q3 q172 q327) (@RankCircuits.Cash.Proof.azl ℝ q3 q413)
                                                                                     have q415 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q411 q414 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q413)
                                                                                     let q416 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q366
                                                                                     let q417 := RankCircuits.Cash.Proof.node q216 q413
                                                                                     have q418 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q409 q415 (@RankCircuits.Cash.Proof.aj ℝ q3 q416 q417)
                                                                                     have q419 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q162 (⟨3, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q420 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 24670355908266, 17856⟩) (⟨0, 248776, 17856⟩) (⟨0, 24670356157042, 17856⟩) rfl
                                                                                     have q421 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q419 q420 (@RankCircuits.Cash.Proof.aj ℝ _ q313 _)
                                                                                     let q422 := RankCircuits.Cash.Proof.node q313 (RankCircuits.Cash.Proof.leaf ⟨0, 24670356157042, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q423 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q421 (@RankCircuits.Cash.Proof.aj ℝ q3 q422 q284)
                                                                                     have q424 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q416 q417) (RankCircuits.Cash.Proof.node q422 q284)
                                                                                     have q425 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q418 q423 q424
                                                                                     have q426 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q193 q403 q425
                                                                                     have q427 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q165 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q429 := @RankCircuits.Cash.Proof.left1 ℝ _ q312 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q165) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q165) RankCircuits.Cash.Proof.z q312 q428 (@RankCircuits.Cash.Proof.azr ℝ q3 q312)
                                                                                     have q430 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q160 q311 q260 q427 q429
                                                                                     have q431 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q430)
                                                                                     have q432 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q308) rfl
                                                                                     have q433 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                                                                                     let q434 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 3⟩ q308
                                                                                     have q435 := @RankCircuits.Cash.Proof.aj ℝ q3 q434 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q165)
                                                                                     have q436 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q432 q433 q435
                                                                                     let q438 := RankCircuits.Cash.Proof.node q216 (RankCircuits.Cash.Proof.node q313 q98)
                                                                                     have q439 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q440 := @RankCircuits.Cash.Proof.left0 ℝ _ q309 q8 q313 RankCircuits.Cash.Proof.z q8 q314 (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     let q441 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215
                                                                                     let q442 := RankCircuits.Cash.Proof.node q309 q8
                                                                                     have q443 := @RankCircuits.Cash.Proof.both ℝ _ q441 q442 q216 q313 RankCircuits.Cash.Proof.z q8 q8 q439 q440 (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     have q444 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q212 q158 q9 q15 (@RankCircuits.Cash.Proof.aj ℝ q3 q216 q313) q443
                                                                                     have q445 := @RankCircuits.Cash.L.weaken ℝ _ q6 1 3 rfl (RankCircuits.Cash.L.refute _ _ q82)
                                                                                     have q446 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q447 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q448 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q446 q447 q51
                                                                                     have q449 := @RankCircuits.Cash.Proof.both ℝ _ q216
                                                                                       (RankCircuits.Cash.Proof.node q313 q98) q441 q442 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q448 q51
                                                                                     have q451 := fun (q437 : RankCircuits.Cash.L.D q438 3) => RankCircuits.Cash.L.orClash _ _ _ _ q444 q445 (RankCircuits.Cash.L.negD _ _ _ q449 q437)
                                                                                     have q452 := @RankCircuits.Cash.L.unpackD ℝ q3 q438 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q451)
                                                                                     have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q215) rfl
                                                                                     have q454 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q162) rfl
                                                                                     have q455 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q7) rfl
                                                                                     have q456 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q454 q455 (@RankCircuits.Cash.Proof.aj ℝ q3 q309 q8)
                                                                                     have q457 := @RankCircuits.Cash.Proof.mulL ℝ _ q216 (RankCircuits.Cash.Proof.node q313 q98) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q441 q442 (RankCircuits.Cash.Proof.node q441 q442) q453 q456 (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q442)
                                                                                     have q458 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q431 q436) (RankCircuits.Cash.Proof.heqMul _ _ _ q452 q457)
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q441 q442 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q441) (@RankCircuits.Cash.Proof.aj ℝ _ _ q442))
                                                                                     have q459 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q460 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                     have q461 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q462 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q460 q461
                                                                                     have q463 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q29 q462)
                                                                                     have q464 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q465 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q460 q464 q51
                                                                                     have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q18 rfl
                                                                                     have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q106 rfl
                                                                                     have q468 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q466 q467 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q469 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q459 q468 (RankCircuits.Cash.L.negD _ _ 1 q465 q463)
                                                                                     have q470 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q471 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q58 q470 q51
                                                                                     have q472 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q471 q469)
                                                                                     have q473 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) q18 rfl
                                                                                     have q474 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨24670356157042, 0, 17856⟩) q106 rfl
                                                                                     have q475 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q473 q474 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q476 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q472 q111 q475
                                                                                     have q477 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q458 q476
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q442 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ q442 _)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q479 := RankCircuits.Cash.Proof.pre e.s 12 q234
                                                                                     let q480 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q479
                                                                                     let q481 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q480) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q482 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q481
                                                                                     let q483 := RankCircuits.Cash.Proof.node q166 (RankCircuits.Cash.Proof.node q247 q482)
                                                                                     have q484 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q480
                                                                                     have q485 := RankCircuits.Cash.Proof.preB e.s _ _ _ 2 10 (@RankCircuits.Cash.Proof.epsL ℝ q3 q234)
                                                                                     have q486 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q485 rfl
                                                                                     have q487 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q488 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q481)
                                                                                     have q489 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q273 q488
                                                                                     have q490 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q487 q489 q488
                                                                                     have q491 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q160 q242 q484 q486 (@RankCircuits.Cash.Proof.aj ℝ q3 q166 q247) q490
                                                                                     have q494 := fun (q492 : RankCircuits.Cash.L.D q480 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q486 _ _ _ (RankCircuits.Cash.L.refute _ _ q263)
                                                                                       (RankCircuits.Cash.L.refute _ _ q271) q492 rfl
                                                                                     have q495 := @RankCircuits.Cash.L.weaken ℝ _ q480 1 3 rfl (RankCircuits.Cash.L.refute _ _ q494)
                                                                                     have q496 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q497 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q498 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q481 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q499 := @RankCircuits.Cash.Proof.both ℝ _ q247 q482 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q236) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q481) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q497 q498 q51
                                                                                     have q500 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q496 q499 q51
                                                                                     have q502 := fun (q478 : RankCircuits.Cash.L.D q483 3) => RankCircuits.Cash.L.orClash _ _ _ _ q491 q495 (RankCircuits.Cash.L.negD _ _ _ q500 q478)
                                                                                     have q503 := @RankCircuits.Cash.L.unpackD ℝ q3 q483 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q502)
                                                                                     have q504 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                                                                                     have q505 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q236) rfl
                                                                                     have q506 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q481) (@Eq.refl Bool true)
                                                                                     let q507 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q236
                                                                                     let q508 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q481
                                                                                     have q509 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q505 q506 (@RankCircuits.Cash.Proof.aj ℝ q3 q507 q508)
                                                                                     have q510 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q165) (RankCircuits.Cash.Proof.node q507 q508)
                                                                                     have q511 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q504 q509 q510
                                                                                     let q513 := RankCircuits.Cash.Proof.node q344 q482
                                                                                     have q514 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                                                                                     have q515 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q514 q161
                                                                                     have q516 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q515 q260
                                                                                     have q517 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q516 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q257
                                                                                     have q518 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q517 q121
                                                                                     have q519 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q518 q289
                                                                                     have q520 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q519 q348
                                                                                     have q521 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q518 q244
                                                                                     have q522 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q515 q521 q486
                                                                                     have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q479 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q524 := @RankCircuits.Cash.Proof.aj ℝ q3 q342 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q479)
                                                                                     have q525 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q520 (RankCircuits.Cash.Proof.normNeg _ _ _ q522 q523) q524
                                                                                     have q527 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q479 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q528 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q527 (@RankCircuits.Cash.Proof.azr ℝ q3 q342)
                                                                                     have q529 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q498 (@RankCircuits.Cash.Proof.azr ℝ q3 q344)
                                                                                     have q533 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 7⟩) rfl
                                                                                     have q534 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q343) rfl
                                                                                     have q535 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q481) rfl
                                                                                     let q536 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q343
                                                                                     have q537 := @RankCircuits.Cash.Proof.aj ℝ q3 q536 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 7⟩ q481)
                                                                                     have q538 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q534 q535 q537
                                                                                     have q541 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q536
                                                                                     have q542 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q165 (⟨1, 0, 1⟩) (⟨0, 1, 7⟩) (⟨3, 0, 7⟩) rfl
                                                                                     let q543 := RankCircuits.Cash.Proof.leaf ⟨3, 0, 7⟩ q165
                                                                                     have q544 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q542 (@RankCircuits.Cash.Proof.aj ℝ q3 q434 q543)
                                                                                     let q545 := RankCircuits.Cash.Proof.node q434 q543
                                                                                     have q546 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q544 (@RankCircuits.Cash.Proof.aj ℝ q3 q441 q545)
                                                                                     let q547 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q536
                                                                                     let q548 := RankCircuits.Cash.Proof.node q441 q545
                                                                                     have q549 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q541 q546 (@RankCircuits.Cash.Proof.aj ℝ q3 q547 q548)
                                                                                     let q550 := RankCircuits.Cash.Proof.node q442 (RankCircuits.Cash.Proof.leaf ⟨24670356157042, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q551 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q547 q548) (RankCircuits.Cash.Proof.node q550 q507)
                                                                                     have q552 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q549 (@RankCircuits.Cash.Proof.aj ℝ q3 q550 q507) q551
                                                                                     have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q308 (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
                                                                                     have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 3, 7⟩) (⟨3, 0, 7⟩) rfl
                                                                                     have q556 := @RankCircuits.Cash.Proof.both ℝ _ q327 q172 q434 q543 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q554 q555 q51
                                                                                     have q557 := @RankCircuits.Cash.Proof.both ℝ _ q216 q413 q441 q545 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q219 q556 q51
                                                                                     have q558 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 446424999999⟩)
                                                                                       (⟨0, 427504694996232486039, 446424999999⟩) rfl
                                                                                     have q559 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q343 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                                                                                     have q560 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨427504694996232486039, 0, 446424999999⟩ RankCircuits.Cash.Proof.eps) q366
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 427504694996232486039, 446424999999⟩ RankCircuits.Cash.Proof.eps) q536 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q558 q559 q51
                                                                                     have q561 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q560 q557 q51
                                                                                     have q562 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q236 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                                                                                     have q563 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q446 (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 24670356157042, 17856⟩) (⟨24670356157042, 0, 17856⟩) rfl
                                                                                     have q565 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q563 q564 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q565 q562 (@RankCircuits.Cash.Proof.azr ℝ q3 q8)
                                                                                     have q567 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q416 q417) (RankCircuits.Cash.Proof.node q422 q284)
                                                                                       (RankCircuits.Cash.Proof.node q547 q548) (RankCircuits.Cash.Proof.node q550 q507) RankCircuits.Cash.Proof.z q8 q8 q561 q566
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ q3 q8)
                                                                                     have q570 := fun (q1 : (¬Env.delta e ≤ e.s ^ 2 * (e.eps * e.s ^ 10) :)) =>
                                                                                       have q526 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q525 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                                                       have q531 := (fun (q512 : RankCircuits.Cash.L.D q513 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q346 q484 q528 q529 _ _ 1 _
                                                                                       (@RankCircuits.Cash.L.topD ℝ q3 q342) (RankCircuits.Cash.L.refute _ _ q494) (RankCircuits.Cash.L.packD _ _ q526) q512 (@Eq.refl Bool true) :);
                                                                                       have q532 := (@RankCircuits.Cash.L.unpackD ℝ q3 q513 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q531) :);
                                                                                       have q539 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q532 q533 q538 :);
                                                                                       have q540 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q503 q511) q539
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ _ q536 _ _ q507 _ (@RankCircuits.Cash.Proof.ajs ℝ _ _ q536) (@RankCircuits.Cash.Proof.left1 ℝ _ q507 q508 _ _ q507
                                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q481 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q507)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q507)) :);
                                                                                       have q553 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q477 q540 q552 :);
                                                                                       have q568 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q426 q553 q567 :);
                                                                                       have q569 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q99 q568 q447 :); (RankCircuits.Cash.Proof.hfalse q569 :)
                                                                                     exact Classical.byContradiction q570)
                                                                                  | (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 := e.s ^ 2
                                                                                     let q3 := e.s ^ 100
                                                                                     let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                     let q6 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                                                                                     let q7 := RankCircuits.Cash.Proof.pre e.s 1 q6
                                                                                     let q8 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                                                     let q9 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q8) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q10 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                                                     have q11 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q8
                                                                                     have q12 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                                                                                     have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q14 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q13 (@RankCircuits.Cash.Proof.azl ℝ q5 q8)
                                                                                     have q16 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q5 q6)
                                                                                     have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                                                     let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                                                     have q20 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                                                                     have q21 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q20
                                                                                     have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q21 rfl
                                                                                     let q24 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q25 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                                                                     have q26 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q25
                                                                                     have q27 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q28 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨8, 0, 0⟩) rfl
                                                                                     have q29 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨125, 0, 0⟩) rfl
                                                                                     have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨125, 0, 0⟩) (⟨1000, 0, 0⟩) q20 rfl
                                                                                     have q31 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q32 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                                                                     have q33 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                                                                     have q34 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q20 rfl
                                                                                     have q35 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q36 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.L.linkAtom ℝ _ _ _)
                                                                                       (@RankCircuits.Cash.L.linkAtom ℝ _ _ _) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl) (@RankCircuits.Cash.Proof.hpos ℝ _ _ rfl)
                                                                                       (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q20 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q31 q32 q33 q34 q35
                                                                                     have q37 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q38 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q36 q27 q28 q29 q30 q37
                                                                                     have q39 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                                                                                     have q40 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q25 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q25 q39 (@RankCircuits.Cash.Proof.azl ℝ q5 q25)
                                                                                     have q41 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1000, 0, 0⟩) rfl
                                                                                     have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q20 rfl
                                                                                     have q43 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                                                                     have q44 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q41 q42 (RankCircuits.Cash.L.packD _ _ q43)
                                                                                     have q45 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 999⟩) rfl
                                                                                     have q46 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Nat.cast e.d)
                                                                                     have q47 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                                                                                     have q48 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 1000) q47
                                                                                     have q49 := @RankCircuits.Cash.Proof.ajs ℝ q5 q25 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q50 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q46 q48 q49
                                                                                     have q51 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q50 (And.left (Env.Valid.scales v))
                                                                                     have q52 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q53 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                                                                     have q54 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q39 q52 q53
                                                                                     have q55 := RankCircuits.Cash.L.negD _ _ 5 q54 (RankCircuits.Cash.L.packD _ _ q51)
                                                                                     have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q20 rfl
                                                                                     have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q24) rfl
                                                                                     have q58 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q59 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q45 q58 q55
                                                                                     have q60 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                                                                                     have q62 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q61 q53
                                                                                     have q63 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q20 rfl
                                                                                     have q64 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q24) rfl
                                                                                     have q65 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q25
                                                                                     have q66 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q63 q64 q65
                                                                                     have q67 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q41 q66 (RankCircuits.Cash.L.negD _ _ _ q62 q59)
                                                                                     have q68 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl
                                                                                     have q69 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q69 rfl
                                                                                     have q71 := @RankCircuits.Cash.Proof.epsR ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q72 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) q71 rfl
                                                                                     have q73 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q70 q72 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q74 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q25) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q74) (@Eq.refl Bool true)
                                                                                     let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                                                     have q77 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q76
                                                                                     have q78 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q73 q75 q77
                                                                                     have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                                                                                     have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q81 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) rfl
                                                                                     have q82 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q81 q53
                                                                                     have q83 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q79 q53
                                                                                     let q84 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q74)
                                                                                     have q85 := RankCircuits.Cash.L.negD _ _ _ q83 (@RankCircuits.Cash.L.topD ℝ q5 q84)
                                                                                     have q86 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q68 q78 q85
                                                                                     have q88 := fun (q23 : RankCircuits.Cash.L.D q25 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q26 q38 q40
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                                                       (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q23 q44 q67 q86 rfl
                                                                                     have q90 := fun (q18 : RankCircuits.Cash.L.D q19 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _ (RankCircuits.Cash.L.refute _ _ q88)
                                                                                       (RankCircuits.Cash.L.refute _ _ q88) q18 rfl
                                                                                     have q91 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q53
                                                                                     let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q93 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q91 (@RankCircuits.Cash.Proof.azr ℝ q5 q92)
                                                                                     have q94 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q93 (And.left (And.right (Env.Valid.scales v)))
                                                                                     have q96 := fun (q15 : RankCircuits.Cash.L.D q8 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ 1 _ (RankCircuits.Cash.L.refute _ _ q90)
                                                                                       (RankCircuits.Cash.L.packD _ _ q94) q15 rfl
                                                                                     have q97 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q98 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q46) q22
                                                                                     have q99 := @RankCircuits.Cash.Proof.normMul ℝ _ ((Nat.cast e.d ^ 2 : ℝ) :) e.s q19 q92 q8 q98 (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q17
                                                                                     have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q101 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q8 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q99 q100
                                                                                     have q102 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q101 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q103 := And.left (And.right (And.right (Env.Valid.scales v)))
                                                                                     have q104 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q102 q103
                                                                                     have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q106 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q7) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q8 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q60 q105 q53
                                                                                     have q107 := RankCircuits.Cash.L.negD _ _ 5 q106 (RankCircuits.Cash.L.packD _ _ q104)
                                                                                     have q109 := fun (q4 : RankCircuits.Cash.L.D q10 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q11 q12 q14
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ q5 q10) _ _ 6 _ (RankCircuits.Cash.L.refute _ _ q96) q97 q107 q4 rfl
                                                                                     have q110 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q111 := RankCircuits.Cash.L.negD _ _ _ q110 (RankCircuits.Cash.L.refute _ _ q109)
                                                                                     let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                                                     have q113 := @RankCircuits.Cash.L.unpackD ℝ q5 q112 RankCircuits.Cash.Proof.Kind.ge q111
                                                                                     have q114 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                                                                     have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q116 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                                                                                     have q117 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q115 q116
                                                                                     have q118 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Upper _ _ q31 q117)
                                                                                     have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q20 rfl
                                                                                     have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q69 rfl
                                                                                     have q121 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q119 q120 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q122 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q114 q121 q118
                                                                                     have q123 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q122
                                                                                     have q124 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨427504694996232486039, 0, 446424999999⟩) rfl
                                                                                     have q125 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨427504694996232486039, 0, 446424999999⟩) q20 rfl
                                                                                     have q126 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 24670355801124, 17856⟩) q69 rfl
                                                                                     have q127 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q125 q126 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q128 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q123 q124 q127
                                                                                     have q129 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q130 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                                                     have q131 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q132 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q130 q131
                                                                                     have q133 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q31 q132)
                                                                                     have q134 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q130 q80 q53
                                                                                     have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q20 rfl
                                                                                     have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q69 rfl
                                                                                     have q137 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q135 q136 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q138 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q129 q137 (RankCircuits.Cash.L.negD _ _ 1 q134 q133)
                                                                                     have q139 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                                                     have q140 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q60 q139 q53
                                                                                     have q141 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q140 q138)
                                                                                     have q142 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨0, 427504694996232486039, 446424999999⟩) q20 rfl
                                                                                     have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨427504694996232486039, 0, 446424999999⟩) (⟨24670356157042, 0, 17856⟩) q69 rfl
                                                                                     have q144 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q145 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q141 q124 q144
                                                                                     let q146 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 12 RankCircuits.Cash.Proof.eps)
                                                                                     have q147 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q146
                                                                                     let q148 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 24 RankCircuits.Cash.Proof.eps)
                                                                                     have q149 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q148
                                                                                     have q150 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 12 12 q20) rfl
                                                                                     let q151 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q146) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q152 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q151 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q153 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q151 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q154 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q148) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q154
                                                                                     have q156 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q153 (@RankCircuits.Cash.Proof.azr ℝ q5 q155)
                                                                                     have q157 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q147 q149 q150 q152 q156
                                                                                     have q158 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q157)
                                                                                     have q159 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 48⟩) (⟨0, 2, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q154) (@Eq.refl Bool true)
                                                                                     have q160 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 48⟩) (⟨4, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q151) (@Eq.refl Bool true)
                                                                                     let q161 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 48⟩ q154
                                                                                     have q162 := @RankCircuits.Cash.Proof.aj ℝ q5 q161 (RankCircuits.Cash.Proof.leaf ⟨4, 0, 48⟩ q151)
                                                                                     have q163 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q159 q160 q162
                                                                                     let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
                                                                                     have q165 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q164
                                                                                     have q166 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 6 q20) rfl
                                                                                     let q167 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q164) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q168 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q167 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q167 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q170 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q151)
                                                                                     have q171 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q169 q170
                                                                                     have q172 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q165 q147 q166 q168 q171
                                                                                     have q173 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q172)
                                                                                     have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 48⟩) (⟨0, 4, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q151) rfl
                                                                                     have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 4, 48⟩) (⟨8, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) (@Eq.refl Bool true)
                                                                                     let q176 := RankCircuits.Cash.Proof.leaf ⟨8, 0, 48⟩ q167
                                                                                     have q177 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 4, 48⟩ q151) q176
                                                                                     have q178 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q174 q175 q177
                                                                                     have q179 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q158 q163) (RankCircuits.Cash.Proof.heqMul _ _ _ q173 q178)
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ _ q176 _ q161 _ (@RankCircuits.Cash.Proof.left1 ℝ _ q161 _ _ _ q161 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q151 _ _
                                                                                       (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q161)) (@RankCircuits.Cash.Proof.aj ℝ _ q161 q176))
                                                                                     have q180 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q145 q179
                                                                                       (@RankCircuits.Cash.Proof.right0 ℝ _ q161 q176 _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ q161 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q161)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q176))
                                                                                     have q181 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨427504694996232486039, 0, 446424999999⟩)
                                                                                       (⟨0, 427504694996232486039, 446424999999⟩) rfl
                                                                                     have q182 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 24670355801124, 17856⟩) (⟨24670356157042, 0, 17856⟩) (⟨355918, 0, 17856⟩) rfl
                                                                                     have q183 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨355918, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q161
                                                                                     have q184 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q182 q183
                                                                                     let q185 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨355918, 0, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q161
                                                                                     have q186 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q181 q184 (@RankCircuits.Cash.Proof.azl ℝ q5 q185)
                                                                                     have q187 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q186 (@RankCircuits.Cash.Proof.aj ℝ q5 q185 q176)
                                                                                     have q188 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q128 q180 q187
                                                                                     have q189 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q3))
                                                                                     have q190 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
                                                                                     let q191 := RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q192 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q191 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q193 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3⁻¹)
                                                                                     let q194 := RankCircuits.Cash.Proof.pre (Real.log q3⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q194 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     let q196 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q194
                                                                                     have q197 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q191) q196
                                                                                     have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q190 q192)
                                                                                       (RankCircuits.Cash.Proof.normNeg _ _ _ q193 q195) q197
                                                                                     have q199 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q198 q189
                                                                                     have q200 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q201 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q194 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q202 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q191
                                                                                     let q203 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q194
                                                                                     have q204 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q191) q196 q202 q203 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q200 q201 q53
                                                                                     have q205 := RankCircuits.Cash.L.negD _ _ 4 q204 (RankCircuits.Cash.L.packD _ _ q199)
                                                                                     have q206 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q202 q203) RankCircuits.Cash.Proof.Kind.eq q205
                                                                                     have q207 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 97⟩) (⟨1, 0, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q191) (@Eq.refl Bool true)
                                                                                     have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 97⟩) (⟨1, 0, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q194) rfl
                                                                                     let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 97⟩ q191
                                                                                     let q210 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 97⟩ q194
                                                                                     have q211 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@RankCircuits.Cash.Proof.aj ℝ q5 q209 q210)
                                                                                     have q212 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q19
                                                                                     have q213 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q214 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q215 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q19) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q216 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q215
                                                                                     have q217 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q214 (@RankCircuits.Cash.Proof.azr ℝ q5 q216)
                                                                                     have q218 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q26 q212 q22 q213 q217
                                                                                     have q219 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q218)
                                                                                     have q220 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 1⟩) rfl
                                                                                     let q221 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 25 RankCircuits.Cash.Proof.eps)
                                                                                     have q222 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q221
                                                                                     let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps)
                                                                                     have q224 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q223
                                                                                     have q225 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 25 25 q20) rfl
                                                                                     let q226 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q221) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q227 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     let q229 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q230 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229)
                                                                                     have q231 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q228 q230
                                                                                     have q232 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q222 q224 q225 q227 q231
                                                                                     have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q234 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q226) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q229)
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q226) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q229) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q228 q233 q53
                                                                                     have q235 := RankCircuits.Cash.L.negD _ _ 4 q234 (RankCircuits.Cash.L.packD _ _ q232)
                                                                                     have q236 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q226) rfl
                                                                                     have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q229) (@Eq.refl Bool true)
                                                                                     let q238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q226
                                                                                     let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q229
                                                                                     have q240 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q236 q237 (@RankCircuits.Cash.Proof.aj ℝ q5 q238 q239)
                                                                                     have q241 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q220 q240 q235
                                                                                     have q242 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q238 q239) RankCircuits.Cash.Proof.Kind.eq q241
                                                                                     have q243 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 48⟩) (⟨2, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q226) rfl
                                                                                     have q244 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 48⟩) (⟨0, 1, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q229) rfl
                                                                                     let q245 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 48⟩ q226
                                                                                     let q246 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 48⟩ q229
                                                                                     have q247 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q243 q244 (@RankCircuits.Cash.Proof.aj ℝ q5 q245 q246)
                                                                                     have q248 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ q219 (RankCircuits.Cash.Proof.heqMul _ _ _ q242 q247)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q216 _ q245 q246 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q216 q245) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q246)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     have q249 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.eq _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q206 q211) q248
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q209 q210 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q209 _) (@RankCircuits.Cash.Proof.right1 ℝ _ q246 _ q210 _ _
                                                                                       (@RankCircuits.Cash.Proof.ajs ℝ _ q210 _) (@RankCircuits.Cash.Proof.aj ℝ _ q246 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q251 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                                                                                     let q252 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q251
                                                                                     let q253 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q216 q112) q252
                                                                                     have q254 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q92
                                                                                     have q255 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q256 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q257 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q215
                                                                                     have q258 := @RankCircuits.Cash.Proof.left0 ℝ _ q257 q10 q216 RankCircuits.Cash.Proof.z q10 q256 (@RankCircuits.Cash.Proof.azl ℝ q5 q10)
                                                                                     have q259 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q258 q255 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                                                                     have q260 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q212 q254 q11 q17 (@RankCircuits.Cash.Proof.aj ℝ q5 q216 q252) q259
                                                                                     have q261 := @RankCircuits.Cash.L.weaken ℝ _ q8 1 3 rfl (RankCircuits.Cash.L.refute _ _ q96)
                                                                                     have q262 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q263 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q264 := @RankCircuits.Cash.Proof.both ℝ _ q216 q112 q257 q10 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q262 q263 q53
                                                                                     have q265 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     let q266 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q251
                                                                                     have q267 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q216 q112) q252
                                                                                       (RankCircuits.Cash.Proof.node q257 q10) q266 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q264 q265 q53
                                                                                     have q269 := fun (q250 : RankCircuits.Cash.L.D q253 3) => RankCircuits.Cash.L.orClash _ _ _ _ q260 q261 (RankCircuits.Cash.L.negD _ _ _ q267 q250)
                                                                                     have q270 := @RankCircuits.Cash.L.unpackD ℝ q5 q253 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q269)
                                                                                     have q271 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) (@Eq.refl Bool true)
                                                                                     have q272 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q215) (@Eq.refl Bool true)
                                                                                     have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q9) rfl
                                                                                     have q274 := @RankCircuits.Cash.Proof.mulL ℝ _ q216 q112 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q257 q10
                                                                                       (RankCircuits.Cash.Proof.node q257 q10) q272 q273 (@RankCircuits.Cash.Proof.aj ℝ q5 q257 q10)
                                                                                     have q275 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q257 q10) q266
                                                                                     have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q271 q275
                                                                                     have q277 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 248775⟩) rfl
                                                                                     have q278 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q279 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q278 rfl
                                                                                     have q280 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q280 rfl
                                                                                     have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                                                                     have q283 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q284 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q282 q283
                                                                                     have q285 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q31 q27 q33 q29 q279 q281 q284 (@Eq.refl Bool true)
                                                                                     have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨35714, 0, 0⟩) (⟨0, 35714, 0⟩) rfl
                                                                                     have q287 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q282 q286 q53
                                                                                     have q288 := RankCircuits.Cash.L.negD _ _ 1 q287 (RankCircuits.Cash.L.packD _ _ q285)
                                                                                     have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q69 rfl
                                                                                     have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 35714, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 124387⟩) q71 rfl
                                                                                     have q291 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q290 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q292 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q277 q291 q288
                                                                                     have q293 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 17857, 124387⟩) (⟨17857, 0, 124387⟩) rfl
                                                                                     have q294 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q80 q293 q53
                                                                                     have q295 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.negD _ _ _ q294 q292)
                                                                                     have q296 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨248776, 0, 17856⟩) rfl
                                                                                     have q297 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨248776, 0, 17856⟩) (⟨0, 248776, 17856⟩) q69 rfl
                                                                                     have q298 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 124387⟩) (⟨248776, 0, 17856⟩) (⟨2, 0, 0⟩) q71 rfl
                                                                                     have q299 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q297 q298 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q300 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q295 q296 q299
                                                                                     have q301 := @RankCircuits.Cash.Proof.aj ℝ q5 q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     let q302 := RankCircuits.Cash.Proof.node q10 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q303 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q301 (@RankCircuits.Cash.Proof.aj ℝ q5 q257 q302)
                                                                                     let q304 := RankCircuits.Cash.Proof.node q257 q302
                                                                                     have q305 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304
                                                                                     have q306 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q303 q305
                                                                                     have q307 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q304) q266
                                                                                     have q308 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q306 q307
                                                                                     have q309 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q270 q276) q300 q308
                                                                                     let q310 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
                                                                                     have q311 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q310
                                                                                     have q312 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q20) rfl
                                                                                     let q313 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q310) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q314 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q313 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q315 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q313 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q316 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q167)
                                                                                     have q317 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q315 q316
                                                                                     have q318 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q311 q165 q312 q314 q317
                                                                                     have q319 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q318)
                                                                                     have q320 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 48⟩) (⟨0, 8, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q167) rfl
                                                                                     have q321 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 8, 48⟩) (⟨16, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q313) (@Eq.refl Bool true)
                                                                                     let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 8, 48⟩ q167
                                                                                     let q323 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 48⟩ q313
                                                                                     have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q320 q321 (@RankCircuits.Cash.Proof.aj ℝ q5 q322 q323)
                                                                                     have q325 := And.right (And.right (RankCircuits.Cash.L.Rules.inv q2))
                                                                                     have q326 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2)
                                                                                     let q327 := RankCircuits.Cash.Proof.pre (Real.log q2) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q328 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q327 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q329 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q2⁻¹)
                                                                                     let q330 := RankCircuits.Cash.Proof.pre (Real.log q2⁻¹) 1 RankCircuits.Cash.Proof.eps
                                                                                     have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q330 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q332 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q327) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q330)
                                                                                     have q333 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (RankCircuits.Cash.Proof.normNeg _ _ _ q326 q328)
                                                                                       (RankCircuits.Cash.Proof.normNeg _ _ _ q329 q331) q332
                                                                                     have q334 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q333 q325
                                                                                     have q335 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q327 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q330 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q337 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q327
                                                                                     let q338 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q330
                                                                                     have q339 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q327) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q330) q337 q338 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q335 q336 q53
                                                                                     have q340 := RankCircuits.Cash.L.negD _ _ 4 q339 (RankCircuits.Cash.L.packD _ _ q334)
                                                                                     have q341 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node q337 q338) RankCircuits.Cash.Proof.Kind.eq q340
                                                                                     have q342 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 97⟩) (⟨0, 1, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q327) (@Eq.refl Bool true)
                                                                                     have q343 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 97⟩) (⟨0, 1, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q330) (@Eq.refl Bool true)
                                                                                     let q344 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 97⟩ q327
                                                                                     let q345 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 97⟩ q330
                                                                                     have q346 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q342 q343 (@RankCircuits.Cash.Proof.aj ℝ q5 q344 q345)
                                                                                     have q347 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q319 q324) (RankCircuits.Cash.Proof.heqMul _ _ _ q341 q346)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ q322 q323 q344 q345 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q322 q344) (@RankCircuits.Cash.Proof.ajs ℝ _ q323 q345)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q348 := RankCircuits.Cash.Proof.node q322 q344
                                                                                     let q349 := RankCircuits.Cash.Proof.node q302 q348
                                                                                     have q350 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q302 q348) (@RankCircuits.Cash.Proof.aj ℝ q5 q257 q349)
                                                                                     let q351 := RankCircuits.Cash.Proof.node q257 q349
                                                                                     have q352 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q351
                                                                                     have q353 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q350 q352
                                                                                     let q354 := RankCircuits.Cash.Proof.node q266 q323
                                                                                     have q355 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q266 q323) (@RankCircuits.Cash.Proof.aj ℝ q5 q345 q354)
                                                                                     have q356 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q351)
                                                                                       (RankCircuits.Cash.Proof.node q345 q354)
                                                                                     have q357 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q353 q355 q356
                                                                                     have q358 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q309 q347 q357
                                                                                     have q359 := @RankCircuits.Cash.Proof.left0 ℝ _ q216 q245 q257 RankCircuits.Cash.Proof.z q245 q262 (@RankCircuits.Cash.Proof.azl ℝ q5 q245)
                                                                                     let q360 := RankCircuits.Cash.Proof.node q209 q245
                                                                                     have q361 := @RankCircuits.Cash.Proof.left1 ℝ _ q209 (RankCircuits.Cash.Proof.node q216 q245) q257 q245 q360 q359
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q5 q209 q245)
                                                                                     have q362 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q361 (@RankCircuits.Cash.Proof.aj ℝ q5 q360 q349)
                                                                                     let q363 := RankCircuits.Cash.Proof.node q360 q349
                                                                                     have q364 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q363
                                                                                     have q365 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q362 q364
                                                                                     let q366 := RankCircuits.Cash.Proof.node q345 q246
                                                                                     let q367 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q74) q210
                                                                                     have q368 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q246 q345) (@RankCircuits.Cash.Proof.aj ℝ q5 q366 q367)
                                                                                     let q369 := RankCircuits.Cash.Proof.node q366 q367
                                                                                     have q370 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q368 (@RankCircuits.Cash.Proof.aj ℝ q5 q369 q354)
                                                                                     let q371 := RankCircuits.Cash.Proof.node q369 q354
                                                                                     have q372 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 248776, 17856⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q363) q371
                                                                                     have q373 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q365 q370 q372
                                                                                     have q374 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.gt _ _ _ q249 q358 q373
                                                                                     have q375 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q167 (⟨8, 0, 48⟩) (⟨0, 8, 48⟩) rfl
                                                                                     have q376 := @RankCircuits.Cash.Proof.right0 ℝ _ q322 q344 q176 RankCircuits.Cash.Proof.z q344 q375 (@RankCircuits.Cash.Proof.azl ℝ q5 q344)
                                                                                     let q377 := RankCircuits.Cash.Proof.node q302 q344
                                                                                     have q378 := @RankCircuits.Cash.Proof.right1 ℝ _ q302 q348 q176 q344 q377 q376 (@RankCircuits.Cash.Proof.aj ℝ q5 q302 q344)
                                                                                     have q379 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q378 (@RankCircuits.Cash.Proof.aj ℝ q5 q360 q377)
                                                                                     have q380 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨355918, 0, 17856⟩) (⟨0, 248776, 17856⟩) (⟨6, 0, 0⟩) rfl
                                                                                     have q381 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q161
                                                                                     have q382 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q380 q381
                                                                                     let q383 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q161
                                                                                     let q384 := RankCircuits.Cash.Proof.node q360 q377
                                                                                     have q385 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q382 q379 (@RankCircuits.Cash.Proof.aj ℝ q5 q383 q384)
                                                                                     have q386 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q383 q384) q371
                                                                                     have q387 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q385 q386
                                                                                     have q388 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q188 q374 q387
                                                                                     let q390 := RankCircuits.Cash.Proof.node q338 q196
                                                                                     have q391 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s)
                                                                                     have q392 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q20) rfl
                                                                                     have q393 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q391 q392
                                                                                     let q394 := q2⁻¹
                                                                                     have q395 := RankCircuits.Cash.Proof.invOther _ _ _ _ q393 q393 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q394)
                                                                                     have q396 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q20) rfl
                                                                                     have q397 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q393 (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q396
                                                                                     have q398 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q397 q312
                                                                                     have q399 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q398 q166
                                                                                     have q400 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q399 q150
                                                                                     have q401 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 24 1 q20) rfl
                                                                                     have q402 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q400 (@RankCircuits.Cash.Proof.normAtom ℝ q5 e.s) q401
                                                                                     have q403 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q402 q225
                                                                                     have q404 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 50 50 q20) rfl
                                                                                     have q405 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q403 q404
                                                                                     let q406 := q3⁻¹
                                                                                     have q407 := RankCircuits.Cash.Proof.invOther _ _ _ _ q405 q405 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q406)
                                                                                     have q408 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q201 (@RankCircuits.Cash.Proof.azr ℝ q5 q338)
                                                                                     let q410 := RankCircuits.Cash.Proof.pre q406 1 RankCircuits.Cash.Proof.eps
                                                                                     have q411 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                                                                                     have q417 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre e.s 100 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q418 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre e.s 100 RankCircuits.Cash.Proof.eps))
                                                                                     have q419 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q405 q417) q418
                                                                                     have q430 := fun (q428 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q392 1 1 _
                                                                                       (RankCircuits.Cash.L.packD _ _ q94) (RankCircuits.Cash.L.packD _ _ q94) q428 rfl
                                                                                     have q432 := fun (q427 : RankCircuits.Cash.L.D q310 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q396 _ 1 _ (RankCircuits.Cash.L.refute _ _ q430)
                                                                                       (RankCircuits.Cash.L.packD _ _ q94) q427 rfl
                                                                                     have q434 := fun (q426 : RankCircuits.Cash.L.D q164 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q312 _ _ _ (RankCircuits.Cash.L.refute _ _ q432)
                                                                                       (RankCircuits.Cash.L.refute _ _ q432) q426 rfl
                                                                                     have q436 := fun (q425 : RankCircuits.Cash.L.D q146 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q166 _ _ _ (RankCircuits.Cash.L.refute _ _ q434)
                                                                                       (RankCircuits.Cash.L.refute _ _ q434) q425 rfl
                                                                                     have q438 := fun (q424 : RankCircuits.Cash.L.D q148 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q150 _ _ _ (RankCircuits.Cash.L.refute _ _ q436)
                                                                                       (RankCircuits.Cash.L.refute _ _ q436) q424 rfl
                                                                                     have q440 := fun (q423 : RankCircuits.Cash.L.D q221 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q401 _ 1 _ (RankCircuits.Cash.L.refute _ _ q438)
                                                                                       (RankCircuits.Cash.L.packD _ _ q94) q423 rfl
                                                                                     have q442 := fun (q422 : RankCircuits.Cash.L.D q223 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q225 _ _ _ (RankCircuits.Cash.L.refute _ _ q440)
                                                                                       (RankCircuits.Cash.L.refute _ _ q440) q422 rfl
                                                                                     have q444 := fun (q421 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre e.s 100 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q404 _ _ _
                                                                                       (RankCircuits.Cash.L.refute _ _ q442) (RankCircuits.Cash.L.refute _ _ q442) q421 rfl
                                                                                     have q445 := RankCircuits.Cash.L.negD _ _ _ q417 (RankCircuits.Cash.L.refute _ _ q444)
                                                                                     have q447 := fun (q416 : q3 ≤ 0) => have q420 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q419 q416 :);
                                                                                       have q446 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q420) q445 :); (RankCircuits.Cash.L.botD _ q446 :)
                                                                                     have q448 := fun (q409 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q410) 6) => have q415 := (fun (q412 : 0 < q406) =>
                                                                                       have q413 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q406 _ _ _ _
                                                                                       (@RankCircuits.Cash.Proof.normAtom ℝ q5 q406) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q53)
                                                                                       (@RankCircuits.Cash.Proof.azr ℝ _ _)) q412 :); have q414 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q413) q409 :);
                                                                                       (RankCircuits.Cash.L.botD _ q414 :) :); (Or.elim (And.left (And.right q411)) q415 q447 :)
                                                                                     have q449 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre q394 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q450 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q449 (@Eq.refl Bool true)
                                                                                     have q451 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q394) q450
                                                                                     have q452 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q2) q451
                                                                                     have q453 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q410) (@Eq.refl Bool true)
                                                                                     have q454 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q406 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q410) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q410) (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q406) q453
                                                                                     have q455 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q3) q454
                                                                                     have q456 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q410 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q457 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q3) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q410) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q410) q455 q456
                                                                                     have q458 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q452 q457 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     have q460 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q410 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q461 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q394 1 RankCircuits.Cash.Proof.eps)
                                                                                     have q462 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q460 (@RankCircuits.Cash.Proof.azr ℝ q5 q461)
                                                                                     have q466 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 97⟩) rfl
                                                                                     have q467 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 97⟩) (⟨1, 0, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q330) rfl
                                                                                     have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 97⟩) (⟨0, 1, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q194) rfl
                                                                                     let q469 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 97⟩ q330
                                                                                     let q470 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 97⟩ q194
                                                                                     have q471 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q467 q468 (@RankCircuits.Cash.Proof.aj ℝ q5 q469 q470)
                                                                                     have q473 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q474 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q475 := @RankCircuits.Cash.Proof.left1 ℝ _ q202 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q229) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q229) RankCircuits.Cash.Proof.z q202 q474 (@RankCircuits.Cash.Proof.azr ℝ q5 q202)
                                                                                     have q476 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q224 (RankCircuits.Cash.L.linkGiven _ _ _ q405 q190) q404 q473 q475
                                                                                     have q477 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q476)
                                                                                     have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 97⟩) (⟨0, 1, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q191) rfl
                                                                                     have q479 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 97⟩) (⟨1, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q229) rfl
                                                                                     let q480 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 97⟩ q191
                                                                                     let q481 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 48⟩ q229
                                                                                     have q482 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q478 q479 (@RankCircuits.Cash.Proof.aj ℝ q5 q480 q481)
                                                                                     have q485 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
                                                                                     have q486 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q487 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q485 q486 q53
                                                                                     have q488 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q487 (@RankCircuits.Cash.Proof.azl ℝ q5 q76)
                                                                                     have q491 := fun (q484 : RankCircuits.Cash.L.D q84 1) => have q489 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q68 q78
                                                                                       (@RankCircuits.Cash.L.negD ℝ _ q84 _ 1 q83 q484) :);
                                                                                       (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q26 q38 q40 q488 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q5 q25) q44 q67 q489 (@Eq.refl Bool true) :)
                                                                                     have q492 := RankCircuits.Cash.L.negD _ _ _ q83 (RankCircuits.Cash.L.refute _ _ q491)
                                                                                     have q493 := @RankCircuits.Cash.L.unpackD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q74)) RankCircuits.Cash.Proof.Kind.ge q492
                                                                                     have q494 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨6, 0, 0⟩) rfl
                                                                                     have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨6, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q74) rfl
                                                                                     have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) q69 rfl
                                                                                     have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨6, 0, 0⟩) (⟨0, 2, 0⟩) q71 rfl
                                                                                     have q498 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q496 q497 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                     let q499 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q74
                                                                                     have q500 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                       (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) q499
                                                                                     have q501 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q498 q495 q500
                                                                                     have q502 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q493 q494 q501
                                                                                     let q504 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q155 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q226)) q252
                                                                                     have q505 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q506 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154) q238 q155 RankCircuits.Cash.Proof.z q238 q505
                                                                                       (@RankCircuits.Cash.Proof.azl ℝ q5 q238)
                                                                                     have q507 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q506 q255 (@RankCircuits.Cash.Proof.azr ℝ q5 q238)
                                                                                     have q508 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q149 q254 q222 q401 (@RankCircuits.Cash.Proof.aj ℝ q5 q155 q252) q507
                                                                                     have q509 := @RankCircuits.Cash.L.weaken ℝ _ q221 1 3 rfl (RankCircuits.Cash.L.refute _ _ q440)
                                                                                     have q510 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                     have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q226 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q512 := @RankCircuits.Cash.Proof.both ℝ _ q155 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q226) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨0, 1, 0⟩ q154) q238 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q510 q511 q53
                                                                                     have q513 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q512 q265 q53
                                                                                     have q515 := fun (q503 : RankCircuits.Cash.L.D q504 3) => RankCircuits.Cash.L.orClash _ _ _ _ q508 q509 (RankCircuits.Cash.L.negD _ _ _ q513 q503)
                                                                                     have q516 := @RankCircuits.Cash.L.unpackD ℝ q5 q504 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q515)
                                                                                     have q517 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 48⟩) (⟨2, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                                                                                     have q518 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 48⟩) (⟨2, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q154) rfl
                                                                                     have q519 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 48⟩) (⟨0, 2, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q226) rfl
                                                                                     let q520 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 48⟩ q154
                                                                                     let q521 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 48⟩ q226
                                                                                     have q522 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q518 q519 (@RankCircuits.Cash.Proof.aj ℝ q5 q520 q521)
                                                                                     let q523 := RankCircuits.Cash.Proof.leaf ⟨2, 0, 48⟩ q251
                                                                                     have q524 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q520 q521) q523
                                                                                     have q525 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q522 q517 q524
                                                                                     have q526 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q502 (RankCircuits.Cash.Proof.heqMul _ _ _ q516 q525)
                                                                                       (@RankCircuits.Cash.Proof.both ℝ _ _ q499 _ q523 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ _ q520 q521 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q520)
                                                                                       (@RankCircuits.Cash.Proof.ajs ℝ _ _ q521) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ q499 q523)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                                                                                     let q527 := RankCircuits.Cash.Proof.node q480 q521
                                                                                     have q528 := @RankCircuits.Cash.Proof.aj ℝ q5 q527 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q529 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q5 q480 q521) q528
                                                                                     let q530 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q520
                                                                                     let q531 := RankCircuits.Cash.Proof.node q527 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                     have q532 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q529 (@RankCircuits.Cash.Proof.aj ℝ q5 q530 q531)
                                                                                     let q533 := RankCircuits.Cash.Proof.node q469 q481
                                                                                     let q534 := RankCircuits.Cash.Proof.node q499 q470
                                                                                     have q535 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q5 q470 q499) (@RankCircuits.Cash.Proof.aj ℝ q5 q533 q534)
                                                                                     let q536 := RankCircuits.Cash.Proof.node q533 q534
                                                                                     have q537 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q535 (@RankCircuits.Cash.Proof.aj ℝ q5 q536 q523)
                                                                                     have q538 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q530 q531) (RankCircuits.Cash.Proof.node q536 q523)
                                                                                     have q539 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q532 q537 q538
                                                                                     have q541 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q542 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q251 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                     have q543 := @RankCircuits.Cash.Proof.left1 ℝ _ q337 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q251) (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ q251) RankCircuits.Cash.Proof.z q337 q542 (@RankCircuits.Cash.Proof.azr ℝ q5 q337)
                                                                                     have q544 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q254 (RankCircuits.Cash.L.linkGiven _ _ _ q393 q326) q392 q541 q543
                                                                                     have q545 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q544)
                                                                                     have q546 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 31, 97⟩) (⟨0, 31, 97⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q327) rfl
                                                                                     have q547 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 31, 97⟩) (⟨31, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                                                                                     have q548 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 31, 97⟩ q327) (RankCircuits.Cash.Proof.leaf ⟨31, 0, 48⟩ q251)
                                                                                     have q549 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q546 q547 q548
                                                                                     let q551 := RankCircuits.Cash.Proof.node q337 (RankCircuits.Cash.Proof.node q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q313))
                                                                                     have q552 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ (RankCircuits.Cash.L.linkGiven _ _ _ q393 q326) q254 q311 q396
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ q5 q337 q252) (@RankCircuits.Cash.Proof.both ℝ _ _ _ q337 q252 _ _ _ q335
                                                                                       (@RankCircuits.Cash.Proof.left0 ℝ _ q266 _ q252 _ _ q255 (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azl ℝ _ _))
                                                                                     have q553 := @RankCircuits.Cash.L.weaken ℝ _ q310 1 3 rfl (RankCircuits.Cash.L.refute _ _ q432)
                                                                                     have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q313 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                     have q555 := @RankCircuits.Cash.Proof.both ℝ _ q252 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q313) q266 (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨1, 0, 0⟩ q313) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q265 q554 q53
                                                                                     have q556 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q328 q555 q53
                                                                                     have q558 := fun (q550 : RankCircuits.Cash.L.D q551 3) => RankCircuits.Cash.L.orClash _ _ _ _ q552 q553 (RankCircuits.Cash.L.negD _ _ _ q556 q550)
                                                                                     have q559 := @RankCircuits.Cash.L.unpackD ℝ q5 q551 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q558)
                                                                                     have q560 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 48⟩) (⟨16, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q327) rfl
                                                                                     have q561 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 48⟩) (⟨16, 0, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q251) rfl
                                                                                     have q562 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 48⟩) (⟨0, 16, 48⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q313) rfl
                                                                                     let q563 := RankCircuits.Cash.Proof.leaf ⟨16, 0, 48⟩ q251
                                                                                     let q564 := RankCircuits.Cash.Proof.leaf ⟨0, 16, 48⟩ q313
                                                                                     have q565 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q561 q562 (@RankCircuits.Cash.Proof.aj ℝ q5 q563 q564)
                                                                                     have q566 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨16, 0, 48⟩ q327) (RankCircuits.Cash.Proof.node q563 q564)
                                                                                     have q567 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q560 q565 q566
                                                                                     have q568 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q327 (⟨0, 31, 97⟩) (⟨16, 0, 48⟩) (⟨1, 0, 97⟩) rfl
                                                                                     have q569 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨31, 0, 48⟩) (⟨16, 0, 48⟩) (⟨47, 0, 48⟩) rfl
                                                                                     let q570 := RankCircuits.Cash.Proof.leaf ⟨47, 0, 48⟩ q251
                                                                                     have q571 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q569 (@RankCircuits.Cash.Proof.aj ℝ q5 q570 q564)
                                                                                     let q572 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 97⟩ q327
                                                                                     have q573 := @RankCircuits.Cash.Proof.aj ℝ q5 q572 (RankCircuits.Cash.Proof.node q570 q564)
                                                                                     have q574 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q568 q571 q573
                                                                                     have q575 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q545 q549) (RankCircuits.Cash.Proof.heqMul _ _ _ q559 q567) q574
                                                                                     have q576 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q572
                                                                                     let q577 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q572
                                                                                     have q578 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.aj ℝ q5 q527 q577)
                                                                                     let q579 := RankCircuits.Cash.Proof.node q527 q577
                                                                                     have q580 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q578 (@RankCircuits.Cash.Proof.aj ℝ q5 q530 q579)
                                                                                     have q581 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 q251 (⟨2, 0, 48⟩) (⟨47, 0, 48⟩) (⟨1, 0, 0⟩) rfl
                                                                                     let q582 := RankCircuits.Cash.Proof.node q252 q564
                                                                                     have q583 := @RankCircuits.Cash.Proof.right0 ℝ _ q570 q564 q523 q252 q582 q581 (@RankCircuits.Cash.Proof.aj ℝ q5 q252 q564)
                                                                                     have q584 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q583 (@RankCircuits.Cash.Proof.aj ℝ q5 q536 q582)
                                                                                     have q585 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.node q530 q579) (RankCircuits.Cash.Proof.node q536 q582)
                                                                                     have q586 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q580 q584 q585
                                                                                     have q588 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q191 (⟨1, 0, 97⟩) (⟨0, 1, 97⟩) rfl
                                                                                     have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q226 (⟨2, 0, 48⟩) (⟨0, 2, 48⟩) rfl
                                                                                     have q590 := @RankCircuits.Cash.Proof.both ℝ _ q209 q245 q480 q521 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q588 q589 q53
                                                                                     have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q327 (⟨0, 1, 97⟩) (⟨1, 0, 97⟩) rfl
                                                                                     have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                     have q593 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q592 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                                                                     have q594 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q593 q591 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                                                                     have q595 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q594 (@RankCircuits.Cash.Proof.azl ℝ q5 q10)
                                                                                     have q596 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                                                                     have q597 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q154 (⟨0, 2, 48⟩) (⟨2, 0, 48⟩) rfl
                                                                                     have q598 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨6, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                       (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q161 (RankCircuits.Cash.Proof.leaf ⟨0, 6, 0⟩
                                                                                       (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                       ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q520 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q596 q597 q53
                                                                                     have q599 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q598 q595 (@RankCircuits.Cash.Proof.azl ℝ q5 q10)
                                                                                     have q600 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q330 (⟨0, 1, 97⟩) (⟨1, 0, 97⟩) rfl
                                                                                     have q601 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q229 (⟨0, 1, 48⟩) (⟨1, 0, 48⟩) rfl
                                                                                     have q602 := @RankCircuits.Cash.Proof.both ℝ _ q345 q246 q469 q481 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q600 q601 q53
                                                                                     have q603 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q194 (⟨1, 0, 97⟩) (⟨0, 1, 97⟩) rfl
                                                                                     have q604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q214 q603 q53
                                                                                     have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q602 q604 q53
                                                                                     have q606 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q313 (⟨16, 0, 48⟩) (⟨0, 16, 48⟩) rfl
                                                                                     have q607 := @RankCircuits.Cash.Proof.both ℝ _ q266 q323 q252 q564 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q255 q606 q53
                                                                                     have q608 := @RankCircuits.Cash.Proof.both ℝ _ q369 q354 q536 q582 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q605 q607 q53
                                                                                     have q609 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q599 q608 (@RankCircuits.Cash.Proof.azr ℝ q5 q10)
                                                                                     have q612 := fun (q1 : ¬1 / q2 ≤ 1 / q3) => have q459 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q458
                                                                                       (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q464 := (fun (q389 : RankCircuits.Cash.L.D q390 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                                                       (RankCircuits.Cash.L.linkGiven _ _ _ q395 q329) (RankCircuits.Cash.L.linkGiven _ _ _ q407 q193) q462 q408 _ _ 1 _ (@RankCircuits.Cash.L.topD ℝ q5 q461)
                                                                                       (RankCircuits.Cash.L.refute _ _ q448) (RankCircuits.Cash.L.packD _ _ q459) q389 (@Eq.refl Bool true) :);
                                                                                       have q465 := (@RankCircuits.Cash.L.unpackD ℝ q5 q390 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q464) :);
                                                                                       have q472 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q465 q466 q471 :);
                                                                                       have q483 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q472 (RankCircuits.Cash.Proof.heqMul _ _ _ q477 q482)
                                                                                       (@RankCircuits.Cash.Proof.right1 ℝ _ q480 q481 _ _ _ (@RankCircuits.Cash.Proof.left0 ℝ _ q469 q470 q481 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q469 q481)
                                                                                       (@RankCircuits.Cash.Proof.aj ℝ _ _ q470)) (@RankCircuits.Cash.Proof.aj ℝ _ q480 _)) :);
                                                                                       have q540 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q483 q526 q539 :);
                                                                                       have q587 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q540 q575 q586 :);
                                                                                       have q610 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q388 q587 q609 :);
                                                                                       have q611 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q610 q263 :); (RankCircuits.Cash.Proof.hfalse q611 :)
                                                                                     exact Classical.byContradiction q612))

namespace Panel

variable (A : Panel e S)

def C (j : A.J) (H : ℝ) : Momentum e.d
  | none => 1
  | some (.inl i) => A.c j i
  | some (.inr i) => A.tagH H i

def D (u : A.T) : Momentum e.d
  | none => e.delta
  | some (.inl i) => A.b u i
  | some (.inr i) => A.shift i

def width : Momentum e.d
  | none => (actSpec e).h
  | some (.inl i) => (1 - e.s^4) * A.w i
  | some (.inr _) => (1 - e.s^4) * e.eps

def chi : Face (Axis e.d) :=
  A.shift A.active • coord (some (.inr A.active))

theorem thin_chi (v : e.Valid) {p : Momentum e.d} {u : A.T}
    (hp : Frame.Thin e p (A.ry u) A.shift) (hs : |A.shift A.active| = 1) :
    |A.chi p - 1| ≤ (actSpec e).h / 8 := by
  rw [show A.chi p = p (some (.inr A.active)) * A.shift A.active by simp [chi,mul_comm]]
  apply (hp.pin _ hs).trans
  dsimp [actSpec]; (set_option backward.isDefEq.respectTransparency false in
                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                    let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 248775⟩) rfl
                    have q5 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q6 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q7 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                    have q8 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨125, 0, 0⟩) rfl
                    have q9 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                    have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q9 rfl
                    have q11 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                    have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨35714, 0, 0⟩) (⟨1, 0, 0⟩) (⟨35714, 0, 0⟩) q11 rfl
                    have q13 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 248776, 0⟩)
                      (⟨248776, 0, 0⟩) rfl
                    have q14 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨35714, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q15 := RankCircuits.Cash.L.numCmp _ _ _ _ _ _ _ _ _ q5 q6 q7 q8 q10 q12 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q13 q14) (@Eq.refl Bool true)
                    have q16 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨35714, 0, 0⟩)
                      (⟨0, 35714, 0⟩) rfl
                    have q17 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                    have q18 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q13 q16 q17
                    have q19 := RankCircuits.Cash.L.negD _ _ 1 q18 (RankCircuits.Cash.L.packD _ _ q15)
                    have q20 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 248775⟩) (⟨1, 0, 0⟩) q20 rfl
                    have q22 := @RankCircuits.Cash.Proof.epsR ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                    have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 35714, 0⟩) (⟨1, 0, 248775⟩) (⟨0, 17857, 124387⟩) q22 rfl
                    have q24 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q21 q23 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                      (⟨0, 1, 0⟩) rfl
                    have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      (⟨0, 17857, 124387⟩) (⟨17857, 0, 124387⟩) rfl
                    have q27 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q17
                    have q28 := RankCircuits.Cash.L.negD _ _ _ q27 (RankCircuits.Cash.L.posScaleD _ _ _ 2 q4 q24 q19)
                    have q29 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q28
                    have q30 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨100000000, 0, 69314718⟩) rfl
                    have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                      (⟨1, 0, 0⟩) rfl
                    have q32 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ RankCircuits.Cash.Proof.eps)
                    have q33 := RankCircuits.Cash.L.log2Upper _ _ q5 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q32)
                    have q34 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                    have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) q34 rfl
                    have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
                    have q37 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q35 q36 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q38 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q30 q37 (RankCircuits.Cash.L.packD _ _ q33)
                    have q39 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 100000000, 69314718⟩
                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt q38
                    have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨3097425805091530167639, 0, 45231999999999⟩) rfl
                    have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3097425805091530167639, 0, 45231999999999⟩) (⟨3097425805091530167639, 0, 45231999999999⟩) q34 rfl
                    have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3097425805091530167639, 0, 45231999999999⟩) (⟨0, 44686407876681, 452319⟩) q20 rfl
                    have q43 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q41 q42 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q44 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q39 q40 q43
                    let q46 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 5 RankCircuits.Cash.Proof.eps)
                    let q47 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q46) 1 RankCircuits.Cash.Proof.eps
                    let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                    let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 4 RankCircuits.Cash.Proof.eps)
                    let q50 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps
                    let q51 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 1 RankCircuits.Cash.Proof.eps)
                    let q52 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q51) 1 RankCircuits.Cash.Proof.eps
                    let q53 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
                    let q54 := RankCircuits.Cash.Proof.node q48 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q53)
                    have q55 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q49
                    have q56 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q51
                    have q57 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q46
                    have q58 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 4 1 q34) rfl
                    let q59 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q50
                    let q60 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
                    have q61 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q62 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q63 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q50) q53 q59 q60 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q61 q62 q17
                    have q64 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q63 (@RankCircuits.Cash.Proof.azr ℝ q3 q48)
                    have q65 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q55 q56 q57 q58 (@RankCircuits.Cash.Proof.aj ℝ q3 q59 q60) q64
                    have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 2 q34) rfl
                    let q70 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 2 RankCircuits.Cash.Proof.eps)
                    have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 1 1 q34) rfl
                    have q72 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q17
                    have q73 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q72 (@RankCircuits.Cash.Proof.azr ℝ q3 q51)
                    have q74 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 (And.left (And.right (Env.Valid.scales v)))
                    have q76 := fun (q69 : RankCircuits.Cash.L.D q70 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 1 1 _ (RankCircuits.Cash.L.packD _ _ q74) (RankCircuits.Cash.L.packD _ _ q74) q69 rfl
                    have q78 := fun (q67 : RankCircuits.Cash.L.D q49 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q76) (RankCircuits.Cash.L.refute _ _ q76) q67 rfl
                    have q80 := fun (q66 : RankCircuits.Cash.L.D q46 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q58 _ 1 _ (RankCircuits.Cash.L.refute _ _ q78) (RankCircuits.Cash.L.packD _ _ q74) q66 rfl
                    have q81 := @RankCircuits.Cash.L.weaken ℝ _ q46 1 3 rfl (RankCircuits.Cash.L.refute _ _ q80)
                    have q82 := fun (q45 : RankCircuits.Cash.L.D q54 3) => RankCircuits.Cash.L.orClash _ _ _ _ q65 q81 q45
                    have q83 := @RankCircuits.Cash.L.unpackD ℝ q3 q54 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q82)
                    have q84 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519⟩) (⟨17857, 0, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q47) (@Eq.refl Bool true)
                    have q85 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 4975519⟩) (⟨0, 17857, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) (@Eq.refl Bool true)
                    have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 4975519⟩) (⟨0, 17857, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    let q87 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 4975519⟩ q50
                    let q88 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 4975519⟩ q52
                    have q89 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@RankCircuits.Cash.Proof.aj ℝ q3 q87 q88)
                    let q90 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 4975519⟩ q47
                    have q91 := @RankCircuits.Cash.Proof.aj ℝ q3 q90 (RankCircuits.Cash.Proof.node q87 q88)
                    have q92 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q84 q89 q91
                    have q93 := RankCircuits.Cash.Proof.preB (Nat.cast e.d) _ _ _ 1 1 q34
                    have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
                    let q95 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 1 RankCircuits.Cash.Proof.eps
                    let q96 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                    have q97 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q96
                    let q98 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast e.d) 2 RankCircuits.Cash.Proof.eps
                    let q99 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q98
                    have q100 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q99
                    let q101 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q96) 1 RankCircuits.Cash.Proof.eps
                    have q102 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q101 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q103 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q101 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    let q104 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q99) 1 RankCircuits.Cash.Proof.eps
                    let q105 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                    have q106 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q103 (@RankCircuits.Cash.Proof.azr ℝ q3 q105)
                    have q107 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q97 q100 q94 q102 q106
                    have q108 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q107)
                    have q109 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 248775⟩) (⟨17857, 0, 248775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q104) (@Eq.refl Bool true)
                    have q110 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 248775⟩) (⟨0, 17857, 124387⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q101) rfl
                    let q111 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ q104
                    let q112 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ q101
                    have q113 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q109 q110 (@RankCircuits.Cash.Proof.aj ℝ q3 q111 q112)
                    have q114 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q83 q92) (RankCircuits.Cash.Proof.heqMul _ _ _ q108 q113) (@RankCircuits.Cash.Proof.both ℝ _ q90 _ q111 q112 _ _ _
                      (@RankCircuits.Cash.Proof.aj ℝ _ q90 q111) (@RankCircuits.Cash.Proof.ajs ℝ _ _ q112) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                    let q115 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 6 RankCircuits.Cash.Proof.eps)
                    have q116 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q115
                    let q117 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 12 RankCircuits.Cash.Proof.eps)
                    have q118 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q117
                    have q119 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 6 6 q34) rfl
                    let q120 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q115) 1 RankCircuits.Cash.Proof.eps
                    have q121 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q120 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q120 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    let q123 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q117) 1 RankCircuits.Cash.Proof.eps
                    let q124 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q123
                    have q125 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q3 q124)
                    have q126 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q116 q118 q119 q121 q125
                    have q127 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q126)
                    have q128 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 2487759⟩) (⟨0, 17857, 2487759⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q123) (@Eq.refl Bool true)
                    have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 2487759⟩) (⟨17857, 0, 1243879⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q120) (@Eq.refl Bool true)
                    let q130 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 2487759⟩ q123
                    have q131 := @RankCircuits.Cash.Proof.aj ℝ q3 q130 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 1243879⟩ q120)
                    have q132 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q128 q129 q131
                    let q133 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 3 RankCircuits.Cash.Proof.eps)
                    have q134 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q133
                    have q135 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 3 3 q34) rfl
                    let q136 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q133) 1 RankCircuits.Cash.Proof.eps
                    have q137 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q136 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q138 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q136 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q139 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q120)
                    have q140 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q138 q139
                    have q141 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q134 q116 q135 q137 q140
                    have q142 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q141)
                    have q143 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 1243879⟩) (⟨0, 17857, 1243879⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q120) rfl
                    have q144 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 17857, 1243879⟩) (⟨17857, 0, 621939⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q136) (@Eq.refl Bool true)
                    let q145 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 621939⟩ q136
                    have q146 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 1243879⟩ q120) q145
                    have q147 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q143 q144 q146
                    have q148 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q127 q132) (RankCircuits.Cash.Proof.heqMul _ _ _ q142 q147) (@RankCircuits.Cash.Proof.right0 ℝ _ _ q145 _ q130 _
                      (@RankCircuits.Cash.Proof.left1 ℝ _ q130 _ _ _ q130 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q120 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azr ℝ _ q130)) (@RankCircuits.Cash.Proof.aj ℝ _ q130 q145))
                    let q149 := RankCircuits.Cash.Proof.node q90 q111
                    let q150 := RankCircuits.Cash.Proof.node q145 q87
                    have q151 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q87 q145) (@RankCircuits.Cash.Proof.aj ℝ q3 q150 q88)
                    let q152 := RankCircuits.Cash.Proof.node q150 q88
                    have q153 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q151 (@RankCircuits.Cash.Proof.aj ℝ q3 q112 q152)
                    have q154 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q149 q130) (RankCircuits.Cash.Proof.node q112 q152)
                    have q155 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q149 q130) q153 q154
                    have q156 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.eq _ _ _ q114 q148 q155
                    have q157 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q44 q156 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                    let q159 := RankCircuits.Cash.Proof.pre e.eps 1 (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps)
                    let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                    let q161 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                    let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q161
                    let q163 := RankCircuits.Cash.Proof.pre e.eps 1 (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                    let q164 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 7⟩ q163
                    let q165 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q164) 1 RankCircuits.Cash.Proof.eps
                    let q166 := RankCircuits.Cash.Proof.node q162 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q165)
                    have q167 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q160
                    have q168 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q164
                    have q169 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 7⟩) rfl
                    have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q163) rfl
                    let q172 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q163
                    have q173 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                    have q174 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 q173) rfl
                    let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.eps 1 RankCircuits.Cash.Proof.eps)
                    have q176 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q72 (@RankCircuits.Cash.Proof.azr ℝ q3 q175)
                    have q177 := And.right (And.right (And.right (Env.Valid.scales v)))
                    have q178 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q176 (And.left (And.right (And.right q177)))
                    let q180 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 10 RankCircuits.Cash.Proof.eps)
                    have q181 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 5 5 q34) rfl
                    have q183 := fun (q179 : RankCircuits.Cash.L.D q180 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q181 _ _ _ (RankCircuits.Cash.L.refute _ _ q80) (RankCircuits.Cash.L.refute _ _ q80) q179 rfl
                    have q185 := fun (q171 : RankCircuits.Cash.L.D q172 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q174 1 _ _ (RankCircuits.Cash.L.packD _ _ q178) (RankCircuits.Cash.L.refute _ _ q183) q171 rfl
                    have q186 := RankCircuits.Cash.L.posScaleD _ _ _ _ q169 q170 (RankCircuits.Cash.L.refute _ _ q185)
                    have q187 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨8, 0, 0⟩) rfl
                    have q188 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s)
                    have q189 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q71
                    have q190 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 2 1 q34) rfl
                    have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q189 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q190
                    have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q135
                    have q193 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q192 q119
                    have q194 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 12 12 q34) rfl
                    have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q194
                    have q196 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 24 1 q34) rfl
                    have q197 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q195 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q196
                    have q198 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB e.s _ _ _ 25 25 q34) rfl
                    have q199 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q197 q198
                    have q200 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps)
                    have q201 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL e.eps _ _ _ 1 q200) rfl
                    have q202 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q199 q201
                    have q203 := @RankCircuits.Cash.Rules.div_rule ℝ q3 (e.eps * e.s ^ 10 :) 8
                    have q204 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q68
                    have q205 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q58
                    have q206 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q205 q181
                    have q207 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.eps) q206 q174
                    have q208 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) q34 rfl
                    have q209 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 8) q208
                    have q210 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q207 q209 q170
                    have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q163 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
                    have q212 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q203 q210) q211
                    have q213 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q202 q212 (@RankCircuits.Cash.Proof.ajs ℝ _ q160 _)
                    have q215 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q163 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
                    have q216 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q217 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q215 q216 q17
                    have q219 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q163) rfl
                    have q220 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q159) rfl
                    have q221 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q219 q220 (@RankCircuits.Cash.Proof.aj ℝ _ q172 _)
                    have q223 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q163 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q224 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q159 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                    have q225 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q223 q224 q17
                    have q226 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q163) rfl
                    have q227 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q159) rfl
                    have q228 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q226 q227 (@RankCircuits.Cash.Proof.aj ℝ _ _ q160)
                    have q230 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q215 (@RankCircuits.Cash.Proof.azl ℝ q3 q160)
                    have q231 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q232 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q231 (@RankCircuits.Cash.Proof.azr ℝ q3 q162)
                    have q236 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨17857, 0, 9951039⟩) rfl
                    have q237 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 9951039⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q161) (@Eq.refl Bool true)
                    have q238 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                    let q239 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q165
                    have q240 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q161) q239
                    have q241 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q237 q238 q240
                    let q244 := RankCircuits.Cash.Proof.pre e.s 1 q98
                    let q245 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q244
                    let q246 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q245) 1 RankCircuits.Cash.Proof.eps
                    let q247 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q246
                    let q248 := RankCircuits.Cash.Proof.node q105 (RankCircuits.Cash.Proof.node q247 q60)
                    have q249 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q245
                    have q250 := RankCircuits.Cash.Proof.preR e.s _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q3 q98)
                    have q251 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q250 rfl
                    have q252 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q253 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q246
                    have q254 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q62 (@RankCircuits.Cash.Proof.azr ℝ q3 q253)
                    have q255 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q252 q254 (@RankCircuits.Cash.Proof.azl ℝ q3 q253)
                    have q256 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q100 q56 q249 q251 (@RankCircuits.Cash.Proof.aj ℝ q3 q105 q60) q255
                    have q260 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨125, 0, 0⟩) (⟨8, 0, 0⟩) (⟨1000, 0, 0⟩) q34 rfl
                    have q261 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                    have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) q34 rfl
                    have q263 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                      (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                    have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q34 rfl
                    have q265 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                      (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q266 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q5 q5 q7 q7 q264 q265
                    have q267 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q266 q5 q261 q7 q262 q263
                    have q268 := @RankCircuits.Cash.Proof.ajs ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q269 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q6 q267 q8 q187 q260 q268
                    have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1000, 0⟩) (⟨1000, 0, 0⟩) rfl
                    have q271 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q96 (RankCircuits.Cash.Proof.leaf
                      ⟨1000, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q96 q270 (@RankCircuits.Cash.Proof.azl ℝ q3 q96)
                    have q272 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1000, 0, 0⟩) rfl
                    have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000, 0, 0⟩) (⟨1000, 0, 0⟩) q34 rfl
                    have q274 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                    have q275 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q272 q273 (RankCircuits.Cash.L.packD _ _ q274)
                    have q276 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 999⟩) rfl
                    have q277 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast e.d)
                    have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) rfl
                    have q279 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 1000) q278
                    have q280 := @RankCircuits.Cash.Proof.ajs ℝ q3 q96 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q281 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q277 q279 q280
                    have q282 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q281 (And.left (Env.Valid.scales v))
                    have q283 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q284 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q283 q17
                    have q285 := RankCircuits.Cash.L.negD _ _ 5 q284 (RankCircuits.Cash.L.packD _ _ q282)
                    have q286 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q34 rfl
                    have q287 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q95) rfl
                    have q288 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q286 q287 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q289 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q276 q288 q285
                    have q290 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q291 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q95 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
                    have q292 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q291 q17
                    have q293 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000, 0, 0⟩) (⟨0, 1000, 0⟩) q34 rfl
                    have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999⟩) (⟨1000, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q95) rfl
                    have q295 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1000, 0⟩ RankCircuits.Cash.Proof.eps) q96
                    have q296 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q293 q294 q295
                    have q297 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q272 q296 (RankCircuits.Cash.L.negD _ _ _ q292 q289)
                    have q298 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨3, 0, 0⟩) rfl
                    have q299 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 2⟩)
                      (⟨0, 1, 2⟩) rfl
                    have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q101 (⟨0, 1, 2⟩) (⟨1, 0, 2⟩) rfl
                    have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q300 q17
                    have q302 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q301 q299 q17
                    let q303 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q101)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                      (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q304 := RankCircuits.Cash.L.negD _ _ _ q302 (@RankCircuits.Cash.L.topD ℝ q3 q303)
                    have q305 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) q22 rfl
                    have q306 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) q20 rfl
                    have q307 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q101) rfl
                    have q308 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q306 q307 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q309 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q101
                    have q310 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q309) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q311 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q308 q305 q310
                    have q312 := RankCircuits.Cash.L.posScaleD _ _ _ 7 q298 q311 q304
                    have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                      (⟨1, 0, 0⟩) rfl
                    have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 3, 0⟩)
                      (⟨3, 0, 0⟩) rfl
                    have q315 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q309 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) RankCircuits.Cash.Proof.z q309 q314 (@RankCircuits.Cash.Proof.azl ℝ q3 q309)
                    have q316 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q315 q313 (@RankCircuits.Cash.Proof.azr ℝ q3 q309)
                    have q318 := fun (q259 : RankCircuits.Cash.L.D q96 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q97 q269 q271 q316 _ _ _ _ q259 q275 q297 q312 (@Eq.refl Bool true)
                    have q320 := fun (q258 : RankCircuits.Cash.L.D q99 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q94 _ _ _ (RankCircuits.Cash.L.refute _ _ q318) (RankCircuits.Cash.L.refute _ _ q318) q258 rfl
                    have q322 := fun (q257 : RankCircuits.Cash.L.D q245 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q251 _ 1 _ (RankCircuits.Cash.L.refute _ _ q320) (RankCircuits.Cash.L.packD _ _ q74) q257 rfl
                    have q323 := @RankCircuits.Cash.L.weaken ℝ _ q245 1 3 rfl (RankCircuits.Cash.L.refute _ _ q322)
                    have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q325 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q326 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q327 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q325 q326 q17
                    have q328 := @RankCircuits.Cash.Proof.both ℝ _ q105 (RankCircuits.Cash.Proof.node q247 q60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q104)
                      (RankCircuits.Cash.Proof.node q253 q53) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q324 q327 q17
                    have q330 := fun (q243 : RankCircuits.Cash.L.D q248 3) => RankCircuits.Cash.L.orClash _ _ _ _ q256 q323 (RankCircuits.Cash.L.negD _ _ _ q328 q243)
                    have q331 := @RankCircuits.Cash.L.unpackD ℝ q3 q248 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q330)
                    have q332 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 248775⟩) (⟨0, 17857, 248775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q104) rfl
                    have q333 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 248775⟩) (⟨17857, 0, 248775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q246) rfl
                    have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 248775⟩) (⟨0, 17857, 248775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    have q335 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q333 q334 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q336 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ q104
                    let q337 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 248775⟩ q246
                    let q338 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ q52
                    have q339 := @RankCircuits.Cash.Proof.aj ℝ q3 q336 (RankCircuits.Cash.Proof.node q337 q338)
                    have q340 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q332 q335 q339
                    let q342 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                    let q343 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 50 RankCircuits.Cash.Proof.eps)
                    let q344 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q343) 1 RankCircuits.Cash.Proof.eps
                    let q345 := RankCircuits.Cash.Proof.node q162 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q342) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q344))
                    have q346 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q175
                    have q347 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q343
                    let q348 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q342
                    let q349 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q344
                    have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q342 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q351 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q344 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q352 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q350 q351 q17
                    have q353 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q352 (@RankCircuits.Cash.Proof.azr ℝ q3 q162)
                    have q354 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q346 q347 q167 q201 (@RankCircuits.Cash.Proof.aj ℝ q3 q348 q349) q353
                    let q358 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 25 RankCircuits.Cash.Proof.eps)
                    let q360 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre e.s 24 RankCircuits.Cash.Proof.eps)
                    have q365 := fun (q363 : RankCircuits.Cash.L.D q133 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q190 _ 1 _ (RankCircuits.Cash.L.refute _ _ q76) (RankCircuits.Cash.L.packD _ _ q74) q363 rfl
                    have q367 := fun (q362 : RankCircuits.Cash.L.D q115 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q135 _ _ _ (RankCircuits.Cash.L.refute _ _ q365) (RankCircuits.Cash.L.refute _ _ q365) q362 rfl
                    have q369 := fun (q361 : RankCircuits.Cash.L.D q117 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q119 _ _ _ (RankCircuits.Cash.L.refute _ _ q367) (RankCircuits.Cash.L.refute _ _ q367) q361 rfl
                    have q371 := fun (q359 : RankCircuits.Cash.L.D q360 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q194 _ _ _ (RankCircuits.Cash.L.refute _ _ q369) (RankCircuits.Cash.L.refute _ _ q369) q359 rfl
                    have q373 := fun (q357 : RankCircuits.Cash.L.D q358 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q196 _ 1 _ (RankCircuits.Cash.L.refute _ _ q371) (RankCircuits.Cash.L.packD _ _ q74) q357 rfl
                    have q375 := fun (q356 : RankCircuits.Cash.L.D q343 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q198 _ _ _ (RankCircuits.Cash.L.refute _ _ q373) (RankCircuits.Cash.L.refute _ _ q373) q356 rfl
                    have q377 := fun (q355 : RankCircuits.Cash.L.D q160 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q201 1 _ _ (RankCircuits.Cash.L.packD _ _ q178) (RankCircuits.Cash.L.refute _ _ q375) q355 rfl
                    have q378 := @RankCircuits.Cash.L.weaken ℝ _ q160 1 3 rfl (RankCircuits.Cash.L.refute _ _ q377)
                    have q380 := fun (q341 : RankCircuits.Cash.L.D q345 3) => RankCircuits.Cash.L.orClash _ _ _ _ q354 q378 q341
                    have q381 := @RankCircuits.Cash.L.unpackD ℝ q3 q345 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q380)
                    have q382 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 9951039⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q161) rfl
                    have q383 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 9951039⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q342) rfl
                    have q384 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 9951039⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q344) rfl
                    have q385 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q383 q384 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q386 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q161
                    let q387 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q342
                    let q388 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q344
                    let q389 := RankCircuits.Cash.Proof.node q387 q388
                    have q390 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q382 q385 (@RankCircuits.Cash.Proof.aj ℝ q3 q386 q389)
                    let q391 := RankCircuits.Cash.Proof.node q337 q386
                    have q392 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q337 q386) (@RankCircuits.Cash.Proof.aj ℝ q3 q391 q338)
                    let q393 := RankCircuits.Cash.Proof.node q391 q338
                    have q394 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q392 (@RankCircuits.Cash.Proof.aj ℝ q3 q336 q393)
                    have q395 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q336 q393) q389
                    have q396 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q394 q395
                    have q397 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q331 q340) (RankCircuits.Cash.Proof.heqMul _ _ _ q381 q390) q396
                    have q398 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1⟩) rfl
                    have q399 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q360
                    have q400 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q123 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q401 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q123 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    let q402 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q360) 1 RankCircuits.Cash.Proof.eps
                    let q403 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q402
                    have q404 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q401 (@RankCircuits.Cash.Proof.azl ℝ q3 q403)
                    have q405 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q118 q399 q194 q400 q404
                    have q406 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q407 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q401 q406 q17
                    have q408 := RankCircuits.Cash.L.negD _ _ 4 q407 (RankCircuits.Cash.L.packD _ _ q405)
                    have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q123) rfl
                    have q410 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                    let q411 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q402
                    have q412 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q409 q410 (@RankCircuits.Cash.Proof.aj ℝ q3 q124 q411)
                    have q413 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q398 q412 q408
                    have q414 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q124 q411) RankCircuits.Cash.Proof.Kind.eq q413
                    have q415 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 2487759⟩) (⟨17857, 0, 2487759⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q123) rfl
                    have q416 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 2487759⟩) (⟨0, 17857, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                    let q417 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 2487759⟩ q123
                    let q418 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 4975519⟩ q402
                    have q419 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q415 q416 (@RankCircuits.Cash.Proof.aj ℝ q3 q417 q418)
                    let q420 := RankCircuits.Cash.Proof.node q391 q418
                    have q421 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q391 q418) (@RankCircuits.Cash.Proof.aj ℝ q3 q420 q338)
                    let q422 := RankCircuits.Cash.Proof.node q336 q417
                    let q423 := RankCircuits.Cash.Proof.node q420 q338
                    have q424 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q336 q417) q421 (@RankCircuits.Cash.Proof.aj ℝ q3 q422 q423)
                    have q425 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q422 q423) q389
                    have q426 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q424 q425
                    have q427 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q397 (RankCircuits.Cash.Proof.heqMul _ _ _ q414 q419) q426
                    have q428 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q161 (⟨17857, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) rfl
                    have q429 := @RankCircuits.Cash.Proof.right1 ℝ _ q337 q386 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q161) RankCircuits.Cash.Proof.z q337 q428 (@RankCircuits.Cash.Proof.azr ℝ q3 q337)
                    have q430 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.aj ℝ q3 q337 q418)
                    let q431 := RankCircuits.Cash.Proof.node q337 q418
                    have q432 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q430 (@RankCircuits.Cash.Proof.aj ℝ q3 q431 q338)
                    let q433 := RankCircuits.Cash.Proof.node q431 q338
                    have q434 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q432 (@RankCircuits.Cash.Proof.aj ℝ q3 q422 q433)
                    have q435 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q422 q433) (RankCircuits.Cash.Proof.node q389 q239)
                    have q436 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q434 (@RankCircuits.Cash.Proof.ajs ℝ q3 q239 q389) q435
                    have q440 := fun (q438 : RankCircuits.Cash.L.D q303 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q97 q269 q271 q316 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q96) q275 q297
                      (@RankCircuits.Cash.L.posScaleD ℝ _ _ _ _ 2 q298 q311 (@RankCircuits.Cash.L.negD ℝ _ q303 _ 1 q302 q438)) rfl
                    have q441 := RankCircuits.Cash.L.negD _ _ _ q302 (RankCircuits.Cash.L.refute _ _ q440)
                    have q442 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                      (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q101)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ (RankCircuits.Cash.Proof.pre
                      (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.ge q441
                    have q443 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨53571, 0, 124387⟩) rfl
                    have q444 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨53571, 0, 124387⟩) (⟨0, 17857, 124387⟩) q22 rfl
                    have q445 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨53571, 0, 124387⟩) (⟨0, 53571, 124387⟩) q20 rfl
                    have q446 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨53571, 0, 124387⟩) (⟨17857, 0, 124387⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q101) rfl
                    have q447 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q445 q446 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q448 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 124387⟩ q101
                    have q449 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q448) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q450 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q447 q444 q449
                    have q451 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q442 q443 q450
                    have q452 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q180
                    have q453 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q47 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q454 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q47 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    let q455 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q180) 1 RankCircuits.Cash.Proof.eps
                    let q456 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q455
                    have q457 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q454 (@RankCircuits.Cash.Proof.azl ℝ q3 q456)
                    have q458 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q57 q452 q181 q453 q457
                    have q459 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q455 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q460 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q454 q459 q17
                    have q461 := RankCircuits.Cash.L.negD _ _ 4 q460 (RankCircuits.Cash.L.packD _ _ q458)
                    have q462 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q47) rfl
                    have q463 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q455) rfl
                    let q464 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q455
                    have q465 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q462 q463 (@RankCircuits.Cash.Proof.aj ℝ q3 q48 q464)
                    have q466 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q398 q465 q461
                    have q467 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q48 q464) RankCircuits.Cash.Proof.Kind.eq q466
                    have q468 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 4975519⟩) (⟨0, 17857, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q47) rfl
                    have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 17857, 4975519⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q455) rfl
                    let q470 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 4975519⟩ q47
                    let q471 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q455
                    have q472 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q468 q469 (@RankCircuits.Cash.Proof.aj ℝ q3 q470 q471)
                    let q473 := RankCircuits.Cash.Proof.node q448 q471
                    have q474 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q473
                    have q475 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q448 q471) q474
                    let q476 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q473
                    have q477 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q475 (@RankCircuits.Cash.Proof.aj ℝ q3 q470 q476)
                    have q478 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q470 q476) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q479 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q477 q478
                    have q480 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge _ _ _ _ q451 (RankCircuits.Cash.Proof.heqMul _ _ _ q467 q472) q479
                    let q482 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q136
                    let q483 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q70) 1 RankCircuits.Cash.Proof.eps
                    let q484 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q482 q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q483)
                    have q485 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q70
                    let q486 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q483
                    have q487 := @RankCircuits.Cash.Proof.left1 ℝ _ q482 q53 q60 RankCircuits.Cash.Proof.z q482 q62 (@RankCircuits.Cash.Proof.azr ℝ q3 q482)
                    have q488 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q483 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q489 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.node q482 q53) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q483) q60 q486 q482 RankCircuits.Cash.Proof.z q482 q487 q488
                      (@RankCircuits.Cash.Proof.azr ℝ q3 q482)
                    have q490 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q485 q56 q134 q190 (@RankCircuits.Cash.Proof.ajs ℝ q3 q486 q60) q489
                    have q491 := @RankCircuits.Cash.L.weaken ℝ _ q133 1 3 rfl (RankCircuits.Cash.L.refute _ _ q365)
                    have q493 := fun (q481 : RankCircuits.Cash.L.D q484 3) => RankCircuits.Cash.L.orClash _ _ _ _ q490 q491 q481
                    have q494 := @RankCircuits.Cash.L.unpackD ℝ q3 q484 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q493)
                    have q495 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 621939⟩) (⟨17857, 0, 621939⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q483) rfl
                    have q496 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 621939⟩) (⟨0, 17857, 621939⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q136) rfl
                    have q497 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 621939⟩) (⟨17857, 0, 621939⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    let q498 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 621939⟩ q136
                    let q499 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 621939⟩ q52
                    have q500 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q496 q497 (@RankCircuits.Cash.Proof.aj ℝ q3 q498 q499)
                    have q501 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q498 q499) (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 621939⟩ q483)
                    have q502 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q500 q495 q501
                    have q503 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q483 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q483 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q505 := @RankCircuits.Cash.Proof.left1 ℝ _ q59 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q483) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q483) RankCircuits.Cash.Proof.z q59 q504 (@RankCircuits.Cash.Proof.azr ℝ q3 q59)
                    have q506 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q485 q55 q68 q503 q505
                    have q507 := RankCircuits.Cash.L.unpackD _ _ (RankCircuits.Cash.L.packD _ _ q506)
                    have q508 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519⟩) (⟨17857, 0, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q50) rfl
                    have q509 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨17857, 0, 4975519⟩) (⟨0, 17857, 2487759⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q483) rfl
                    let q510 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 4975519⟩ q50
                    have q511 := @RankCircuits.Cash.Proof.aj ℝ q3 q510 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 2487759⟩ q483)
                    have q512 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q508 q509 q511
                    have q513 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q483 (⟨17857, 0, 621939⟩) (⟨0, 17857, 2487759⟩) (⟨53571, 0, 2487759⟩) rfl
                    let q514 := RankCircuits.Cash.Proof.node q498 q510
                    have q515 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q3 q498 q510) (@RankCircuits.Cash.Proof.aj ℝ q3 q514 q499)
                    let q516 := RankCircuits.Cash.Proof.node q514 q499
                    let q517 := RankCircuits.Cash.Proof.leaf ⟨53571, 0, 2487759⟩ q483
                    have q518 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q515 q513 (@RankCircuits.Cash.Proof.aj ℝ q3 q516 q517)
                    have q519 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q494 q502) (RankCircuits.Cash.Proof.heqMul _ _ _ q507 q512) q518
                    have q520 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q522 := @RankCircuits.Cash.L.linkOne ℝ q3 RankCircuits.Cash.L.Rules.realLaw
                    have q523 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q524 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q523 (@RankCircuits.Cash.Proof.azl ℝ q3 q245)
                    have q525 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q526 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q277) q94
                    have q527 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q526 (@RankCircuits.Cash.Proof.normAtom ℝ q3 e.s) q251
                    have q528 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q529 := @RankCircuits.Cash.Proof.normNeg ℝ _ (Nat.cast e.d ^ 2 * e.s :) q245 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) q527 q528
                    have q530 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q3) q529 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q531 := And.left (And.right (And.right (Env.Valid.scales v)))
                    have q532 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q530 q531
                    have q533 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q534 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q244) (RankCircuits.Cash.Proof.leaf
                      ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q245 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q290 q533 q17
                    have q535 := RankCircuits.Cash.L.negD _ _ 5 q534 (RankCircuits.Cash.L.packD _ _ q532)
                    have q537 := fun (q521 : RankCircuits.Cash.L.D q253 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q249 q522 q524 (@RankCircuits.Cash.Proof.azr ℝ q3 q253) _ _ 6 _
                      (RankCircuits.Cash.L.refute _ _ q322) q525 q535 q521 rfl
                    have q538 := RankCircuits.Cash.L.negD _ _ _ q520 (RankCircuits.Cash.L.refute _ _ q537)
                    have q539 := @RankCircuits.Cash.L.unpackD ℝ q3 q247 RankCircuits.Cash.Proof.Kind.ge q538
                    have q540 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨17857, 0, 248775⟩) rfl
                    have q541 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 248775⟩) (⟨0, 17857, 248775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q246) rfl
                    have q542 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q539 q540 q541
                    have q543 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq RankCircuits.Cash.Proof.Kind.ge _ _ _ q519 q542 (@RankCircuits.Cash.Proof.left0 ℝ _ q516 q517 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q516 _)
                      (@RankCircuits.Cash.Proof.aj ℝ _ _ q517))
                    let q544 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 248775⟩ q246
                    have q545 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q544
                    let q546 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q544
                    let q547 := RankCircuits.Cash.Proof.node q473 q516
                    have q548 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q545 (@RankCircuits.Cash.Proof.aj ℝ q3 q473 q516) (@RankCircuits.Cash.Proof.aj ℝ q3 q546 q547)
                    let q549 := RankCircuits.Cash.Proof.node q546 q547
                    have q550 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q548 (@RankCircuits.Cash.Proof.aj ℝ q3 q470 q549)
                    have q551 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q517
                    have q552 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q470 q549) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                      (RankCircuits.Cash.Proof.leaf ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q517)
                    have q553 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q550 q551 q552
                    have q554 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q480 q543 q553
                    have q555 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q246 (⟨17857, 0, 248775⟩) (⟨0, 17857, 248775⟩) rfl
                    have q556 := @RankCircuits.Cash.Proof.left0 ℝ _ q337 q418 q544 RankCircuits.Cash.Proof.z q418 q555 (@RankCircuits.Cash.Proof.azl ℝ q3 q418)
                    have q557 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q418
                    have q558 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q556 q557
                    have q559 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q52 (⟨0, 17857, 248775⟩) (⟨17857, 0, 621939⟩) (⟨0, 53571, 1243879⟩) rfl
                    let q560 := RankCircuits.Cash.Proof.leaf ⟨0, 53571, 1243879⟩ q52
                    have q561 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q559 (@RankCircuits.Cash.Proof.aj ℝ q3 q514 q560)
                    let q562 := RankCircuits.Cash.Proof.node q514 q560
                    have q563 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q561 (@RankCircuits.Cash.Proof.aj ℝ q3 q473 q562)
                    let q564 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q418
                    let q565 := RankCircuits.Cash.Proof.node q473 q562
                    have q566 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q558 q563 (@RankCircuits.Cash.Proof.aj ℝ q3 q564 q565)
                    let q567 := RankCircuits.Cash.Proof.node q470 q336
                    have q568 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q336 q470) (@RankCircuits.Cash.Proof.aj ℝ q3 q567 q417)
                    let q569 := RankCircuits.Cash.Proof.node q567 q417
                    let q570 := RankCircuits.Cash.Proof.node q564 q565
                    have q571 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q568 q566 (@RankCircuits.Cash.Proof.aj ℝ q3 q569 q570)
                    have q572 := @RankCircuits.Cash.Proof.aj ℝ q3 q388 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    let q573 := RankCircuits.Cash.Proof.node q388 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q574 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q572 (@RankCircuits.Cash.Proof.aj ℝ q3 q387 q573)
                    let q575 := RankCircuits.Cash.Proof.node q387 q573
                    let q576 := RankCircuits.Cash.Proof.node q239 q517
                    have q577 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q574 (@RankCircuits.Cash.Proof.aj ℝ q3 q239 q517) (@RankCircuits.Cash.Proof.aj ℝ q3 q575 q576)
                    let q578 := RankCircuits.Cash.Proof.node q575 q576
                    have q579 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q569 q570) q578
                    have q580 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q571 q577 q579
                    have q582 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q47 (⟨17857, 0, 4975519⟩) (⟨0, 17857, 4975519⟩) rfl
                    have q583 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q104 (⟨17857, 0, 248775⟩) (⟨0, 17857, 248775⟩) rfl
                    have q584 := @RankCircuits.Cash.Proof.both ℝ _ q90 q111 q470 q336 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q582 q583 q17
                    have q585 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q123 (⟨0, 17857, 2487759⟩) (⟨17857, 0, 2487759⟩) rfl
                    have q586 := @RankCircuits.Cash.Proof.both ℝ _ q149 q130 q567 q417 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q584 q585 q17
                    have q587 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3097425805091530167639, 0, 45231999999999⟩ RankCircuits.Cash.Proof.eps)
                    have q588 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q586 q587
                    have q589 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q101 (⟨0, 17857, 124387⟩) (⟨17857, 0, 124387⟩) rfl
                    have q590 := @RankCircuits.Cash.Proof.right0 ℝ _ q448 q471 q112 RankCircuits.Cash.Proof.z q471 q589 (@RankCircuits.Cash.Proof.azl ℝ q3 q471)
                    have q591 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q136 (⟨17857, 0, 621939⟩) (⟨0, 17857, 621939⟩) rfl
                    have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q50 (⟨0, 17857, 4975519⟩) (⟨17857, 0, 4975519⟩) rfl
                    have q593 := @RankCircuits.Cash.Proof.both ℝ _ q145 q87 q498 q510 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q591 q592 q17
                    have q594 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q52 (⟨0, 17857, 4975519⟩) (⟨0, 53571, 1243879⟩) (⟨0, 232141, 4975519⟩) rfl
                    let q595 := RankCircuits.Cash.Proof.leaf ⟨0, 232141, 4975519⟩ q52
                    have q596 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q593 q594 (@RankCircuits.Cash.Proof.azl ℝ q3 q595)
                    have q597 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q590 q596 (@RankCircuits.Cash.Proof.aj ℝ q3 q471 q595)
                    have q598 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      (⟨0, 44686407876681, 452319⟩) (⟨0, 53571, 124387⟩) (⟨0, 491550488786331, 4975519⟩) rfl
                    have q599 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 491550488786331, 4975519⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q418
                    have q600 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q598 q599
                    let q601 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 491550488786331, 4975519⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q418
                    let q602 := RankCircuits.Cash.Proof.node q471 q595
                    have q603 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q600 q597 (@RankCircuits.Cash.Proof.aj ℝ q3 q601 q602)
                    have q604 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q588 q603 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q605 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨3097425805091530167639, 0, 45231999999999⟩ RankCircuits.Cash.Proof.eps)
                      (RankCircuits.Cash.Proof.node q601 q602)) q578
                    have q606 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q604 q605
                    let q609 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q358) 1 RankCircuits.Cash.Proof.eps
                    let q610 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q403 q60) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q609)
                    have q611 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q358
                    have q612 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q613 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q612 q62 q17
                    let q614 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q609
                    have q615 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q613 (@RankCircuits.Cash.Proof.azl ℝ q3 q614)
                    have q616 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q399 q56 q611 q196 (@RankCircuits.Cash.Proof.aj ℝ q3 q403 q60) q615
                    have q617 := @RankCircuits.Cash.L.weaken ℝ _ q358 1 3 rfl (RankCircuits.Cash.L.refute _ _ q373)
                    have q619 := fun (q608 : RankCircuits.Cash.L.D q610 3) => RankCircuits.Cash.L.orClash _ _ _ _ q616 q617 (@RankCircuits.Cash.L.negD ℝ _ q610 _ 3 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ q614 _ _ _
                      (@RankCircuits.Cash.Proof.both ℝ _ q403 q60 _ q53 _ _ _ q406 q326 q17) (@RankCircuits.Cash.Proof.cLeaf ℝ _ q609 _ _ (@Eq.refl Bool true)) q17) q608)
                    have q620 := @RankCircuits.Cash.L.unpackD ℝ q3 q610 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q619)
                    have q621 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨17857, 0, 4975519⟩) (⟨0, 17857, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q609) rfl
                    have q622 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519⟩) (⟨17857, 0, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q402) rfl
                    have q623 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519⟩) (⟨17857, 0, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    have q624 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q622 q623 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q625 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 4975519⟩ q402
                    let q626 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 4975519⟩ q52
                    have q627 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node q625 q626) (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 4975519⟩ q609)
                    have q628 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q624 q621 q627
                    have q629 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q609 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q630 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q609 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q631 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q609) q349 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q609) RankCircuits.Cash.Proof.z q349 q630
                      (@RankCircuits.Cash.Proof.azl ℝ q3 q349)
                    have q632 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q611 q347 q198 q629 q631
                    have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q344 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q634 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q630 q633 q17
                    have q635 := RankCircuits.Cash.L.negD _ _ 4 q634 (RankCircuits.Cash.L.packD _ _ q632)
                    have q636 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q609) rfl
                    have q637 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q344) rfl
                    have q638 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q636 q637 (@RankCircuits.Cash.Proof.aj ℝ _ q614 _)
                    have q639 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q398 q638 q635
                    have q640 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q614 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q344)) RankCircuits.Cash.Proof.Kind.eq q639
                    have q641 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17857, 0, 4975519⟩) (⟨17857, 0, 4975519⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q609) rfl
                    have q642 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨17857, 0, 4975519⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q344) rfl
                    have q643 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q641 q642 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q644 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨50000000, 0, 34657358⟩) rfl
                    have q645 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                    have q646 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q647 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q645 q646
                    have q648 := RankCircuits.Cash.L.packD _ _ (RankCircuits.Cash.L.log2Lower _ _ q5 q647)
                    have q649 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q645 q25 q17
                    have q650 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) q34 rfl
                    have q651 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
                    have q652 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q650 q651 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q653 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q644 q652 (RankCircuits.Cash.L.negD _ _ 1 q649 q648)
                    have q654 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                    have q655 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q290 q654 q17
                    have q656 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨50000000, 0, 34657358⟩
                      (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) RankCircuits.Cash.Proof.Kind.gt
                      (RankCircuits.Cash.L.negD _ _ _ q655 q653)
                    have q657 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3097425805091530167639, 0, 45231999999999⟩) (⟨0, 3097425805091530167639, 45231999999999⟩) q34 rfl
                    have q658 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3097425805091530167639, 0, 45231999999999⟩) (⟨983100987470131, 0, 9951039⟩) q20 rfl
                    have q659 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q657 q658 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q660 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q656 q40 q659
                    have q661 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q640 q643) q660 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                    have q662 := @RankCircuits.Cash.Proof.ajs ℝ q3 q625 (RankCircuits.Cash.Proof.leaf ⟨983100987470131, 0, 9951039⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    let q663 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨983100987470131, 0, 9951039⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q625
                    have q664 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q662 (@RankCircuits.Cash.Proof.aj ℝ q3 q663 q626)
                    let q665 := RankCircuits.Cash.Proof.node q663 q626
                    have q666 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 3097425805091530167639, 45231999999999⟩ RankCircuits.Cash.Proof.eps) q665
                    have q667 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q664 q666
                    have q668 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q609 (⟨0, 17857, 4975519⟩) (⟨17857, 0, 4975519⟩) rfl
                    let q669 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q344
                    have q670 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q668 (@RankCircuits.Cash.Proof.azl ℝ q3 q669)
                    have q671 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3097425805091530167639, 45231999999999⟩ RankCircuits.Cash.Proof.eps) q665) q669
                    have q672 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q667 q670 q671
                    have q673 := RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q620 q628) q661 q672
                    let q675 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q172) 1 RankCircuits.Cash.Proof.eps
                    let q676 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 2⟩ q675) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 2⟩ q165))
                    have q677 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q172
                    have q678 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 7⟩) (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                    have q679 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q522 q267 q169 q187 q678 q314
                    let q680 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q675
                    have q681 := @RankCircuits.Cash.Proof.ajs ℝ q3 q680 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q682 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨3, 0, 0⟩)
                      (⟨0, 3, 0⟩) rfl
                    have q683 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q675 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q684 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                    have q685 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q683 (@RankCircuits.Cash.Proof.azl ℝ q3 q684)
                    have q686 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q682 q685 (@RankCircuits.Cash.Proof.azl ℝ q3 q684)
                    have q687 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q677 q679 q168 q170 q681 q686
                    have q688 := @RankCircuits.Cash.L.weaken ℝ _ q172 1 3 rfl (RankCircuits.Cash.L.refute _ _ q185)
                    have q689 := RankCircuits.Cash.L.posScaleD _ _ _ _ q169 q170 q688
                    have q690 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) q20 rfl
                    have q691 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q675) rfl
                    have q692 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                    have q693 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q691 q692 (@RankCircuits.Cash.Proof.aj ℝ _ _ q684)
                    let q694 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q675
                    have q695 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node q694 q684)
                    have q696 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q690 q693 q695
                    have q699 := fun (q674 : RankCircuits.Cash.L.D q676 3) => have q697 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q298 q696 q674 :); (RankCircuits.Cash.L.orClash _ _ _ _ q687 q689 q697 :)
                    have q700 := @RankCircuits.Cash.L.unpackD ℝ q3 q676 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q699)
                    have q701 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨53571, 0, 9951039⟩) (⟨53571, 0, 9951039⟩) q20 rfl
                    have q702 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨53571, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q675) rfl
                    have q703 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 2⟩) (⟨53571, 0, 9951039⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q165) rfl
                    have q704 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q702 q703 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q705 := RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q165
                    have q706 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨53571, 0, 9951039⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q675) q705)
                    have q707 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q701 q704 q706
                    let q709 := RankCircuits.Cash.Proof.node q456 (RankCircuits.Cash.Proof.node q348 q694)
                    have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q455 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q711 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q342) q680 q348 RankCircuits.Cash.Proof.z q680 q350 (@RankCircuits.Cash.Proof.azl ℝ q3 q680)
                    have q712 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q710 q711 (@RankCircuits.Cash.Proof.azl ℝ q3 q680)
                    have q713 := RankCircuits.Cash.L.prodLinked _ _ _ _ _ _ _ _ q346 q452 q677 q174 (@RankCircuits.Cash.Proof.ajs ℝ q3 q348 q456) q712
                    have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q342 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q715 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q714 q683 q17
                    have q716 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q459 q715 q17
                    have q718 := fun (q708 : RankCircuits.Cash.L.D q709 3) => RankCircuits.Cash.L.orClash _ _ _ _ q713 q688 (RankCircuits.Cash.L.negD _ _ _ q716 q708)
                    have q719 := @RankCircuits.Cash.L.unpackD ℝ q3 q709 RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.L.refute _ _ q718)
                    have q720 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 9951039⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q455) rfl
                    have q721 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 17857, 9951039⟩) (⟨0, 17857, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q342) rfl
                    have q722 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 17857, 9951039⟩) (⟨17857, 0, 9951039⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q675) rfl
                    have q723 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q721 q722 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    let q724 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q455
                    let q725 := RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q342
                    have q726 := @RankCircuits.Cash.Proof.aj ℝ q3 q724 (RankCircuits.Cash.Proof.node q725 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q675))
                    have q727 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q720 q723 q726
                    have q728 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨53571, 0, 9951039⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q724
                    have q729 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q675 (⟨0, 17857, 9951039⟩) (⟨17857, 0, 9951039⟩) rfl
                    have q730 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 9951039⟩ q675) q705 (RankCircuits.Cash.Proof.leaf ⟨17857, 0, 9951039⟩ q675) RankCircuits.Cash.Proof.z q705 q729
                      (@RankCircuits.Cash.Proof.azl ℝ q3 q705)
                    have q731 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q730 (@RankCircuits.Cash.Proof.aj ℝ q3 q725 q705)
                    have q732 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨53571, 0, 9951039⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q724) (RankCircuits.Cash.Proof.node q725 q705)
                    have q733 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q728 q731 q732
                    have q734 := RankCircuits.Cash.Proof.hadd _ _ _ _ _ (RankCircuits.Cash.Proof.heqMul _ _ _ q700 q707) (RankCircuits.Cash.Proof.heqMul _ _ _ q719 q727) q733
                    have q735 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q52 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q736 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q737 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q52) q486 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q52) RankCircuits.Cash.Proof.z q486 q736 (@RankCircuits.Cash.Proof.azl ℝ q3 q486)
                    have q738 := RankCircuits.Cash.L.sqLinked _ _ _ _ _ _ q56 q485 q71 q735 q737
                    have q739 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q483 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q740 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q736 q739 q17
                    have q741 := RankCircuits.Cash.L.negD _ _ 4 q740 (RankCircuits.Cash.L.packD _ _ q738)
                    have q742 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    have q743 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q483) rfl
                    have q744 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q742 q743 (@RankCircuits.Cash.Proof.aj ℝ _ q60 _)
                    have q745 := RankCircuits.Cash.L.posScaleD _ _ _ 4 q398 q744 q741
                    have q746 := @RankCircuits.Cash.L.unpackD ℝ q3 (RankCircuits.Cash.Proof.node q60 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ q483)) RankCircuits.Cash.Proof.Kind.eq q745
                    have q747 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨53571, 0, 1243879⟩) (⟨53571, 0, 1243879⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q52) rfl
                    have q748 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨53571, 0, 1243879⟩) (⟨0, 53571, 2487759⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q483) rfl
                    have q749 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q747 q748 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q750 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.eq _ _ _ _ q734 (RankCircuits.Cash.Proof.heqMul _ _ _ q746 q749) (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                      (@RankCircuits.Cash.Proof.left1 ℝ _ _ q724 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q724 _) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.left1 ℝ _ q725 q705 _ _ _
                      (@RankCircuits.Cash.Proof.aj ℝ _ q705 _) (@RankCircuits.Cash.Proof.aj ℝ _ q725 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
                    have q751 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      (⟨983100987470131, 0, 9951039⟩) (⟨53571, 0, 9951039⟩) (⟨491550493761851, 0, 4975519⟩) rfl
                    have q752 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨491550493761851, 0, 4975519⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q625
                    have q753 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q751 q752
                    have q754 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 q52 (⟨17857, 0, 4975519⟩) (⟨53571, 0, 1243879⟩) (⟨232141, 0, 4975519⟩) rfl
                    let q755 := RankCircuits.Cash.Proof.leaf ⟨232141, 0, 4975519⟩ q52
                    have q756 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q754 (@RankCircuits.Cash.Proof.aj ℝ q3 q724 q755)
                    let q757 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨491550493761851, 0, 4975519⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q625
                    let q758 := RankCircuits.Cash.Proof.node q724 q755
                    have q759 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q753 q756 (@RankCircuits.Cash.Proof.aj ℝ q3 q757 q758)
                    let q760 := RankCircuits.Cash.Proof.node q757 q758
                    have q761 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 3097425805091530167639, 45231999999999⟩ RankCircuits.Cash.Proof.eps) q760
                    have q762 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q759 q761
                    let q763 := RankCircuits.Cash.Proof.node q725 q669
                    let q764 := RankCircuits.Cash.Proof.node q705 (RankCircuits.Cash.Proof.leaf ⟨0, 53571, 2487759⟩ q483)
                    have q765 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q3 q669 q725) (@RankCircuits.Cash.Proof.aj ℝ q3 q763 q764)
                    have q766 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 3097425805091530167639, 45231999999999⟩ RankCircuits.Cash.Proof.eps) q760)
                      (RankCircuits.Cash.Proof.node q763 q764)
                    have q767 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q762 q765 q766
                    have q768 := RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q673 q750 q767
                    have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨3097425805091530167639, 0, 45231999999999⟩) (⟨0, 3097425805091530167639, 45231999999999⟩) rfl
                    have q770 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q455 (⟨17857, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) rfl
                    have q771 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q52 (⟨0, 232141, 4975519⟩) (⟨232141, 0, 4975519⟩) rfl
                    have q772 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q770 q771 q17
                    have q773 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                      (⟨0, 491550488786331, 4975519⟩) (⟨491550493761851, 0, 4975519⟩) (⟨1, 0, 0⟩) rfl
                    have q774 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q402 (⟨0, 17857, 4975519⟩) (⟨17857, 0, 4975519⟩) rfl
                    have q775 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q773 q774 (@RankCircuits.Cash.Proof.azr ℝ _ _)
                    have q776 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q777 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q775 q772 q776
                    have q778 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q769 q777 q646
                    have q779 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q342 (⟨17857, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) rfl
                    have q780 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q344 (⟨17857, 0, 9951039⟩) (⟨0, 17857, 9951039⟩) rfl
                    have q781 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q782 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q780 q781
                    have q783 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q779 q782 q781
                    have q784 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q165 (⟨0, 17857, 9951039⟩) (⟨17857, 0, 9951039⟩) rfl
                    have q785 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q483 (⟨53571, 0, 2487759⟩) (⟨0, 53571, 2487759⟩) rfl
                    have q786 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q784 q785 q17
                    have q787 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 17857, 124387⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨125, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q788 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q783 q786 q787
                    have q789 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q778 q788 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q792 := fun (q1 : (¬e.eps * e.s ^ 50 ≤ e.eps * e.s ^ 10 / 8 :)) => have q214 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q213 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                      have q218 := (RankCircuits.Cash.L.negD _ _ 1 q217 (RankCircuits.Cash.L.packD _ _ q214) :); have q222 := (RankCircuits.Cash.L.posScaleD _ _ _ 2 q187 q221 q218 :);
                      have q229 := (RankCircuits.Cash.L.posScaleD _ _ _ 1 q169 q228 (RankCircuits.Cash.L.negD _ _ _ q225 q222) :); have q234 := (fun (q158 : RankCircuits.Cash.L.D q166 6) =>
                      RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q167 q168 q230 q232 _ _ _ _ (@RankCircuits.Cash.L.topD ℝ q3 q160) q186 q229 q158 (@Eq.refl Bool true) :);
                      have q235 := (@RankCircuits.Cash.L.unpackD ℝ q3 q166 RankCircuits.Cash.Proof.Kind.gt (RankCircuits.Cash.L.refute _ _ q234) :); have q242 := (RankCircuits.Cash.Proof.hmul _ _ _ _ _ q235 q236 q241 :);
                      have q437 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.eq _ _ _ q242 q427 q436 :);
                      have q581 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q437 q554 q580 :);
                      have q607 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q157 q581 q606 :);
                      have q790 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q607 q768 q789 :);
                      have q791 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q29 q790 (@RankCircuits.Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q17) :);
                      (RankCircuits.Cash.Proof.hfalse q791 :)
                    exact Classical.byContradiction q792)

end Panel
namespace Pack

variable (M : Pack e S) {U : Type} [Finite U] (h : U → ℝ)

abbrev prob := activation e S M.out.table h
abbrev grp := Canon.group (M.prob h)

def gx (k : M.K) (i : (M.A k).I) (j : (M.A k).J) (d : U) : (M.grp h).X :=
  ⋃ x ∈ (M.A k).X i j, Canon.x (M.prob h) (x,d)

def gy (k : M.K) (r : (M.A k).R) (i : (M.A k).I) (u : (M.A k).T) : (M.grp h).Y :=
  ⋃ y ∈ (M.A k).Y r i u, Canon.y (M.prob h) y

def gz (k : M.K) (r : (M.A k).R) (j : (M.A k).J) (d : U) : (M.grp h).Z :=
  ⋃ z ∈ (M.A k).Z r j, Canon.z (M.prob h) (z,d)

/-- ACT block for one panel and tile, with lanes indexed by pairs
(panel copy, repetition). Tag-0 recentering depends on repetition. -/
def block (k : M.K) (u : (M.A k).T) : Block (M.grp h) where
  I := (M.A k).I
  R := (M.A k).R
  J := (M.A k).Pairs u × U
  x i j := M.gx h k i j.1.val j.2
  y r i := M.gy h k r i u
  z r j := M.gz h k r j.1.val j.2
  t := (M.A k).t
  C j := (M.A k).C j.1.val (h j.2)
  D := (M.A k).D u
  w := (M.A k).width
  Rx := Frame.radius e (M.A k).z
  Ry := Frame.radius e ((M.A k).t * (M.A k).z)
  χ := (M.A k).chi
  fx _ j p := (M.A k).fx j.1.val (ballast p)
  fy _ _ q := (M.A k).fy u (ballast q)
  fz _ j p := (M.A k).fz j.1.val (ballast p)

/-- The certificate from activation panels (`cert_valid` in Housing/Cert). -/
def cert : Cert (M.prob h) where
  G := M.grp h
  s := actSpec e
  Key := (k : M.K) × (M.A k).T
  B i := M.block h i.1 i.2

end Pack
end OAI.NumberTheory.EllipticRank.Housing
