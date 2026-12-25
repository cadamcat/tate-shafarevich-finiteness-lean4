-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Game
public import OAI.NumberTheory.RankCircuits.Sharp.Half

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real NumberField Encoder

variable {K : Type} [Field K] {Ω : Type}

/-- A range bound with finite vocabulary. -/
structure Width (z : Zoom K) (w : ℝ) (x : Ω → K) : Prop where
  finite : (Set.range x).Finite
  integral i : z.integral (x i)
  norm i σ : z.active σ → ‖σ (x i)‖ ≤ exp w

namespace Encoder.Zoom

def ring (z : Zoom K) : Subring K :=
  match z with
  | .wide => (integralClosure ℤ K).toSubring
  | .focus _ => Half.ring K

lemma mem_ring {z : Zoom K} {x : K} : x ∈ z.ring ↔ z.integral x := by
  cases z with
  | wide =>
    exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.property⟩
  | focus => exact Iff.rfl

end Encoder.Zoom



namespace Width

variable {z : Zoom K} {x y : Ω → K} {a b c : ℝ}

def ring (z : Zoom K) (Ω : Type) : Subring (Ω → K) where
  carrier := {x | (Set.range x).Finite ∧ ∀ i, x i ∈ z.ring}
  zero_mem' := ⟨Set.finite_range_const, fun _ => z.ring.zero_mem⟩
  one_mem' := ⟨Set.finite_range_const, fun _ => z.ring.one_mem⟩
  add_mem' {x y} hx hy :=
    ⟨(hx.1.add hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.add_mem (hx.2 i) (hy.2 i)⟩
  mul_mem' {x y} hx hy :=
    ⟨(hx.1.mul hy.1).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.mul_mem (hx.2 i) (hy.2 i)⟩
  neg_mem' {x} hx :=
    ⟨(hx.1.image Neg.neg).subset (by rintro _ ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩),
      fun i => z.ring.neg_mem (hx.2 i)⟩

lemma mem (h : Width z a x) : x ∈ ring z Ω :=
  ⟨h.finite,fun i => Zoom.mem_ring.mpr (h.integral i)⟩


lemma build (h : x ∈ ring z Ω)
    (e : ∀ i σ, z.active σ → ‖σ (x i)‖ ≤ exp a) : Width z a x :=
  ⟨h.1,fun i => Zoom.mem_ring.mp (h.2 i),e⟩

lemma mono (h : Width z a x) (e : a ≤ b) : Width z b x :=
  build h.mem (fun i σ hσ => (h.norm i σ hσ).trans (exp_le_exp.mpr e))

lemma zero : Width z a (0 : Ω → K) :=
  build (ring _ _).zero_mem (fun i _ _ => by simpa using (exp_pos a).le)

lemma one : Width z 0 (1 : Ω → K) :=
  build (ring _ _).one_mem (by simp)

lemma neg (h : Width z a x) : Width z a (-x) :=
  build ((ring ..).neg_mem h.mem) (fun i σ hσ => by simpa using h.norm i σ hσ)

lemma mul (h : Width z a x) (g : Width z b y) : Width z (a+b) (x*y) := by
  refine build ((ring ..).mul_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.mul_apply,map_mul,norm_mul,exp_add]
  exact mul_le_mul (h.norm i σ hσ) (g.norm i σ hσ) (norm_nonneg _) (exp_pos _).le

lemma plus (h : Width z a x) (g : Width z b y) (e : exp a + exp b ≤ exp c) :
    Width z c (x+y) := by
  refine build ((ring ..).add_mem h.mem g.mem) ?_
  intro i σ hσ
  rw [Pi.add_apply,map_add]
  exact (norm_add_le ..).trans ((add_le_add (h.norm i σ hσ) (g.norm i σ hσ)).trans e)


lemma add (h : Width z a x) (g : Width z a y) : Width z (a+1) (x+y) :=
  h.plus g (by rw [← two_mul]; (set_option backward.isDefEq.respectTransparency false in
                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q3 := a + 1
                                let q4 := rexp q3
                                let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                let q7 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                let q9 := Cash.Proof.pre (rexp a) 1 Cash.Proof.eps
                                let q10 := Cash.Proof.leaf ⟨2, 0, 0⟩ q9
                                let q11 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
                                have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                                have q14 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q13 (@Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9))
                                have q15 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp q3))
                                have q16 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q9) rfl
                                have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 2) (@Cash.Proof.normAtom ℝ q6 (rexp a)) q16
                                let q18 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                have q19 := @Cash.Proof.cLeaf ℝ q6 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q19
                                have q21 := @Cash.Proof.aj ℝ q6 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q18)
                                have q23 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q9) rfl
                                have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q18) rfl
                                have q25 := Cash.Proof.mulL _ _ _ _ _ _ q23 q24 (@Cash.Proof.aj ℝ _ _ _)
                                have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q18) rfl
                                have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (log q4))
                                have q30 := @Cash.Proof.cLeaf ℝ q6 q18 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q31 := Cash.Proof.left1 _ _ _ _ _ q30 (@Cash.Proof.azr ℝ q6 q10)
                                have q32 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                have q34 := Cash.Proof.left0 _ _ _ _ _ q32 (@Cash.Proof.azl ℝ q6 q33)
                                have q35 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q36 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                let q37 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                have q38 := @Cash.Proof.both ℝ _ q8 q12 q37 q33 Cash.Proof.z Cash.Proof.z Cash.Proof.z q35 q36 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q42 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                have q43 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                have q44 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q45 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                have q46 := Cash.L.log2Upper _ _ q43 (Cash.Proof.left1 _ _ _ _ _ q44 q45)
                                have q47 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                have q48 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                have q49 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q48 rfl
                                have q50 := Cash.Proof.mulL _ _ _ _ _ _ q47 q49 (@Cash.Proof.aj ℝ _ _ _)
                                have q51 := Cash.L.posScaleD _ _ _ 1 q42 q50 (Cash.L.packD _ _ q46)
                                have q52 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q51
                                have q53 := @Cash.Proof.hpos ℝ q6 (⟨1063470849632879, 0, 49999999⟩) rfl
                                have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨1063470849632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                have q55 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1063470849632879, 0, 49999999⟩) (⟨0, 30685282, 0⟩) q48 rfl
                                have q56 := Cash.Proof.mulL _ _ _ _ _ _ q54 q55 (@Cash.Proof.aj ℝ _ _ _)
                                have q57 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                have q58 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                have q59 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                have q60 := Cash.L.log2Lower _ _ q43 (Cash.Proof.left0 _ _ _ _ _ q58 q59)
                                have q61 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q62 := Cash.Proof.both _ _ _ _ _ _ _ q58 q61 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q63 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                have q64 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q48 rfl
                                have q65 := Cash.Proof.mulL _ _ _ _ _ _ q63 q64 (@Cash.Proof.aj ℝ _ _ _)
                                have q66 := Cash.L.posScaleD _ _ _ 2 q57 q65 (Cash.L.negD _ _ 1 q62 (Cash.L.packD _ _ q60))
                                have q67 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q68 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q70 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                  ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q69 q66)
                                have q71 := @Cash.Proof.hpos ℝ q6 (⟨1063470799632879, 0, 49999999⟩) rfl
                                have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                have q73 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1063470799632879, 0, 49999999⟩) (⟨30685281, 0, 0⟩) q48 rfl
                                have q74 := Cash.Proof.mulL _ _ _ _ _ _ q72 q73 (@Cash.Proof.aj ℝ _ _ _)
                                have q75 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1063470849632879, 0, 49999999⟩) (⟨0, 1063470799632879, 49999999⟩) (⟨1, 0, 0⟩) rfl
                                have q76 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30685282, 0⟩) (⟨30685281, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.aj ℝ _ _ _)
                                have q78 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q52 q53 q56) (Cash.Proof.hmul _ _ _ _ _ q70 q71 q74) q77
                                let q80 := Cash.Proof.pre (log (rexp a)) 1 Cash.Proof.eps
                                let q81 := Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                                let q82 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q12 q81)
                                have q83 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp a)) (@Cash.Proof.normAtom ℝ q6 (log (rexp a)))
                                have q84 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q81
                                have q85 := @Cash.Proof.cLeaf ℝ q6 q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                have q86 := @Cash.Proof.left1 ℝ _ q33 (Cash.Proof.leaf ⟨0, 1, 0⟩ q80) q81 Cash.Proof.z q33 q85 (@Cash.Proof.azr ℝ q6 q33)
                                have q87 := Cash.Proof.both _ _ _ _ _ _ _ q44 q86 (@Cash.Proof.azl ℝ q6 q33)
                                have q88 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q43 q83 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q10) q16 q84 q87
                                have q89 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q90 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q9)
                                have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (rexp a)) q89 q90
                                have q92 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q91 (And.left (Cash.L.Rules.exp a))
                                have q93 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q13 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q92))
                                have q94 := @Cash.Proof.cLeaf ℝ q6 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q95 := Cash.Proof.both _ _ _ _ _ _ _ q36 q94 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q96 := Cash.Proof.both _ _ _ _ _ _ _ q61 q95 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q98 := fun (q79 : Cash.L.D q82 3) => Cash.L.orClash _ _ _ _ q88 q93 (Cash.L.negD _ _ _ q96 q79)
                                have q99 := @Cash.L.unpackD ℝ q6 q82 Cash.Proof.Kind.eq (Cash.L.refute _ _ q98)
                                have q100 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ q37 _ (@Cash.Proof.normAdd ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normOne ℝ _)
                                  (@Cash.Proof.ajs ℝ _ _ _)) (@Cash.Proof.normNeg ℝ _ _ q8 q37 (@Cash.Proof.normAtom ℝ q6 (log q4)) q35) (@Cash.Proof.left0 ℝ _ _ _ q37 _ _ (@Cash.Proof.aj ℝ _ _ q37) (@Cash.Proof.aj ℝ _ _ _))) (And.right
                                  (Cash.L.Rules.exp q3))
                                have q101 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre a 1 Cash.Proof.eps)
                                have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q101 rfl
                                have q103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                have q104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q7) (@Eq.refl Bool true)
                                have q105 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8
                                let q106 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8
                                have q107 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8 q106 q103 q104 q105
                                have q108 := @Cash.Proof.aj ℝ q6 q106 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps))
                                have q109 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q100)) (Cash.Proof.mulL _ _ _ _ _ _ q107 q102 q108)
                                have q110 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ a _ _ _ _ (@Cash.Proof.normAtom ℝ _ a) (@Cash.Proof.normNeg ℝ _ _ q81 _ (@Cash.Proof.normAtom ℝ q6 (log (rexp a))) q94)
                                  (@Cash.Proof.aj ℝ _ _ _)) (And.right (Cash.L.Rules.exp a))
                                have q111 := Cash.Proof.hadd _ _ _ _ _ q109 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q110)) (@Cash.Proof.left1 ℝ _ q106 _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _
                                  (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ q106 _))
                                have q112 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q99 q111 (@Cash.Proof.both ℝ _ _ _ q106 _ _ q12 _ (@Cash.Proof.ajs ℝ _ _ q106) (@Cash.Proof.left1 ℝ _ q12 q81 _ _ q12 q94 (@Cash.Proof.azr ℝ _ q12))
                                  (@Cash.Proof.aj ℝ _ _ q12))
                                have q113 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q8 q67 (@Cash.Proof.azl ℝ q6 q8)
                                have q114 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q106
                                  (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q8 Cash.Proof.z q8 q113 q44 (@Cash.Proof.azr ℝ q6 q8)
                                have q115 := Cash.Proof.right0 _ _ _ _ _ q114 (@Cash.Proof.aj ℝ q6 q8 q12)
                                have q116 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q78 q112 q115
                                have q117 := @Cash.Proof.cLeaf ℝ q6 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                have q118 := Cash.Proof.both _ _ _ _ _ _ _ q32 q117 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                have q120 := fun (q1 : ¬2 * rexp a ≤ q4) => have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q17 q20 q21) (Cash.Proof.negLE _ _ _ q1) :);
                                  have q26 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q25 (Cash.L.packD _ _ q22) :); have q28 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl)
                                  (Cash.Proof.mulL _ _ _ _ _ _ q13 q27 q21) q26 :); have q40 := (fun (q5 : Cash.L.D (Cash.Proof.node q8 q12) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                  (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q10) q29 q31 q34 _ 1 _ 6 q14 (Cash.L.packD _ _ q15) q28 (Cash.L.negD _ _ _ q38 q5) (@Eq.refl Bool true) :); have q41 := (@Cash.L.unpackD ℝ q6
                                  (Cash.Proof.node q37 q33) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q38 (Cash.L.refute _ _ q40)) :); have q119 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q41 q116 q118 :); (Cash.Proof.hfalse q119 :)
                                exact Classical.byContradiction q120))

lemma sub (h : Width z a x) (g : Width z a y) : Width z (a+1) (x-y) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma const_mem {c : K} (h : z.integral c) : (fun _ => c) ∈ ring z Ω :=
  ⟨Set.finite_range_const,fun _ => Zoom.mem_ring.mpr h⟩

lemma const {c : K} (h : z.Bound a c) : Width z a (fun _ : Ω => c) :=
  ⟨Set.finite_range_const,fun _ => h.integral,fun _ => h.norm⟩

lemma smul (h : Width z a x) {c : K} (hc : z.Bound b c) : Width z (b+a) (c • x) :=
  (const hc).mul h

lemma smul_mem (h : Width z a x) {c : K} (hc : z.integral c) :
    c • x ∈ ring z Ω :=
  (ring ..).mul_mem (const_mem hc) h.mem

lemma total {I : Type} {x : I → Ω → K} {s : Finset I}
    (h : ∀ i ∈ s, x i ∈ ring z Ω)
    (g : ∀ t σ, z.active σ → ∑ i ∈ s, ‖σ (x i t)‖ ≤ exp a) :
    Width z a (∑ i ∈ s, x i) := by
  refine build ((ring z Ω).sum_mem h) ?_
  intro t σ hσ
  rw [Finset.sum_apply,map_sum]
  exact (norm_sum_le ..).trans (g t σ hσ)

lemma sum {I : Type} {x : I → Ω → K} {s : Finset I}
    (h : ∀ i ∈ s, Width z a (x i)) (e : s.card ≤ exp (b-a)) :
    Width z b (∑ i ∈ s, x i) := by
  refine total (fun i hi => (h i hi).mem) ?_
  intro t σ hσ
  refine (Finset.sum_le_sum (fun i hi => (h i hi).norm t σ hσ)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Finset.card s)
   let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q5 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
   let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   let q9 := rexp (b - a)
   let q10 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨0, 1, 0⟩ q10
   let q12 := Cash.Proof.node q8 q11
   have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q15 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps))
   have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) q14 q15
   have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (And.left (Cash.L.Rules.exp a))
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps))
   let q20 := Cash.Proof.pre (rexp b) 1 Cash.Proof.eps
   have q21 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q4 q19)
   have q23 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) q14 q23
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (And.left (Cash.L.Rules.exp b))
   have q26 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q26) rfl
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (rexp a)) q27
   have q29 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) q29
   have q31 := @Cash.Proof.aj ℝ q4 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ q20)
   have q33 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) (@Cash.Proof.normAtom ℝ q4 (log (rexp b)))
   let q34 := Cash.Proof.pre (log (rexp b)) 1 Cash.Proof.eps
   have q35 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q36 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
   have q38 := Cash.Proof.left1 _ _ _ _ _ q35 (@Cash.Proof.azr ℝ q4 q37)
   let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   let q40 := Cash.Proof.node q37 q39
   have q45 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q45
   have q47 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
   have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q9) q46 q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 e
   have q50 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q51 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q50 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   have q55 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := Cash.Proof.both _ _ _ _ _ _ _ q55 q56 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q61 := @Cash.Proof.cLeaf ℝ q4 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp b))) q61
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q62 (@Cash.Proof.aj ℝ q4 q60 q39)
   have q64 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q63 (And.right (Cash.L.Rules.exp b))
   have q65 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre b 1 Cash.Proof.eps)
   have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q65 rfl
   have q67 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q34) rfl
   have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj ℝ _ _ _)
   have q69 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q64)) q68
   let q70 := Cash.Proof.pre (log (rexp a)) 1 Cash.Proof.eps
   have q71 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q72 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp a))) q71
   let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   let q74 := Cash.Proof.leaf ⟨0, 1, 0⟩ q70
   have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q72 (@Cash.Proof.aj ℝ q4 q73 q74)
   have q76 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q75 (And.right (Cash.L.Rules.exp a))
   have q77 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre a 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q77
   let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre a 1 Cash.Proof.eps)
   have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q78 (@Cash.Proof.aj ℝ q4 q60 q79)
   have q81 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q9)) q81
   let q83 := Cash.Proof.node q79 q11
   have q84 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q79 q11) (@Cash.Proof.aj ℝ q4 q60 q83)
   have q85 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q82 q84) (And.right (Cash.L.Rules.exp (b - a)))
   have q86 := @Cash.Proof.right0 ℝ _ q79 q11 q73 Cash.Proof.z q11 q77 (@Cash.Proof.azl ℝ q4 q11)
   let q87 := Cash.Proof.node q11 q74
   have q88 := @Cash.Proof.left0 ℝ _ q73 q74 q83 q11 q87 q86 (@Cash.Proof.aj ℝ q4 q11 q74)
   have q89 := Cash.Proof.right1 _ _ _ _ _ q88 (@Cash.Proof.aj ℝ q4 q60 q87)
   have q90 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q76)) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q85)) q89
   let q92 := Cash.Proof.node q58 q74
   let q93 := Cash.Proof.node q37 q92
   have q94 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) (@Cash.Proof.normAtom ℝ q4 (log (rexp a)))
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q70
   have q96 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := @Cash.Proof.cLeaf ℝ q4 q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
   let q99 := Cash.Proof.node q8 q95
   have q100 := @Cash.Proof.left1 ℝ _ q37 q92 q99 Cash.Proof.z q37 q98 (@Cash.Proof.azr ℝ q4 q37)
   have q101 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q94 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q27 (@Cash.Proof.aj ℝ q4 q8 q95) q100
   have q105 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q36) (@Eq.refl Bool true)
   have q106 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q7) rfl
   have q107 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q70) rfl
   have q108 := Cash.Proof.mulL _ _ _ _ _ _ q106 q107 (@Cash.Proof.aj ℝ q4 q8 q95)
   have q109 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q99
   have q116 := @Cash.Proof.right0 ℝ _ q95 q39 q74 Cash.Proof.z q39 q97 (@Cash.Proof.azl ℝ q4 q39)
   let q117 := Cash.Proof.node q12 q39
   have q118 := @Cash.Proof.both ℝ _ q11 q74 q8 (Cash.Proof.node q95 q39) q12 q39 q117 (@Cash.Proof.ajs ℝ q4 q11 q8) q116 (@Cash.Proof.aj ℝ q4 q12 q39)
   have q119 := Cash.Proof.left1 _ _ _ _ _ q118 (@Cash.Proof.aj ℝ q4 q60 q117)
   have q123 := fun (q1 : ¬q2 * rexp a ≤ rexp b) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q30 q31) (Cash.Proof.negLE _ _ _ q1) :); have q42 := (fun (q18 : Cash.L.D q19 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q33 q22 q38 _ 1 1 _ q18 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q32) (@Cash.L.topD ℝ q4 q40) (@Eq.refl Bool true) :); have q44 := (fun
     (q13 : Cash.L.D q6 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q5 _ _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _ q13 (Cash.L.packD _ _ q17) (Cash.L.refute _ _ q42) rfl :);
     have q54 := (fun (q3 : Cash.L.D q12 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ q9 _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.Proof.left1 ℝ _ q6 _ _ _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 q11 _ _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) _ _ 6 _ (Cash.L.refute _ _ q44)
     (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q52 (Cash.L.packD _ _ q49)) q3 rfl :); have q59 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q58 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q57
     (Cash.L.refute _ _ q54)) :); have q102 := (@Cash.L.weaken ℝ _ q19 1 3 rfl (Cash.L.refute _ _ q42) :); have q103 := (fun (q91 : Cash.L.D q93 3) => Cash.L.orClash _ _ _ _ q101 q102 q91 :);
     have q104 := (@Cash.L.unpackD ℝ q4 q93 Cash.Proof.Kind.eq (Cash.L.refute _ _ q103) :); have q110 := (Cash.Proof.heqMul _ _ _ q104 (Cash.Proof.mulL _ _ _ _ _ _ q105 q108 q109) :); have q113 := (fun (q111 : Cash.L.D q40 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q19) q33 q22 q38 _ 1 1 _ (@Cash.L.topD ℝ q4 q19) (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q32) q111 rfl :);
     have q114 := (@Cash.L.unpackD ℝ q4 q40 Cash.Proof.Kind.gt (Cash.L.refute _ _ q113) :); have q115 := (Cash.Proof.hadd _ _ _ _ _ q110 q114 (@Cash.Proof.both ℝ _ _ q99 q37 q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q36 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.left1 ℝ _ q8 q95 q39 _ _ (@Cash.Proof.aj ℝ _ q95 q39) (@Cash.Proof.aj ℝ _ q8 _)) (@Cash.Proof.azl ℝ _ _)) :); have q120 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q90 q115 q119 :);
     have q121 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q120 (@Cash.Proof.both ℝ _ _ _ q60 q117 _ q12 q12 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.right1 ℝ _ q12 q39 _ _ q12 q61 (@Cash.Proof.azr ℝ _ q12))
     (@Cash.Proof.azl ℝ _ q12)) :); have q122 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q59 q121 (@Cash.Proof.both ℝ _ q58 _ q8 q11 _ _ _ q96 q81 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q122 :)
   exact Classical.byContradiction q123)

lemma pull (h : Width z a x) {Ω' : Type} (f : Ω' → Ω) :
    Width z a (x ∘ f) :=
  ⟨h.finite.subset (Set.range_comp_subset_range ..),fun _ => h.integral _,fun _ => h.norm _⟩

lemma bound (h : Width z a x) (i) : z.Bound a (x i) := ⟨h.integral i,h.norm i⟩

end Width

lemma Integer.finite {a : ℝ} {x : Ω → K} (hx : Integer a x) :
    (Set.range x).Finite := by
  refine ((Set.finite_Icc (-⌊exp a⌋) ⌊exp a⌋).image (Int.cast (R := K))).subset ?_
  rintro _ ⟨t,rfl⟩
  obtain ⟨k,h,e⟩ := hx t
  exact ⟨k, ⟨by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := ⌊rexp a⌋
                 let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                 let q4 : ℝ := Cash.Proof.pre |Int.cast k| 1 Cash.Proof.eps
                 have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|Int.cast k|)) q5
                 have q7 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                 have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp a)) q6 q7
                 have q9 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q8 e
                 let q10 : ℝ := Cash.Proof.pre (Int.cast k) 1 Cash.Proof.eps
                 have q11 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast k)) q11
                 have q13 := @Cash.Proof.cLeaf ℝ q3 q10 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                 have q15 := @Cash.Proof.aj ℝ q3 q14 (Cash.Proof.leaf ⟨1, 0, 0⟩ q10)
                 have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|Int.cast k|)) (Cash.Proof.normNeg _ _ _ q12 q13) q15
                 have q17 := And.right (@Cash.Rules.abs_rule ℝ q3 (Int.cast k))
                 have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q16 (And.left (And.right q17))
                 let q19 : ℝ := Cash.Proof.pre (Int.cast q2) 1 Cash.Proof.eps
                 have q20 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast q2)) q20
                 have q22 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q23 := Cash.Proof.both _ _ _ _ _ _ _ q22 q11 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                 have q24 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast k) Cash.Proof.eps) _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast k)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q23
                 let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
                 have q26 := @Cash.Proof.ajs ℝ q3 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                 have q27 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q25) (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
                 have q28 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.castIntNeg ℝ q3 q2) q21) q24 (Cash.Proof.right0 _ _ _ _ _ q26 q27)
                 have q31 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                 have q32 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp a)) q31
                 have q33 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast q2)) (@Cash.Proof.normOne ℝ _) (@Cash.Proof.ajs ℝ _ _ _)) q32 (@Cash.Proof.aj ℝ _ _ _)
                 have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (And.right (Cash.Rules.realFloor (rexp a)))
                 have q35 := @Cash.Proof.aj ℝ q3 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp a) 1 Cash.Proof.eps))
                 have q36 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q37 := Cash.Proof.left0 _ _ _ _ _ q36 (@Cash.Proof.azl ℝ q3 q14)
                 have q38 := @Cash.Proof.cLeaf ℝ q3 q19 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azr ℝ q3 q14)
                 have q41 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                 have q42 := Cash.Proof.both _ _ _ _ _ _ _ q41 q31 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                 have q44 := fun (q1 : ¬-q2 ≤ k) => have q29 := (@Cash.Proof.sendGap ℝ q3 ℤ (Cash.embeddingInt ℝ) k (-q2) rfl (Cash.Proof.negLE _ _ _ q1) :); have q30 := (Cash.Proof.hadd _ _ _ _ _ q18 (Cash.Proof.certify _ _ _ _ q28 q29)
                   (@Cash.Proof.both ℝ _ q14 _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ q25 q14 _ _ (@Cash.Proof.ajs ℝ _ q14 _) (@Cash.Proof.aj ℝ _ _ q25)) q11 (@Cash.Proof.azr ℝ _ _)) :);
                   have q40 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q30 q34 (Cash.Proof.right0 _ _ _ _ _ q39 q35) :); have q43 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q9 q40 q42 :); (Cash.Proof.hfalse q43 :)
                 exact Classical.byContradiction q44),by (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := ⌊rexp a⌋
                                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                          let q4 : ℝ := Cash.Proof.pre |Int.cast k| 1 Cash.Proof.eps
                                                          have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (|Int.cast k|)) q5
                                                          let q7 := Cash.Proof.pre (rexp a) 1 Cash.Proof.eps
                                                          have q8 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                          have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp a)) q6 q8
                                                          have q10 := @Cash.Proof.certify _ q3 Cash.Proof.Kind.ge _ _ _ q9 e
                                                          have q11 := Cash.Proof.normAdd _ Cash.Proof.eps _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast q2)) (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)
                                                          have q12 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          let q13 : ℝ := Cash.Proof.pre (Int.cast q2) 1 Cash.Proof.eps
                                                          have q14 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q15 := Cash.Proof.both _ _ _ _ _ _ _ q12 q14 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q16 := Cash.Proof.normNeg (Cash.Proof.node (Int.cast q2) Cash.Proof.eps) _ _ q11 q15
                                                          let q17 : ℝ := Cash.Proof.pre (Int.cast k) 1 Cash.Proof.eps
                                                          have q18 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                          have q19 := @Cash.Proof.aj ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
                                                          have q20 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast k)) q16 (Cash.Proof.right0 _ _ _ _ _ q18 q19)
                                                          have q22 := And.right (@Cash.Rules.abs_rule ℝ q3 (Int.cast k))
                                                          have q23 := @Cash.Proof.cLeaf ℝ q3 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q24 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast k)) q23
                                                          let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                                          have q26 := @Cash.Proof.aj ℝ q3 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
                                                          have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (|Int.cast k|)) q24 q26
                                                          have q28 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 (And.left q22)
                                                          have q29 := @Cash.Proof.cLeaf ℝ q3 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                          have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp a)) q29
                                                          have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Int.cast q2)) (@Cash.Proof.normOne ℝ q3) (@Cash.Proof.ajs ℝ _ _ _)) q30
                                                            (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                          have q32 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q31 (And.right (Cash.Rules.realFloor (rexp a)))
                                                          have q33 := Cash.Proof.hadd _ _ _ _ _ q28 q32 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q25 _ _ _ _ (@Cash.Proof.ajs ℝ _ q25 _) (@Cash.Proof.aj ℝ _ _ _))
                                                            (@Cash.Proof.aj ℝ _ _ _))
                                                          have q34 := @Cash.Proof.aj ℝ q3 q25 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                          have q35 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q36 := Cash.Proof.right0 _ _ _ _ _ q35 (@Cash.Proof.azl ℝ q3 q25)
                                                          have q37 := Cash.Proof.both _ _ _ _ _ _ _ q36 q23 (@Cash.Proof.azr ℝ q3 q25)
                                                          have q38 := @Cash.Proof.cLeaf ℝ q3 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q39 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                                          have q40 := Cash.Proof.both _ _ _ _ _ _ _ q37 (Cash.Proof.right0 _ _ _ _ _ q38 q39) q34
                                                          have q42 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                          have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q29 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                                          have q45 := fun (q1 : ¬k ≤ q2) => have q21 := (@Cash.Proof.sendGap ℝ q3 ℤ (Cash.embeddingInt ℝ) q2 k rfl (Cash.Proof.negLE _ _ _ q1) :);
                                                            have q41 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.certify _ _ _ _ q20 q21) q33 q40 :); have q44 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q10 q41 q43 :);
                                                            (Cash.Proof.hfalse q44 :)
                                                          exact Classical.byContradiction q45)⟩,h.symm⟩


lemma Integer.width {a : ℝ} {x : Ω → K} (hx : Integer a x) (z : Zoom K) : Width z a x where
  finite := hx.finite
  integral t := by
    obtain ⟨k,e,_⟩ := hx t
    rw [e]
    exact Zoom.mem_ring.mp (intCast_mem _ _)
  norm t σ _ := by
    obtain ⟨k,e,g⟩ := hx t
    simpa [e] using g

namespace Encoder.Digits

variable {z : Zoom K} {a D H : ℝ} {s : Finset K} (d : Digits z H D a s)

def chunk (x : Ω → K) (i : d.I) (t : Ω) : K :=
  d.bit i (x t)

lemma small (x : Ω → K) (i) : Integer 0 (d.chunk x i) := by
  intro t
  refine ⟨_,rfl,?_⟩
  rcases d.bits i (x t) with h|h <;> simp [h]

lemma combine {x : d.I → Ω → K} (b : ℝ)
    (h : ∀ i, Width z (b + H*d.cost i) (x i)) :
    Width z (D+a+b) (∑ i, d.coeff i • x i) := by
  refine Width.total (fun i _ => (h i).smul_mem (d.integral i)) ?_
  intro t σ hσ
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (d.weighted σ hσ) (exp_pos _).le)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,map_mul,norm_mul,mul_assoc,← exp_add,add_comm _ b]
  exact mul_le_mul_of_nonneg_left ((h i).norm t σ hσ) (norm_nonneg _)

end Encoder.Digits

lemma Width.digits {z : Zoom K} {a H D : ℝ} {x : Ω → K} (hx : Width z a x)
    (hd : Digitizes z H D) :
    ∃ s, ∃ d : Digits z H D a s, ∑ i, d.coeff i • d.chunk x i = x := by
  let s := hx.finite.toFinset
  obtain ⟨d⟩ := hd a s
  refine ⟨_, d, ?_⟩
  funext t
  rw [Finset.sum_apply]
  exact d.repr (x t) (hx.finite.mem_toFinset.mpr ⟨t,rfl⟩) (hx.bound t)

end OAI.NumberTheory.RankCircuits.Sharp
