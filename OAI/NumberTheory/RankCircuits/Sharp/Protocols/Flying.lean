-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Shift
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Wings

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

namespace Wing
variable (t : Wing) (K : Type) [Field K] [NumberField K] (N : Type) [Fintype N]

/-- Unit per nat over the lane set. -/
def eu := 1 / (lanes N * dimℚ K * t.L)

/-- Height unit over the lane set. -/
def hu := t.a / (lanes N * t.L)

/-- Target entropy in working units at log-width w. -/
def fuel (w : ℝ) := (w - rdLog K / 2 - t.m * t.b.ell / dimℚ K) / t.L

variable {K}

/-- Scaled entropy. -/
def e (x : Batch P K) := x.e / (dimℚ K * t.L)

/-- Scaled height. -/
def h (x : Batch P K) := t.a * x.h / t.L

/-- Scaled excess. -/
def cost (x : Batch P K) := t.h x - t.q * t.e x

def deficit (w : ℝ) (x : Batch P K) := t.fuel K w - t.e x

def pair (w : ℝ) (x : Batch P K) : LP.Pair :=
  ⟨t.cost x,t.deficit w x⟩

abbrev Fly (ι : K →+* F) := Sealed (P := P) ι t.high t.m

variable (P) in
def lot (ι : K →+* F) (w : ℝ) : Set LP.Pair :=
  { r | ∃ x : Batch P K, t.Fly ι w x ∧ t.pair w x = r }


theorem fuel_sub (v w : ℝ) :
    t.fuel K v - t.fuel K w = (v - w) / t.L := by unfold fuel; ring

set_option maxHeartbeats 4000000 in
theorem fuel_bounds (w : ℝ) :
    w/t.L - rdLog K / 2 - 1 ≤ t.fuel K w ∧ t.fuel K w ≤ w/t.L := by
  have l : t.b.ell ≤ 1 := by unfold Band.ell; (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := t.b.b
                                               let q3 := t.b.a
                                               let q4 := log (q2 / q3)
                                               let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q6 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)
                                               have q7 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                               have q8 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q9 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨50000, 0, 0⟩) q8 rfl
                                               have q10 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨204374, 0, 0⟩) (⟨1, 0, 0⟩) (⟨204374, 0, 0⟩) q10 rfl
                                               have q12 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000, 0⟩) (⟨50000, 0, 0⟩) rfl
                                               have q13 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨204374, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q14 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q6 q7 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) q9 q11 (Cash.Proof.left0 _ _ _ _ _ q12 q13)
                                                 (@Eq.refl Bool true)
                                               have q15 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨204374, 0, 0⟩) (⟨0, 204374, 0⟩) rfl
                                               have q16 := Cash.Proof.both _ _ _ _ _ _ _ q12 q15 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q17 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q18 := Cash.Proof.mLeaf _ _ _ (⟨50000, 0, 0⟩) (⟨1, 0, 49999⟩) (⟨1, 0, 0⟩) q17 rfl
                                               have q19 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q20 := Cash.Proof.mLeaf _ _ _ (⟨0, 204374, 0⟩) (⟨1, 0, 49999⟩) (⟨0, 102187, 24999⟩) q19 rfl
                                               have q21 := Cash.Proof.mulL _ _ _ _ _ _ q18 q20 (@Cash.Proof.aj ℝ _ _ _)
                                               have q22 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 49999⟩) rfl) q21 (Cash.L.negD _ _ 1 q16 (Cash.L.packD _ _ q14))
                                               have q23 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q24 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 102187, 24999⟩) (⟨102187, 0, 24999⟩) rfl
                                               have q25 := Cash.Proof.both _ _ _ _ _ _ _ q23 q24 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q26 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨102187, 0, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q25 q22)
                                               have q27 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                                               have q28 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q29 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                               have q30 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q28 q29)
                                               have q31 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q19 rfl
                                               have q33 := Cash.Proof.mulL _ _ _ _ _ _ q31 q32 (@Cash.Proof.aj ℝ _ _ _)
                                               have q34 := Cash.L.posScaleD _ _ _ 1 q27 q33 (Cash.L.packD _ _ q30)
                                               have q35 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q34
                                               have q36 := @Cash.Proof.hpos ℝ q5 (⟨3388883490709486884731209, 0, 104166249999999999⟩) rfl
                                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩)
                                                 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q38 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨0, 48891253396114711, 1041662499⟩) q19 rfl
                                               have q39 := Cash.Proof.mulL _ _ _ _ _ _ q37 q38 (@Cash.Proof.aj ℝ _ _ _)
                                               let q40 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                               have q41 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q42 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q41
                                               let q43 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
                                               have q44 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q44
                                               let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q40
                                               have q47 := @Cash.Proof.ajs ℝ q5 q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                               have q48 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q42 q45 q47) (And.right (And.right (Cash.L.Rules.inv q3)))
                                               have q49 := @Cash.Proof.cLeaf ℝ q5 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q50 := @Cash.Proof.cLeaf ℝ q5 q40 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q51 := Cash.Proof.both _ _ _ _ _ _ _ q49 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                               let q53 := Cash.Proof.leaf ⟨1, 0, 0⟩ q40
                                               have q54 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q52 q53) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q51 (Cash.L.packD _ _ q48))
                                               have q55 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q43) rfl
                                               have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q40) rfl
                                               have q57 := Cash.Proof.mulL _ _ _ _ _ _ q55 q56 (@Cash.Proof.aj ℝ _ _ q46)
                                               let q59 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                               let q60 := Cash.Proof.leaf ⟨17, 0, 9⟩ q59
                                               let q61 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                                               let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                               let q63 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                               let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                               let q65 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
                                               let q66 := Cash.Proof.leaf ⟨0, 1, 0⟩ q65
                                               let q67 := Cash.Proof.node q62 q66
                                               have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.pos t.b)
                                               have q70 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q70
                                               have q72 := @Cash.Proof.ajs ℝ q5 q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q59)
                                               have q73 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q71 q72
                                               have q74 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q73 (Band.lt t.b)
                                               have q75 := @Cash.Proof.cLeaf ℝ q5 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q76 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q77 := Cash.Proof.both _ _ _ _ _ _ _ q75 q76 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q78 := @Cash.Proof.cLeaf ℝ q5 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q79 := Cash.Proof.both _ _ _ _ _ _ _ q70 q78 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q80 := Cash.L.negD _ _ 2 q79 (Cash.L.negD _ _ 1 q77 (Cash.L.packD _ _ q74))
                                               have q81 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 (log q3))
                                               have q82 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q59) q64 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) Cash.Proof.z q64 q75 (@Cash.Proof.azl ℝ q5 q64)
                                               let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q65
                                               have q84 := Cash.Proof.left1 _ _ _ _ _ q50 (@Cash.Proof.azr ℝ q5 q83)
                                               have q86 := fun (q68 : Cash.L.D q64 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) q81 q82 q84 _ 1 1 _ q68 (Cash.L.packD _ _ q69) q80
                                                 (@Cash.L.topD ℝ q5 (Cash.Proof.node q83 q46)) (@Eq.refl Bool true)
                                               have q87 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 15)
                                               have q88 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                               have q89 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q90 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q89
                                               have q91 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 0⟩) (⟨1, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q92 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 17) q90 q91
                                               have q93 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsL ℝ q5 q59) rfl
                                               have q94 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 17 10) q92) (@Cash.Proof.normAtom ℝ q5 q3) q93
                                               have q95 := Cash.Proof.normSub _ _ _ _ _ q94 (@Cash.Proof.normNeg ℝ _ q2 q64 _ (@Cash.Proof.normAtom ℝ q5 q2) q76) (@Cash.Proof.aj ℝ _ q60 _)
                                               have q96 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q95 (And.right (And.right (And.right (span t))))
                                               have q97 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨10, 0, 16⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                                               have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 16⟩) (⟨0, 10, 16⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                               have q99 := Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@Cash.Proof.aj ℝ _ _ _)
                                               have q100 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 16⟩) rfl) q99 (Cash.L.packD _ _ q96)
                                               have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨17, 0, 9⟩) (⟨17, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q59) rfl
                                               have q102 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 16⟩) (⟨17, 0, 9⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q5 q63) rfl
                                               have q103 := Cash.Proof.mulL _ _ _ _ _ _ q101 q102 (@Cash.Proof.aj ℝ _ q60 _)
                                               have q104 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q103 q100
                                               have q105 := @Cash.Proof.left1 ℝ _ q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q64 Cash.Proof.z q60 q78 (@Cash.Proof.azr ℝ q5 q60)
                                               have q106 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q107 := @Cash.Proof.left1 ℝ _ q62 q66 q83 Cash.Proof.z q62 q106 (@Cash.Proof.azr ℝ q5 q62)
                                               have q108 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q101 (@Cash.L.topD ℝ _ _)
                                               have q110 := fun (q58 : Cash.L.D q67 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q60)
                                                 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) q105 q107 _ _ _ _ q108 (Cash.L.refute _ _ q86) q104 q58 (@Eq.refl Bool true)
                                               have q111 := @Cash.L.unpackD ℝ q5 q67 Cash.Proof.Kind.ge (Cash.L.refute _ _ q110)
                                               have q112 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q54 q57) q111 (@Cash.Proof.left0 ℝ _ _ q46 q67 _ _ (@Cash.Proof.aj ℝ _ _ q67) (@Cash.Proof.aj ℝ _ _ q46))
                                               let q114 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ q61)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q53)
                                               have q115 := Cash.Proof.mLeaf _ _ _ (⟨17, 0, 9⟩) (⟨10, 0, 0⟩) (⟨17, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q116 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                               have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q118 := Cash.L.assemble _ _ _ _ _ _ q7 q116 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q117 (@Cash.Proof.aj ℝ _ _ _)
                                               have q119 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q120 := Cash.Proof.both _ _ _ _ _ _ _ q28 q119 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q121 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q122 := Cash.L.ratio _ _ _ _ _ _ q6 q118 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨10, 0, 0⟩) rfl) q115 (Cash.Proof.left1 _ _ _ _ _ q120 q121)
                                               have q123 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q124 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q62 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q62 q123 (@Cash.Proof.azl ℝ q5 q62)
                                               have q125 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q126 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q127 := Cash.Proof.both _ _ _ _ _ _ _ q125 q126 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q128 := Cash.Proof.both _ _ _ _ _ _ _ q127 q50 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q129 := Cash.Proof.both _ _ _ _ _ _ _ q124 q128 (@Cash.Proof.azr ℝ q5 q62)
                                               have q130 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q122 q81 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q60) q93 (@Cash.Proof.left1 ℝ _ _ _ q53 _ _ (@Cash.Proof.aj ℝ _ _ q53)
                                                 (@Cash.Proof.aj ℝ _ _ _)) q129
                                               have q131 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q132 := Cash.Proof.both _ _ _ _ _ _ _ q23 q131 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q133 := Cash.Proof.both _ _ _ _ _ _ _ q120 q41 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q134 := Cash.Proof.both _ _ _ _ _ _ _ q132 q133 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q136 := fun (q113 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q130 (@Cash.L.posScaleD ℝ _ _ q60 _ 3 (@Cash.Proof.hpos ℝ q5 (⟨17, 0, 9⟩) rfl) q101 (@Cash.L.weaken ℝ _ _ 1 3
                                                 (@Eq.refl Bool true) (Cash.L.packD _ _ q69))) (Cash.L.negD _ _ _ q134 q113)
                                               have q137 := @Cash.L.unpackD ℝ q5 q114 Cash.Proof.Kind.eq (Cash.L.refute _ _ q136)
                                               let q139 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                               let q140 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
                                               let q141 := Cash.Proof.node (Cash.Proof.node q52 q83) q140
                                               have q142 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps)
                                               have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q142) rfl
                                               have q144 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q143
                                               have q145 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 q2 q3) q144) (@Cash.Proof.normAtom ℝ q5 q4)
                                               have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q64) (@Cash.L.linkGiven ℝ _ _ _ _ q52 (@Cash.Proof.invOther ℝ _ q3 q3 _ _
                                                 (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))) q145 q143 (@Cash.Proof.ajs ℝ q5 q83 q52)
                                                 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ q66 q52 q83 _ _ _ q49 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _))
                                               let q149 := Cash.Proof.leaf ⟨1, 0, 0⟩ q139
                                               have q150 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q151 := Cash.Proof.left0 _ _ _ _ _ q150 (@Cash.Proof.azl ℝ q5 q149)
                                               have q152 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                               have q153 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q154 := @Cash.Proof.cLeaf ℝ q5 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q155 := Cash.Proof.both _ _ _ _ _ _ _ q153 q154 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q156 := @Cash.Proof.cLeaf ℝ q5 q139 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q157 := Cash.Proof.both _ _ _ _ _ _ _ q150 q156 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q158 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q153
                                               have q159 := @Cash.Proof.ajs ℝ q5 q149 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                               have q160 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q4) q158 q159
                                               let q162 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q149
                                               let q163 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q140
                                               have q169 := @Cash.Proof.cLeaf ℝ q5 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q170 := Cash.Proof.both _ _ _ _ _ _ _ q44 q169 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q171 := Cash.Proof.both _ _ _ _ _ _ _ q170 q154 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q176 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q177 := Cash.Proof.both _ _ _ _ _ _ _ q176 q106 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q178 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q49 q121) q177 q121
                                               have q179 := @Cash.Proof.right0 ℝ _ q53 q140 q46 Cash.Proof.z q140 q50 (@Cash.Proof.azl ℝ q5 q140)
                                               have q180 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140
                                               have q181 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140)
                                               have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 (Cash.Proof.right1 _ _ _ _ _ q179 q180) q181
                                               have q184 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨3388883490709486884731209, 0, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q185 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48891253396114711, 1041662499⟩) (⟨0, 1, 0⟩)
                                                 (⟨0, 48891254437777211, 1041662499⟩) rfl
                                               have q186 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q187 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140
                                               have q188 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q185 q186) q187
                                               have q189 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨3388883490709486884731209, 0, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                 (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 48891254437777211, 1041662499⟩ (Cash.Proof.pre (Cash.L.Lg
                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q140)
                                               have q191 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                                               have q192 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                               have q193 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q194 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q192 q193)
                                               have q195 := Cash.Proof.both _ _ _ _ _ _ _ q192 q125 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q196 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q197 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q19 rfl
                                               have q198 := Cash.Proof.mulL _ _ _ _ _ _ q196 q197 (@Cash.Proof.aj ℝ _ _ _)
                                               have q199 := Cash.L.posScaleD _ _ _ 2 q191 q198 (Cash.L.negD _ _ 1 q195 (Cash.L.packD _ _ q194))
                                               have q200 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                               have q201 := Cash.Proof.both _ _ _ _ _ _ _ q153 q200 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q202 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q201 q199)
                                               have q203 := @Cash.Proof.hpos ℝ q5 (⟨3388883386543236884731209, 0, 104166249999999999⟩) rfl
                                               have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3388883386543236884731209, 0, 104166249999999999⟩) (⟨0, 3388883386543236884731209, 104166249999999999⟩)
                                                 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                                               have q205 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨3388883386543236884731209, 0, 104166249999999999⟩) (⟨97782505197330151, 0, 2083324999⟩) q19 rfl
                                               have q206 := Cash.Proof.mulL _ _ _ _ _ _ q204 q205 (@Cash.Proof.aj ℝ _ _ _)
                                               have q207 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 0⟩) (⟨193493, 0, 0⟩) q10 rfl
                                               have q208 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q209 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 0⟩) (⟨1, 0, 0⟩) (⟨83333, 0, 0⟩) q208 rfl
                                               have q210 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 193493, 0⟩) (⟨193493, 0, 0⟩) rfl
                                               have q211 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨83333, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q212 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q7 q116 (@Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl) q207 q209 (Cash.Proof.left0 _ _ _ _ _ q210 q211)
                                                 (@Eq.refl Bool true)
                                               have q213 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨83333, 0, 0⟩) (⟨0, 83333, 0⟩) rfl
                                               have q214 := Cash.Proof.both _ _ _ _ _ _ _ q210 q213 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q215 := Cash.Proof.mLeaf _ _ _ (⟨193493, 0, 0⟩) (⟨1, 0, 193492⟩) (⟨1, 0, 0⟩) q19 rfl
                                               have q216 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q217 := Cash.Proof.mLeaf _ _ _ (⟨0, 83333, 0⟩) (⟨1, 0, 193492⟩) (⟨0, 83333, 193492⟩) q216 rfl
                                               have q218 := Cash.Proof.mulL _ _ _ _ _ _ q215 q217 (@Cash.Proof.aj ℝ _ _ _)
                                               have q219 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 193492⟩) rfl) q218 (Cash.L.negD _ _ 1 q214 (Cash.L.packD _ _ q212))
                                               have q220 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 83333, 193492⟩) (⟨83333, 0, 193492⟩) rfl
                                               have q221 := Cash.Proof.both _ _ _ _ _ _ _ q125 q220 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                               have q222 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨83333, 0, 193492⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q221 q219)
                                               have q223 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨193493, 0, 83332⟩) (⟨0, 193493, 83332⟩) q19 rfl
                                               have q224 := Cash.Proof.mLeaf _ _ _ (⟨83333, 0, 193492⟩) (⟨193493, 0, 83332⟩) (⟨1, 0, 0⟩) q216 rfl
                                               have q225 := Cash.Proof.mulL _ _ _ _ _ _ q223 q224 (@Cash.Proof.aj ℝ _ _ _)
                                               have q226 := Cash.Proof.hmul _ _ _ _ _ q222 (@Cash.Proof.hpos ℝ q5 (⟨193493, 0, 83332⟩) rfl) q225
                                               have q227 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨97782505197330151, 0, 2083324999⟩) (⟨0, 193493, 83332⟩)
                                                 (⟨97782500360005151, 0, 2083324999⟩) rfl
                                               have q228 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q229 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3388883386543236884731209, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩
                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                               have q230 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q227 q228) q229
                                               have q231 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q202 q203 q206) q226 q230
                                               have q233 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 3388883386543236884731209, 104166249999999999⟩) (⟨0, 1, 0⟩) (⟨0, 3388883490709486884731209, 104166249999999999⟩) rfl
                                               have q234 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q149
                                               have q235 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3388883490709486884731209, 104166249999999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                 ⟨97782500360005151, 0, 2083324999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                 (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q149)
                                               have q237 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨3388883490709486884731209, 0, 104166249999999999⟩) (⟨0, 3388883490709486884731209, 104166249999999999⟩) rfl
                                               have q238 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q239 := @Cash.Proof.aLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 48891254437777211, 1041662499⟩)
                                                 (⟨97782500360005151, 0, 2083324999⟩) (⟨0, 102187, 24999⟩) rfl
                                               have q240 := Cash.Proof.both _ _ _ _ _ _ _ q239 q119 (@Cash.Proof.azr ℝ _ _)
                                               have q241 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨0, 102187, 24999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q242 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨17, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102187, 24999⟩
                                                 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q243 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q237 q238) (Cash.Proof.both _ _ _ _ _ _ _ q240 q154 q241) q242
                                               have q246 := fun (q1 : ¬q4 ≤ 1) => have q161 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q160 (Cash.Proof.negLE _ _ _ q1) :); have q164 := (@Cash.L.negD ℝ _ q162 q163 1 q157
                                                 (Cash.L.packD _ _ q161) :); have q166 := (fun (q148 : Cash.L.D q149 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q149)
                                                 (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q151 (@Cash.Proof.azr ℝ _ _) _ 1 1 _ q148 q152 (@Cash.L.negD ℝ _ q163 q162 2 q155 q164) (@Cash.L.topD ℝ _ _) rfl :);
                                                 have q167 := (@Cash.L.weaken ℝ _ q149 1 3 rfl (Cash.L.refute _ _ q166) :); have q168 := (fun (q147 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1
                                                 (Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps))) 4) => Cash.L.atZero _ _ q145 q147 q167 :); have q173 := (fun (q138 : Cash.L.D q141 3) => Cash.L.orClash _ _ _ _ q146 (Cash.L.refute _ _ q168)
                                                 (Cash.L.negD _ _ _ q171 q138) :); have q174 := (@Cash.L.unpackD ℝ q5 q141 Cash.Proof.Kind.eq (Cash.L.refute _ _ q173) :); have q175 := (Cash.Proof.hadd _ _ _ _ _ q137 q174
                                                 (@Cash.Proof.both ℝ _ _ _ _ q140 _ _ _ (@Cash.Proof.both ℝ _ _ _ q52 q83 _ _ _ (@Cash.Proof.aj ℝ _ _ q52) (@Cash.Proof.aj ℝ _ _ q83) (@Cash.Proof.aj ℝ _ _ _))
                                                 (@Cash.Proof.left1 ℝ _ _ q53 q140 _ _ (@Cash.Proof.aj ℝ _ q53 q140) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                 have q183 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q112 q175 q182 :); have q190 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _
                                                 (Cash.Proof.hmul _ _ _ _ _ q35 q36 q39) q183 (Cash.Proof.both _ _ _ _ _ _ _ q184 q188 q189) :); have q232 := (@Cash.L.unpackD ℝ q5 q162 Cash.Proof.Kind.gt
                                                 (@Cash.L.negD ℝ _ q163 q162 2 q155 q164) :); have q236 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q231 q232 (Cash.Proof.both _ _ _ _ _ _ _ q233 q234 q235) :);
                                                 have q244 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q190 q236 q243 :); have q245 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q244
                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q123 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q245 :)
                                               exact Classical.byContradiction q246)
  have e : t.fuel K w = w/t.L - rdLog K/2/t.L - (t.m * t.b.ell / dimℚ K)/t.L := by
    unfold fuel; ring
  have i : rdLog K/2/t.L ≤ rdLog K/2 := by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 qi2
                                            let q2 := rdLog K
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q4 := q2 / 2
                                            let q5 : ℝ := Nat.cast t.L
                                            let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            let q8 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                            let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
                                            have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                            let q12 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                            have q14 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q14
                                            have q16 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                            have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q15 q16
                                            have q20 := And.left (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
                                            let q22 := q5⁻¹
                                            let q23 := Cash.Proof.pre q22 1 Cash.Proof.eps
                                            have q24 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q22) q24
                                            have q26 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23)
                                            have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q25 q26
                                            let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                            let q32 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                            have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q36 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q22) q35 (@Cash.Proof.azr ℝ q7 q30)
                                            have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q35 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q7 t.L)
                                            have q44 := fun (q40 : q5 < 0) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ q5 _ _ _ (@Cash.Proof.normZero ℝ q7) q15 q16) q40 :);
                                              have q43 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q42) (Cash.L.negD _ _ 5 q14 (Cash.L.packD _ _ q41)) :); (Cash.L.botD _ q43 :)
                                            have q46 := fun (q33 : Cash.L.D q30 2) => have q39 := (fun (q34 : 0 ≤ q22) => have q37 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q36 q34 :); have q38 := (Cash.L.intersect _ 5 _
                                              (Cash.L.packD _ _ q37) q33 :); (Cash.L.botD _ q38 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q7 q5)) q39 q44 :)
                                            let q48 := Cash.Proof.pre q2 1 q23
                                            have q49 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
                                            have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7)
                                              (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                            have q51 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q49 (Cash.L.packD _ _ q50)
                                            have q52 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
                                            have q53 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q7 2) q52
                                            have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q53 q49
                                            have q55 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q23)
                                            have q56 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q55 rfl
                                            have q57 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q2 2) q54) (@Cash.Proof.normAtom ℝ q7 q22) q56
                                            have q58 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                            have q59 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q2 2) q54) q58
                                            let q60 := Cash.Proof.leaf ⟨1, 0, 1⟩ q48
                                            have q61 := @Cash.Proof.aj ℝ q7 q60 (Cash.Proof.leaf ⟨0, 1, 1⟩ q32)
                                            have q62 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q4 q5) q57) q59 q61
                                            have q64 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q48) rfl
                                            have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
                                            have q66 := Cash.Proof.mulL _ _ _ _ _ _ q64 q65 (@Cash.Proof.aj ℝ _ _ _)
                                            have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q48) rfl
                                            have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q32) rfl
                                            have q71 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 1⟩ q32)
                                            have q72 := @Cash.Proof.cLeaf ℝ q7 q32 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                            have q73 := @Cash.Proof.left1 ℝ _ q60 (Cash.Proof.leaf ⟨0, 1, 1⟩ q32) (Cash.Proof.leaf ⟨1, 0, 1⟩ q32) Cash.Proof.z q60 q72 (@Cash.Proof.azr ℝ q7 q60)
                                            let q74 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 1⟩ q32)) 1 Cash.Proof.eps
                                            have q75 := @Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            let q76 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                                            let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                            have q78 := Cash.Proof.left1 _ _ _ _ _ q75 (@Cash.Proof.azr ℝ q7 q77)
                                            let q80 := Cash.Proof.leaf ⟨0, 1, 0⟩ q74
                                            let q81 := Cash.Proof.node q77 q80
                                            have q99 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q100 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q99
                                            have q101 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q100 (@Cash.Proof.ajs ℝ _ _ _)
                                            have q103 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q104 := Cash.Proof.both _ _ _ _ _ _ _ q99 q103 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            let q112 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
                                            let q113 := Cash.Proof.leaf ⟨0, 1, 0⟩ q112
                                            let q114 := Cash.Proof.node q77 (Cash.Proof.node q80 q113)
                                            have q115 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ q30 (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q22)) (@Cash.Proof.normAtom ℝ q7
                                              (log q5⁻¹))
                                            let q116 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                            let q117 := Cash.Proof.leaf ⟨1, 0, 0⟩ q112
                                            have q118 := @Cash.Proof.cLeaf ℝ q7 q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q119 := Cash.Proof.both _ _ _ _ _ _ _ q75 q118 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q120 := @Cash.Proof.left1 ℝ _ q77 (Cash.Proof.node q80 q113) (Cash.Proof.node q116 q117) Cash.Proof.z q77 q119 (@Cash.Proof.azr ℝ q7 q77)
                                            have q121 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q71 q115 (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q60) q56 (@Cash.Proof.aj ℝ q7 q116 q117) q120
                                            have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q76) (@Eq.refl Bool true)
                                            have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q74) (@Eq.refl Bool true)
                                            have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q112) rfl
                                            have q128 := @Cash.Proof.mulL ℝ _ q80 q113 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q116 q117 (Cash.Proof.node q116 q117) q126 q127 (@Cash.Proof.aj ℝ q7 q116 q117)
                                            have q129 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76) (Cash.Proof.node q116 q117)
                                            have q131 := @Cash.Proof.cLeaf ℝ q7 q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5⁻¹)) q131
                                            have q133 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have q134 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (log q5)) q133
                                            have q135 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q113
                                            have q136 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q134 q132 q135) (And.right (And.right (Cash.L.Rules.inv q5)))
                                            have q137 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have q138 := Cash.Proof.both _ _ _ _ _ _ _ q137 q118 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                            have q139 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q9 q117) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q138 (Cash.L.packD _ _ q136))
                                            have q140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
                                            have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q112) rfl
                                            have q142 := Cash.Proof.heqMul _ _ _ q139 (Cash.Proof.mulL _ _ _ _ _ _ q140 q141 q135)
                                            have q150 := fun (q1 : ¬q4 / q5 ≤ q4) => have q63 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q62 (@Cash.Proof.negLE ℝ _ _ q4 q1) :); have q67 := (Cash.L.posScaleD _ _ _ 1
                                              (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q66 (Cash.L.packD _ _ q63) :); have q70 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl)
                                              (Cash.Proof.mulL _ _ _ _ _ _ q68 q69 q61) q67 :); have q83 := (fun (q47 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q48) 6) => have q79 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7
                                              (⟨1, 0, 1⟩) rfl) q68 q47 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q60) q71 q73 q78 _ _ _ _ q79 q51 q70 (@Cash.L.topD ℝ q7 q81)
                                              (@Eq.refl Bool true) :) :); have q85 := (fun (q31 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q32 q23 _ _ _ _
                                              (@Cash.Proof.preL ℝ _ q2 _ q23 q23 1 (@Cash.Proof.epsL ℝ _ q23)) rfl) _ _ _ q31 (Cash.L.refute _ _ q46) (Cash.L.refute _ _ q83) rfl :); have q87 := (fun (q29 : Cash.L.D q30 6) =>
                                              Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q23 _ _ _ _ (@Cash.Proof.preL ℝ _ q2 _ q23 q23 1 (@Cash.Proof.epsL ℝ _ q23)) rfl) _ _ _ (Cash.L.refute _ _ q85) q29
                                              (Cash.L.refute _ _ q83) rfl :); have q89 := (fun (q21 : q22 ≤ 0) => have q28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q27 q21 :); have q88 := (Cash.L.intersect _ 5 2
                                              (Cash.L.packD _ _ q28) (Cash.L.negD _ _ _ q24 (Cash.L.refute _ _ q87)) :); (Cash.L.botD _ q88 :) :); have q94 := (fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) 6) => have q93 := (fun
                                              (q90 : 0 < q5) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q35 (@Cash.Proof.azr ℝ _ _)) q90 :);
                                              have q92 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q91) q19 :); (Cash.L.botD _ q92 :) :); (Or.elim q20 q89 q93 :) :); have q95 := (@Cash.L.weaken ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q12) 1 3 rfl
                                              (Cash.L.refute _ _ q94) :); have q97 := (fun (q13 : q5 = 0) => have q18 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q17 q13 :); have q96 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q18)
                                              (Cash.L.negD _ _ _ q14 q95) :); (Cash.L.botD _ q96 :) :); have q107 := (fun (q11 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)) 1) =>
                                              have q106 := (fun (q98 : 1 ≤ q5) => have q102 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q101 q98 :); have q105 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q102)
                                              (Cash.L.negD _ _ _ q104 q11) :); (Cash.L.botD _ q105 :) :); (Or.elim (Cash.L.Rules.natGap t.L) q97 q106 :) :); have q109 := (fun (q6 : Cash.L.D q9 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                              (@Cash.L.linkGiven ℝ _ _ q5 _ q9 (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                              (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q7 q9) _ 1 5 _ (@Cash.L.topD ℝ _ _) q10 (Cash.L.negD _ _ _ q104 (Cash.L.refute _ _ q107)) q6 rfl :);
                                              have q110 := (@Cash.L.unpackD ℝ q7 q9 Cash.Proof.Kind.ge (Cash.L.refute _ _ q109) :); have q123 := (fun (q111 : Cash.L.D q114 3) => Cash.L.orClash _ _ _ _ q121 (@Cash.L.posScaleD ℝ _ _ q60 _ 3
                                              (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q68 (@Cash.L.weaken ℝ _ _ 1 3 (@Eq.refl Bool true) (Cash.L.refute _ _ q83))) q111 :); have q124 := (@Cash.L.unpackD ℝ q7 q114 Cash.Proof.Kind.eq
                                              (Cash.L.refute _ _ q123) :); have q130 := (Cash.Proof.heqMul _ _ _ q124 (Cash.Proof.mulL _ _ _ _ _ _ q125 q128 q129) :); have q143 := (Cash.Proof.hadd _ _ _ _ _ q130 q142
                                              (@Cash.Proof.both ℝ _ _ _ _ q113 _ q116 _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q116 q117 q113 _ q116 q131 (@Cash.Proof.azr ℝ _ q116)) (@Cash.Proof.aj ℝ _ _ q116)) :);
                                              have q146 := (fun (q144 : Cash.L.D q81 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q60) q71 q73 q78 _ _ _ _ (@Cash.L.posScaleD ℝ _ _ q60 _ 7
                                              (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q68 (@Cash.L.topD ℝ _ _)) (@Cash.L.posScaleD ℝ _ _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q49 (Cash.L.refute _ _ q85)) q70 q144 rfl :);
                                              have q147 := (@Cash.L.unpackD ℝ q7 q81 Cash.Proof.Kind.gt (Cash.L.refute _ _ q146) :); have q148 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q143 q147
                                              (@Cash.Proof.both ℝ _ _ q116 q77 q80 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ q77 _ _ (@Cash.Proof.cLeaf ℝ _ q76 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ q74 _ _
                                              (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) :); have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q110 q148 q133 :); (Cash.Proof.hfalse q149 :)
                                            exact Classical.byContradiction q150)
  have j : (t.m * t.b.ell / dimℚ K)/t.L ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 qi2
                                                   let q2 : ℝ := Nat.cast t.m
                                                   let q3 := Band.ell t.b
                                                   have q4 := @NumberField.to_charZero _ _ qi2
                                                   let q5 : ℝ := Nat.cast (finrank ℚ K)
                                                   let q6 : ℝ := Nat.cast t.L
                                                   let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                   let q9 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                                   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                   let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                   let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                   let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
                                                   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                                                   let q15 := Cash.Proof.node q10 q14
                                                   have q17 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q18 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q8 q12)
                                                   have q19 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                   have q20 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q20
                                                   have q22 := @Cash.Proof.ajs ℝ q8 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                   have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q2) q21 q22
                                                   have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 (And.left (mL t))
                                                   have q25 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q26 := Cash.Proof.both _ _ _ _ _ _ _ q17 q25 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q27 := @Cash.Proof.cLeaf ℝ q8 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q28 := Cash.Proof.both _ _ _ _ _ _ _ q20 q27 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q29 := Cash.L.negD _ _ 6 q28 (Cash.L.negD _ _ 5 q26 (Cash.L.packD _ _ q24))
                                                   have q31 := fun (q16 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q18
                                                     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q16 q19 q29 (@Cash.L.topD ℝ _ _) rfl
                                                   have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q6 q2 _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ q2 q12 _
                                                     (@Cash.Proof.normAtom ℝ q8 q2) q25) (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right (mL t)))
                                                   let q33 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                   have q34 := @Cash.Proof.cLeaf ℝ q8 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q35 := Cash.Proof.both _ _ _ _ _ _ _ q27 q34 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q36 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 (log q6))
                                                   have q37 := @Cash.Proof.cLeaf ℝ q8 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
                                                   have q39 := @Cash.Proof.left1 ℝ _ q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q33) q38 Cash.Proof.z q12 q37 (@Cash.Proof.azr ℝ q8 q12)
                                                   have q40 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                                                   have q42 := Cash.Proof.left0 _ _ _ _ _ q40 (@Cash.Proof.azl ℝ q8 q41)
                                                   have q43 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q44 := @Cash.Proof.cLeaf ℝ q8 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                   have q46 := @Cash.Proof.both ℝ _ q10 q14 q45 q41 Cash.Proof.z Cash.Proof.z Cash.Proof.z q43 q44 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q48 := fun (q7 : Cash.L.D q15 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q36 q39 q42 _ _ 6 1 (Cash.L.refute _ _ q31)
                                                     (@Cash.L.topD ℝ q8 q38) (Cash.L.negD _ _ 5 q35 (Cash.L.packD _ _ q32)) (Cash.L.negD _ _ _ q46 q7) (@Eq.refl Bool true)
                                                   have q49 := @Cash.L.unpackD ℝ q8 q15 Cash.Proof.Kind.ge (Cash.L.refute _ _ q48)
                                                   let q51 := q5⁻¹
                                                   let q52 := Cash.Proof.pre q51 1 Cash.Proof.eps
                                                   let q53 := Cash.Proof.pre q3 1 q52
                                                   let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q53)
                                                   let q55 := Cash.Proof.pre (Cash.L.Lg q54) 1 Cash.Proof.eps
                                                   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                                   let q57 := q6⁻¹
                                                   let q58 := Cash.Proof.pre q57 1 Cash.Proof.eps
                                                   let q59 := Cash.Proof.pre q2 1 (Cash.Proof.pre q3 1 (Cash.Proof.pre q51 1 q58))
                                                   let q60 := Cash.Proof.leaf ⟨1, 0, 0⟩ q59
                                                   let q61 := Cash.Proof.pre (Cash.L.Lg q60) 1 Cash.Proof.eps
                                                   let q62 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
                                                   let q63 := Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps
                                                   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
                                                   let q65 := Cash.Proof.node (Cash.Proof.node q56 q62) q64
                                                   have q66 := Cash.Proof.preL q51 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q58)
                                                   have q67 := Cash.Proof.preL q2 _ _ _ 1 (Cash.Proof.preL q3 _ _ _ 1 q66)
                                                   have q68 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                                   have q69 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q6 q6 q38 _ (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ q8 q6) (@Cash.Proof.normAtom ℝ _ q57))
                                                     (@Cash.Proof.normAtom ℝ q8 (log q6⁻¹))
                                                   have q70 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q71 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q72 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
                                                   have q73 := Cash.Proof.left0 _ _ _ _ _ q71 (@Cash.Proof.azl ℝ q8 q72)
                                                   have q74 := Cash.Proof.both _ _ _ _ _ _ _ q73 q70 (@Cash.Proof.azr ℝ q8 q72)
                                                   have q75 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q54) q69 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q60) q68 (@Cash.Proof.aj ℝ q8 q56 q64) q74
                                                   have q78 := @Cash.Proof.preL ℝ _ q3 Cash.Proof.eps q52 q52 1 (@Cash.Proof.epsL ℝ q8 q52)
                                                   let q79 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                   have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q2 q79 q52 q53 1 q78) (@Eq.refl Bool true)
                                                   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q79)
                                                   have q83 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.ell_pos t.b)
                                                   have q84 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q79)
                                                   have q85 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q84 rfl
                                                   have q87 := fun (q81 : Cash.L.D q82 6) => Cash.L.Product.conflict _ _ _ q85 _ 1 _ (Cash.L.refute _ _ q31) (Cash.L.packD _ _ q83) q81 (@Eq.refl Bool true)
                                                   have q89 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
                                                   let q95 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                   have q96 := @Cash.Proof.cLeaf ℝ q8 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q97 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q96
                                                   have q98 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q95)
                                                   have q99 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q97 q98
                                                   have q102 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q5) q21 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
                                                   have q103 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q17 q96 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q102)
                                                   have q104 := @Cash.Proof.cLeaf ℝ q8 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q105 := Cash.Proof.both _ _ _ _ _ _ _ q20 q104 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q107 := fun (q101 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q95) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q5 _ _ (@Cash.Proof.normAtom ℝ q8 q5)
                                                     (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q101 q19
                                                     (Cash.L.negD _ _ 6 q105 q103) (@Cash.L.topD ℝ _ _) rfl
                                                   have q109 := fun (q94 : q5 ≤ 0) => have q100 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q99 q94 :); have q108 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q100) (Cash.L.negD _ _ _ q96
                                                     (Cash.L.refute _ _ q107)) :); (Cash.L.botD _ q108 :)
                                                   have q110 := fun (q88 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q52) 6) => have q93 := (fun (q90 : 0 < q51) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                     (@Cash.Proof.normSub ℝ _ q51 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q51) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                     (@Cash.Proof.azr ℝ _ _)) q90 :); have q92 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q91) q88 :); (Cash.L.botD _ q92 :) :); (Or.elim (And.left q89) q93 q109 :)
                                                   have q112 := fun (q77 : Cash.L.D q54 6) => Cash.L.Product.conflict _ _ _ q80 _ _ _ (Cash.L.refute _ _ q87) (Cash.L.refute _ _ q110) q77 rfl
                                                   have q114 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q6))
                                                   have q123 := fun (q121 : Cash.L.D q38 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) q36 q39 q42 _ _ 6 7 (Cash.L.refute _ _ q31) q121
                                                     (Cash.L.negD _ _ 5 q35 (Cash.L.packD _ _ q32)) (@Cash.L.negD ℝ _ q15 _ 7 q46 (@Cash.L.topD ℝ _ q15)) rfl
                                                   have q125 := fun (q119 : q6 ≤ 0) => have q120 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q6 _ _ _ (@Cash.Proof.normZero ℝ q8)
                                                     (@Cash.Proof.normNeg ℝ _ q6 q38 _ (@Cash.Proof.normAtom ℝ q8 q6) q34) (@Cash.Proof.azl ℝ _ _)) q119 :); have q124 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q120) (Cash.L.negD _ _ _ q34
                                                     (Cash.L.refute _ _ q123)) :); (Cash.L.botD _ q124 :)
                                                   have q126 := fun (q113 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q58) 6) => have q118 := (fun (q115 : 0 < q57) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                     (@Cash.Proof.normSub ℝ _ q57 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q57) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z))
                                                     (@Cash.Proof.azr ℝ _ _)) q115 :); have q117 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q116) q113 :); (Cash.L.botD _ q117 :) :); (Or.elim (And.left q114) q118 q125 :)
                                                   have q128 := fun (q76 : Cash.L.D q60 6) => Cash.L.Product.conflict _ _ _ q68 _ _ _ (Cash.L.refute _ _ q112) (Cash.L.refute _ _ q126) q76 rfl
                                                   have q129 := @Cash.L.weaken ℝ _ q60 1 3 rfl (Cash.L.refute _ _ q128)
                                                   have q130 := @Cash.Proof.cLeaf ℝ q8 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q131 := @Cash.Proof.cLeaf ℝ q8 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q132 := @Cash.Proof.cLeaf ℝ q8 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q55
                                                   have q134 := @Cash.Proof.both ℝ _ q56 q62 q133 q72 Cash.Proof.z Cash.Proof.z Cash.Proof.z q131 q132 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q135 := Cash.Proof.both _ _ _ _ _ _ _ q134 q130 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q137 := fun (q50 : Cash.L.D q65 3) => Cash.L.orClash _ _ _ _ q75 q129 (Cash.L.negD _ _ _ q135 q50)
                                                   have q138 := @Cash.L.unpackD ℝ q8 q65 Cash.Proof.Kind.eq (Cash.L.refute _ _ q137)
                                                   have q139 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q45 _ _ (@Cash.Proof.normNeg ℝ _ _ q10 q45 (@Cash.Proof.normAtom ℝ q8 (log q6)) q43)
                                                     (@Cash.Proof.normNeg ℝ _ _ q64 _ (@Cash.Proof.normAtom ℝ q8 (log q6⁻¹)) q130) (@Cash.Proof.aj ℝ _ q45 _)) (And.right (And.right (Cash.L.Rules.inv q6)))
                                                   have q140 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q45 _ q10 q64 _ _ _ q40 q70 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (Cash.L.packD _ _ q139)
                                                   have q141 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q10 q64) Cash.Proof.Kind.eq q140
                                                   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) rfl
                                                   have q143 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q63) rfl
                                                   have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ q45 _)
                                                   have q146 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q8 q60)
                                                   have q147 := Eq.trans (@Cash.Rules.div_rule ℝ q8 (q2 * q3) q5) (@Cash.Proof.normMul ℝ _ _ q51 q82 _ q54 (@Cash.Proof.normMul ℝ _ q2 q3 q12 _ q82 (@Cash.Proof.normAtom ℝ q8 q2)
                                                     (@Cash.Proof.normAtom ℝ _ q3) q85) (@Cash.Proof.normAtom ℝ _ q51) q80)
                                                   have q148 := Cash.Proof.normMul _ _ _ _ _ q147 (@Cash.Proof.normAtom ℝ q8 q57) q68
                                                   have q149 := @Cash.Proof.ajs ℝ q8 q60 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                   have q150 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q6) q148) q21 q149
                                                   have q152 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q59
                                                   have q154 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q60 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q153 Cash.Proof.z Cash.Proof.z Cash.Proof.z q17 q152
                                                     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q155 := @Cash.Proof.cLeaf ℝ q8 q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q156 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q153 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q60 Cash.Proof.z Cash.Proof.z Cash.Proof.z q20 q155
                                                     (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   let q162 := Cash.Proof.pre (Cash.L.Lg q82) 1 Cash.Proof.eps
                                                   let q163 := Cash.Proof.leaf ⟨0, 1, 0⟩ q162
                                                   let q164 := Cash.Proof.node q56 q163
                                                   let q165 := Cash.Proof.pre (log q5⁻¹) 1 Cash.Proof.eps
                                                   let q166 := Cash.Proof.leaf ⟨0, 1, 0⟩ q165
                                                   let q167 := Cash.Proof.node q164 q166
                                                   have q168 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q5 q5 _ _ (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ _ q51))
                                                     (@Cash.Proof.normAtom ℝ q8 (log q5⁻¹))
                                                   let q169 := Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                                   let q170 := Cash.Proof.leaf ⟨1, 0, 0⟩ q165
                                                   have q171 := @Cash.Proof.cLeaf ℝ q8 q162 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q172 := Cash.Proof.left1 _ _ _ _ _ q171 (@Cash.Proof.azr ℝ q8 q56)
                                                   have q173 := @Cash.Proof.cLeaf ℝ q8 q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q174 := @Cash.Proof.both ℝ _ q164 q166 q169 q170 q56 Cash.Proof.z q56 q172 q173 (@Cash.Proof.azr ℝ q8 q56)
                                                   have q175 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q82) q168 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q54) q80
                                                     (@Cash.Proof.aj ℝ q8 q169 q170) q174
                                                   have q176 := @Cash.L.weaken ℝ _ q54 1 3 rfl (Cash.L.refute _ _ q112)
                                                   have q177 := fun (q161 : Cash.L.D q167 3) => Cash.L.orClash _ _ _ _ q175 q176 q161
                                                   have q178 := @Cash.L.unpackD ℝ q8 q167 Cash.Proof.Kind.eq (Cash.L.refute _ _ q177)
                                                   have q179 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q165) rfl
                                                   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q55) (@Eq.refl Bool true)
                                                   have q181 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q162) rfl
                                                   let q182 := Cash.Proof.node q133 q169
                                                   have q183 := @Cash.Proof.mulL ℝ _ q56 q163 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q133 q169 q182 q180 q181 (@Cash.Proof.aj ℝ q8 q133 q169)
                                                   have q184 := Cash.Proof.mulL _ _ _ _ _ _ q183 q179 (@Cash.Proof.aj ℝ q8 q182 q170)
                                                   have q187 := @Cash.Proof.right0 ℝ _ q72 q169 q62 Cash.Proof.z q169 q132 (@Cash.Proof.azl ℝ q8 q169)
                                                   let q188 := Cash.Proof.node q45 q169
                                                   have q189 := @Cash.Proof.right1 ℝ _ q45 (Cash.Proof.node q72 q169) q62 q169 q188 q187 (@Cash.Proof.aj ℝ q8 q45 q169)
                                                   have q190 := Cash.Proof.both _ _ _ _ _ _ _ q131 q189 (@Cash.Proof.azl ℝ q8 q188)
                                                   have q191 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q170 q64 Cash.Proof.z q170 q130 (@Cash.Proof.azl ℝ q8 q170)
                                                   have q192 := Cash.Proof.both _ _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ q8 q188 q170)
                                                   have q194 := @Cash.Proof.cLeaf ℝ q8 q165 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q195 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q5⁻¹)) q194
                                                   let q196 := Cash.Proof.pre (log q5) 1 Cash.Proof.eps
                                                   have q197 := @Cash.Proof.cLeaf ℝ q8 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q198 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q5)) q197
                                                   let q199 := Cash.Proof.leaf ⟨0, 1, 0⟩ q196
                                                   have q200 := Cash.Proof.normSub _ _ _ _ _ q198 q195 (@Cash.Proof.aj ℝ q8 q199 q166)
                                                   have q201 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q200 (And.right (And.right (Cash.L.Rules.inv q5)))
                                                   have q202 := @Cash.Proof.cLeaf ℝ q8 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   let q203 := Cash.Proof.leaf ⟨1, 0, 0⟩ q196
                                                   have q204 := @Cash.Proof.both ℝ _ q199 q166 q203 q170 Cash.Proof.z Cash.Proof.z Cash.Proof.z q202 q173 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q205 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q203 q170) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q204 (Cash.L.packD _ _ q201))
                                                   have q206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q196) (@Eq.refl Bool true)
                                                   have q207 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q165) rfl
                                                   have q208 := @Cash.Proof.mulL ℝ _ q203 q170 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q199 q166 (Cash.Proof.node q199 q166) q206 q207 (@Cash.Proof.aj ℝ q8 q199 q166)
                                                   have q211 := fun (q209 : Cash.L.D q203 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q5 _ q203 (@Cash.Proof.normAtom ℝ q8 q5) (@Cash.Proof.normAtom ℝ q8 (log q5)))
                                                     (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q17 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q8 q203) _ 1 5 _ (@Cash.L.topD ℝ _ _) q19
                                                     (Cash.L.negD _ _ 6 q105 q103) q209 rfl
                                                   have q212 := @Cash.L.unpackD ℝ q8 q203 Cash.Proof.Kind.ge (Cash.L.refute _ _ q211)
                                                   have q213 := Cash.Proof.left0 _ _ _ _ _ q202 (@Cash.Proof.azl ℝ q8 q166)
                                                   have q214 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q205 q208) q212 q213
                                                   let q216 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q79)) 1 Cash.Proof.eps
                                                   let q217 := Cash.Proof.leaf ⟨1, 0, 0⟩ q216
                                                   have q218 := @Cash.L.topD ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                   have q219 := @Cash.Proof.cLeaf ℝ q8 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q220 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) q219
                                                   have q221 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q79)
                                                   have q222 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) q220 q221
                                                   have q223 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q222 l
                                                   have q224 := @Cash.Proof.cLeaf ℝ q8 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q225 := Cash.Proof.both _ _ _ _ _ _ _ q20 q224 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                   have q227 := fun (q215 : Cash.L.D q217 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q17
                                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q8 q217) 1 _ 6 _ (Cash.L.packD _ _ q83) q218 (Cash.L.negD _ _ 5 q225 (Cash.L.packD _ _ q223)) q215 rfl
                                                   have q228 := @Cash.Proof.cLeaf ℝ q8 q216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   let q229 := Cash.Proof.leaf ⟨0, 1, 0⟩ q216
                                                   have q230 := @Cash.L.unpackD ℝ q8 q229 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q228 (Cash.L.refute _ _ q227))
                                                   let q232 := Cash.Proof.node (Cash.Proof.node q169 q14) q229
                                                   have q233 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q82) q85
                                                     (@Cash.Proof.aj ℝ q8 q41 q217) (@Cash.Proof.both ℝ _ _ q229 q41 q217 q169 _ q169 (@Cash.Proof.left1 ℝ _ q169 q14 q41 _ q169 q44 (@Cash.Proof.azr ℝ _ q169)) (@Cash.Proof.cLeaf ℝ _ q216 _ _
                                                     (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q169))
                                                   have q234 := @Cash.L.weaken ℝ _ q82 1 3 rfl (Cash.L.refute _ _ q87)
                                                   have q235 := fun (q231 : Cash.L.D q232 3) => Cash.L.orClash _ _ _ _ q233 q234 q231
                                                   have q236 := @Cash.L.unpackD ℝ q8 q232 Cash.Proof.Kind.eq (Cash.L.refute _ _ q235)
                                                   have q237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q216) rfl
                                                   have q238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q162) rfl
                                                   have q239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q13) (@Eq.refl Bool true)
                                                   let q240 := Cash.Proof.node q163 q41
                                                   have q241 := @Cash.Proof.mulL ℝ _ q169 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q163 q41 q240 q238 q239 (@Cash.Proof.aj ℝ q8 q163 q41)
                                                   have q242 := Cash.Proof.mulL _ _ _ _ _ _ q241 q237 (@Cash.Proof.aj ℝ q8 q240 q217)
                                                   have q243 := @Cash.Proof.cLeaf ℝ q8 q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                   have q244 := Cash.Proof.right1 _ _ _ _ _ q243 (@Cash.Proof.azr ℝ q8 q240)
                                                   have q245 := Cash.Proof.hadd _ _ _ _ _ q230 (Cash.Proof.heqMul _ _ _ q236 q242) q244
                                                   have q246 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q214 q245 (@Cash.Proof.ajs ℝ q8 q166 q240)
                                                   have q247 := @Cash.Proof.cLeaf ℝ q8 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                   have q248 := Cash.Proof.right0 _ _ _ _ _ q247 (@Cash.Proof.azl ℝ q8 q41)
                                                   let q249 := Cash.Proof.node q45 q41
                                                   have q250 := @Cash.Proof.left1 ℝ _ q45 q169 q240 q41 q249 q248 (@Cash.Proof.aj ℝ q8 q45 q41)
                                                   have q251 := Cash.Proof.both _ _ _ _ _ _ _ q250 q194 (@Cash.Proof.azr ℝ q8 q249)
                                                   have q254 := fun (q1 : ¬q2 * q3 / q5 / q6 ≤ 1) => have q151 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q150 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q157 := (Cash.L.negD _ _ 2 q156
                                                     (Cash.L.negD _ _ 1 q154 (Cash.L.packD _ _ q151)) :); have q159 := (fun (q145 : Cash.L.D q72 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q60)
                                                     (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q146 (@Cash.Proof.azr ℝ q8 q72) _ 1 1 _ (@Cash.L.topD ℝ q8 q60) q19 q157 q145 rfl :); have q160 := (@Cash.L.unpackD ℝ q8 q72 Cash.Proof.Kind.gt
                                                     (Cash.L.refute _ _ q159) :); have q185 := (Cash.Proof.hadd _ _ _ _ _ q160 (Cash.Proof.heqMul _ _ _ q178 q184) (@Cash.Proof.right0 ℝ _ q182 q170 q72 _ _
                                                     (@Cash.Proof.right1 ℝ _ q133 q169 q72 _ _ (@Cash.Proof.aj ℝ _ q72 q169) (@Cash.Proof.aj ℝ _ q133 _)) (@Cash.Proof.aj ℝ _ _ q170)) :);
                                                     have q186 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q141 q144) q185 (@Cash.Proof.both ℝ _ q45 _ _ q170 _ _ _ (@Cash.Proof.right1 ℝ _ q133 _ q45 _ _
                                                     (@Cash.Proof.aj ℝ _ q45 _) (@Cash.Proof.aj ℝ _ q133 _)) (@Cash.Proof.aj ℝ _ _ q170) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                     have q193 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q138 q186 q192 :); have q252 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q193 q246 q251 :);
                                                     have q253 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q49 q252 q46 :); (Cash.Proof.hfalse q253 :)
                                                   exact Classical.byContradiction q254)
  constructor <;> (first
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      let q2 := rdLog K
                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      have q5 := @NumberField.to_charZero _ _ qi2
                      have q6 := @Cash.Rules.div_rule ℝ q4 (Nat.cast t.m * Band.ell t.b) (Nat.cast (finrank ℚ K))
                      have q7 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps)
                      have q8 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.m) _ _ _ 1 q7) rfl
                      have q9 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast t.m)) (@Cash.Proof.normAtom ℝ q4 (Band.ell t.b)) q8
                      let q10 : ℝ := (Nat.cast (finrank ℚ K))⁻¹
                      have q11 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q10 1 Cash.Proof.eps)
                      have q12 := Cash.Proof.preL (Nat.cast t.m) _ _ _ 1 (Cash.Proof.preL (Band.ell t.b) _ _ _ 1 q11)
                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q12 (@Eq.refl Bool true)
                      have q14 := Cash.Proof.normMul _ _ _ _ _ q9 (@Cash.Proof.normAtom ℝ q4 q10) q13
                      let q15 : ℝ := (Nat.cast t.L)⁻¹
                      let q16 := Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.ell t.b) 1 (Cash.Proof.pre q10 1 Cash.Proof.eps))
                      have q17 := Cash.Proof.preR q15 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q16)
                      have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 (@Eq.refl Bool true)
                      have q19 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans q6 q14) (@Cash.Proof.normAtom ℝ q4 q15) q18
                      let q20 := Cash.Proof.pre q15 1 q16
                      have q21 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q22 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ _) q19) q21
                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q22 (@Cash.Proof.aj ℝ _ _ _)
                      have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 j
                      let q25 := Cash.Proof.pre (fuel t K w) 1 Cash.Proof.eps
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                      have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) (@Eq.refl Bool true)
                      let q28 := Cash.Proof.pre q15 1 Cash.Proof.eps
                      let q29 := Cash.Proof.pre w 1 q28
                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) (@Eq.refl Bool true)
                      let q31 := Cash.Proof.leaf ⟨2, 0, 0⟩ q20
                      let q32 := Cash.Proof.leaf ⟨0, 2, 0⟩ q29
                      have q33 := Cash.Proof.mulL _ _ _ _ _ _ q27 q30 (@Cash.Proof.aj ℝ q4 q31 q32)
                      let q34 := Cash.Proof.node q31 q32
                      have q35 := @Cash.Proof.aj ℝ q4 q34 (Cash.Proof.leaf ⟨2, 0, 0⟩ q25)
                      let q36 := Cash.Proof.pre q2 1 Cash.Proof.eps
                      let q37 := Cash.Proof.pre q15 1 q36
                      have q38 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q37) (@Eq.refl Bool true)
                      let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                      let q40 := Cash.Proof.node q34 (Cash.Proof.leaf ⟨2, 0, 0⟩ q25)
                      have q41 := Cash.Proof.mulL _ _ _ _ _ _ q38 (Cash.Proof.mulL _ _ _ _ _ _ q33 q26 q35) (@Cash.Proof.aj ℝ q4 q39 q40)
                      have q42 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q43 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q44 := @Cash.Proof.cLeaf ℝ q4 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q45 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ q20
                      let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q29
                      let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q20
                      let q49 := Cash.Proof.leaf ⟨0, 1, 0⟩ q29
                      have q50 := @Cash.Proof.both ℝ _ q46 q47 q48 q49 Cash.Proof.z Cash.Proof.z Cash.Proof.z q44 q45 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q51 := Cash.Proof.both _ _ _ _ _ _ _ q50 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q52 := Cash.Proof.both _ _ _ _ _ _ _ q42 q51 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q53 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q28)
                      have q54 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                      have q55 := @Cash.Proof.normMul ℝ _ w q15 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q28) q47 (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normAtom ℝ q4 q15) q54
                      have q56 := Eq.trans (@Cash.Rules.div_rule ℝ q4 w (Nat.cast t.L)) q55
                      have q57 := @Cash.Rules.div_rule ℝ q4 (q2 / 2) (Nat.cast t.L)
                      have q58 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q59 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q58
                      have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q36) rfl
                      have q61 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q59 q60
                      have q62 := Cash.Proof.preR q15 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q36)
                      have q63 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q62 rfl
                      have q64 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 2) q61) (@Cash.Proof.normAtom ℝ q4 q15) q63
                      have q65 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q66 := Cash.Proof.normSub _ _ _ _ _ q56 (Cash.Proof.normNeg _ _ _ (Eq.trans q57 q64) q65) (@Cash.Proof.ajs ℝ _ q47 _)
                      have q67 := Cash.Proof.normSub _ _ _ _ _ q66 q22 (@Cash.Proof.left1 ℝ _ _ q47 q46 _ _ (@Cash.Proof.ajs ℝ _ q47 q46) (@Cash.Proof.aj ℝ _ _ _))
                      have q68 := @Cash.Proof.cLeaf ℝ q4 q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (fuel t K w)) q68
                      let q70 := Cash.Proof.node q46 q47
                      let q71 := Cash.Proof.leaf ⟨0, 1, 0⟩ q25
                      let q72 := Cash.Proof.leaf ⟨0, 1, 1⟩ q37
                      have q73 := @Cash.Proof.aj ℝ q4 q72 (Cash.Proof.node q70 q71)
                      have q74 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q70 q71) q73
                      have q75 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q67 q69 q74) e
                      have q76 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q41 (Cash.L.negD _ _ 4 q52 (Cash.L.packD _ _ q75))
                      have q77 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q39 q40) Cash.Proof.Kind.eq q76
                      have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                      have q79 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q25) rfl
                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q20) rfl
                      have q81 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q29) rfl
                      let q82 := Cash.Proof.node q48 q49
                      have q83 := @Cash.Proof.mulL ℝ _ q31 q32 (Cash.Proof.leaf ⟨1, 0, 1⟩ Cash.Proof.eps) q48 q49 q82 q80 q81 (@Cash.Proof.aj ℝ q4 q48 q49)
                      let q84 := Cash.Proof.leaf ⟨1, 0, 0⟩ q25
                      have q85 := Cash.Proof.mulL _ _ _ _ _ _ q83 q79 (@Cash.Proof.aj ℝ q4 q82 q84)
                      have q86 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q37) (Cash.Proof.node q82 q84)
                      have q87 := Cash.Proof.heqMul _ _ _ q77 (Cash.Proof.mulL _ _ _ _ _ _ q78 q85 q86)
                      have q88 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ q72 _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 2) q61) (Cash.Proof.normNeg _ _ _ (Eq.trans q57 q64) q65)
                        (@Cash.Proof.ajs ℝ _ _ q72)) i
                      have q89 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q90 := Cash.Proof.both _ _ _ _ _ _ _ q42 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q36) rfl
                      have q92 := Cash.Proof.mulL _ _ _ _ _ _ q38 q91 (@Cash.Proof.aj ℝ _ q39 _)
                      have q93 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q92 (Cash.L.negD _ _ 5 q90 (Cash.L.packD _ _ q88))
                      have q94 := @Cash.Proof.cLeaf ℝ q4 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q95 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q96 := Cash.Proof.both _ _ _ _ _ _ _ q94 q95 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q97 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q37) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q96 q93)
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q37) rfl
                      have q99 := Cash.Proof.mulL _ _ _ _ _ _ q98 q60 (@Cash.Proof.aj ℝ _ q72 _)
                      have q100 := Cash.Proof.hmul _ _ _ _ _ q97 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q99
                      have q101 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q102 := @Cash.Proof.cLeaf ℝ q4 q36 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      have q103 := Cash.Proof.both _ _ _ _ _ _ _ q43 q102 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q104 := Cash.Proof.both _ _ _ _ _ _ _ q45 q103 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q105 := Cash.Proof.both _ _ _ _ _ _ _ q101 q104 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q106 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q107 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q106
                      have q108 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q47 _ _ q56 (@Cash.Proof.normNeg ℝ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q2 2) q61) q89) (@Cash.Proof.aj ℝ _ q47 _)) q107
                        (@Cash.Proof.ajs ℝ _ _ _)
                      let q109 := Cash.Proof.leaf ⟨0, 1, 1⟩ q36
                      let q110 := Cash.Proof.node q71 q109
                      have q111 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q109 q71) (@Cash.Proof.aj ℝ q4 q47 q110)
                      let q112 := Cash.Proof.node q47 q110
                      have q113 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q112
                      have q114 := Cash.Proof.normSub _ _ _ _ _ q108 q69 (Cash.Proof.left1 _ _ _ _ _ q111 q113)
                      have q116 := @Cash.Proof.cLeaf ℝ q4 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q117 := Cash.Proof.both _ _ _ _ _ _ _ q68 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q118 := Cash.Proof.both _ _ _ _ _ _ _ q116 q117 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q119 := Cash.Proof.both _ _ _ _ _ _ _ q106 q118 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q122 := @Cash.Proof.ajs ℝ q4 q72 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q123 := @Cash.Proof.right1 ℝ _ q71 q109 (Cash.Proof.leaf ⟨1, 0, 1⟩ q36) Cash.Proof.z q71 q89 (@Cash.Proof.azr ℝ q4 q71)
                      have q124 := Cash.Proof.right1 _ _ _ _ _ q123 (@Cash.Proof.aj ℝ q4 q47 q71)
                      have q125 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q72) (Cash.Proof.node q47 q71)
                      have q127 := @Cash.Proof.left1 ℝ _ q48 q49 q47 Cash.Proof.z q48 q116 (@Cash.Proof.azr ℝ q4 q48)
                      have q128 := @Cash.Proof.both ℝ _ q82 q84 q47 q71 q48 Cash.Proof.z q48 q127 q68 (@Cash.Proof.azr ℝ q4 q48)
                      have q129 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q48
                      have q130 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                      have q131 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q65 q130) q128 q129
                      have q133 := Cash.Proof.both _ _ _ _ _ _ _ q106 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q135 := fun (q1 : ¬w / Nat.cast t.L - q2 / 2 - 1 ≤ fuel t K w) => have q115 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q114 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q120 := (Cash.L.negD _ _ 2 q119
                        (Cash.L.negD _ _ 1 q105 (Cash.L.packD _ _ q115)) :); have q121 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q112) Cash.Proof.Kind.gt q120 :);
                        have q126 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q100 q121 (Cash.Proof.both _ _ _ _ _ _ _ q122 q124 q125) :); have q132 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87 q126 q131 :);
                        have q134 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q24)) q132 q133 :); (Cash.Proof.hfalse q134 :)
                      exact Classical.byContradiction q135)
                   | (set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1 qi2
                      let q2 : ℝ := Nat.cast t.L
                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                      let q5 := q2⁻¹
                      let q6 : ℝ := Nat.cast t.m
                      have q7 := @NumberField.to_charZero _ _ qi2
                      let q8 : ℝ := Nat.cast (finrank ℚ K)
                      let q9 := q8⁻¹
                      let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
                      let q11 := Cash.Proof.pre (Band.ell t.b) 1 q10
                      let q12 := Cash.Proof.pre q6 1 q11
                      let q13 := Cash.Proof.pre q5 1 q12
                      let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
                      have q15 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q12)
                      have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
                      let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                      have q19 := @Cash.Proof.preL ℝ _ (Band.ell t.b) Cash.Proof.eps q10 q10 1 (@Cash.Proof.epsL ℝ q4 q10)
                      let q20 := Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps
                      have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q6 q20 q10 q11 1 q19) (@Eq.refl Bool true)
                      have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 t.m)
                      have q24 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (Band.ell_pos t.b)
                      have q25 := Cash.Proof.preL q6 _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q20)
                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                      have q28 := fun (q22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q6 1 q20)) 2) => Cash.L.Product.conflict _ _ _ q26 5 1 _ (Cash.L.packD _ _ q23) (Cash.L.packD _ _ q24) q22 (@Eq.refl Bool true)
                      have q35 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q8 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q36 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q8) q35
                      have q37 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q8 1 Cash.Proof.eps))
                      have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q36 q37
                      have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ _ _))
                        (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 (finrank ℚ K))
                      have q42 := fun (q34 : q8 < 0) => have q39 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q38 q34 :); have q41 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q39) (Cash.L.negD _ _ 5 q35 (Cash.L.packD _ _ q40)) :);
                        (Cash.L.botD _ q41 :)
                      have q44 := fun (q29 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 2) => have q33 := (fun (q30 : 0 ≤ q9) => have q31 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 _ _ _ _
                        (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q30 :); have q32 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q31) q29 :);
                        (Cash.L.botD _ q32 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q8)) q33 q42 :)
                      have q46 := fun (q17 : Cash.L.D q18 2) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q28) (Cash.L.refute _ _ q44) q17 rfl
                      let q48 := Cash.Proof.pre q5 1 Cash.Proof.eps
                      let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                      have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q51 (@Cash.Proof.azr ℝ q4 q49)
                      have q57 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q58 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q57
                      have q59 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                      have q60 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q58 q59
                      have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q51 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 t.L)
                      have q64 := fun (q56 : q2 < 0) => have q61 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q60 q56 :); have q63 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q61) (Cash.L.negD _ _ 5 q57 (Cash.L.packD _ _ q62)) :);
                        (Cash.L.botD _ q63 :)
                      have q66 := fun (q47 : Cash.L.D q49 2) => have q55 := (fun (q50 : 0 ≤ q5) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 q50 :); have q54 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q53) q47 :);
                        (Cash.L.botD _ q54 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q2)) q55 q64 :)
                      have q68 := fun (q3 : Cash.L.D q14 2) => Cash.L.Product.conflict _ _ _ q16 _ _ _ (Cash.L.refute _ _ q46) (Cash.L.refute _ _ q66) q3 rfl
                      have q69 := @Cash.L.unpackD ℝ q4 q14 Cash.Proof.Kind.ge (Cash.L.refute _ _ q68)
                      let q71 := rdLog K
                      let q72 := Cash.Proof.pre q5 1 (Cash.Proof.pre q71 1 Cash.Proof.eps)
                      let q73 := Cash.Proof.leaf ⟨1, 0, 0⟩ q72
                      have q74 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre q71 1 Cash.Proof.eps)
                      have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q5 _ _ _ 1 q74) rfl
                      have q76 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q71 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q71) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                        (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                      have q78 := fun (q70 : Cash.L.D q73 2) => Cash.L.Product.conflict _ _ _ q75 5 _ _ (Cash.L.packD _ _ q76) (Cash.L.refute _ _ q66) q70 rfl
                      have q79 := @Cash.L.unpackD ℝ q4 q73 Cash.Proof.Kind.ge (Cash.L.refute _ _ q78)
                      have q80 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q72) rfl
                      have q81 := Cash.Proof.hmul _ _ _ _ _ q79 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q80
                      have q82 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      let q83 := Cash.Proof.pre (fuel t K w) 1 Cash.Proof.eps
                      have q84 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q85 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                      let q86 := Cash.Proof.pre w 1 q48
                      have q87 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q88 := Cash.Proof.both _ _ _ _ _ _ _ q85 q87 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q89 := Cash.Proof.both _ _ _ _ _ _ _ q88 q84 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q90 := Cash.Proof.both _ _ _ _ _ _ _ q82 q89 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q91 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q48)
                      have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q91 rfl
                      let q93 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                      have q94 := @Cash.Proof.normMul ℝ _ w q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) q49 q93 (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normAtom ℝ q4 q5) q92
                      have q95 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      have q96 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                      have q97 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q96
                      have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q74 rfl
                      have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q71) q97 q98
                      have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (Cash.Proof.preR q5 _ _ _ 1 q74) rfl
                      have q101 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 q71 2) q99) (@Cash.Proof.normAtom ℝ q4 q5) q100
                      have q102 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q71 / 2) q2) q101
                      have q103 := @Cash.Proof.cLeaf ℝ q4 q72 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                      have q104 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 w q2) q94) (Cash.Proof.normNeg _ _ _ q102 q103) (@Cash.Proof.ajs ℝ _ q93 _)
                      have q105 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (q6 * Band.ell t.b) q8) (@Cash.Proof.normMul ℝ _ _ q9 _ _ q18 (@Cash.Proof.normMul ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q6) (@Cash.Proof.normAtom ℝ _ _) q26)
                        (@Cash.Proof.normAtom ℝ _ q9) q21)
                      let q106 := q6 * Band.ell t.b / q8
                      have q107 := @Cash.Proof.normMul ℝ _ q106 q5 q18 q49 q14 q105 (@Cash.Proof.normAtom ℝ q4 q5) q16
                      have q108 := @Cash.Proof.cLeaf ℝ q4 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      let q109 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
                      have q110 := @Cash.Proof.normNeg ℝ _ (q106 / q2) q14 q109 (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q2) q107) q108
                      have q111 := Cash.Proof.normSub _ _ _ _ _ q104 q110 (@Cash.Proof.ajs ℝ _ _ q109)
                      have q112 := @Cash.Proof.cLeaf ℝ q4 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                      have q113 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (fuel t K w)) q112
                      let q114 := Cash.Proof.leaf ⟨0, 1, 1⟩ q72
                      let q115 := Cash.Proof.node q114 q93
                      let q116 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
                      let q117 := Cash.Proof.node q115 q116
                      have q118 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q115 q116) (@Cash.Proof.aj ℝ q4 q109 q117)
                      have q119 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q111 q113 q118) e
                      let q120 := Cash.Proof.leaf ⟨1, 0, 1⟩ q72
                      let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q86
                      let q122 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
                      let q123 := Cash.Proof.node (Cash.Proof.node q120 q121) q122
                      have q124 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q14 q123) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q90 (Cash.L.packD _ _ q119))
                      have q125 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q13) (@Eq.refl Bool true)
                      have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q72) rfl
                      have q127 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) (@Eq.refl Bool true)
                      have q128 := @Cash.Proof.mulL ℝ _ q120 q121 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q114 q93 q115 q126 q127 (@Cash.Proof.aj ℝ q4 q114 q93)
                      have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q83) rfl
                      have q130 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q120 q121) q122 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q115 q116 q117 q128 q129 (@Cash.Proof.aj ℝ q4 q115 q116)
                      have q131 := @Cash.Proof.mulL ℝ _ q14 q123 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q109 q117 (Cash.Proof.node q109 q117) q125 q130 (@Cash.Proof.aj ℝ q4 q109 q117)
                      have q132 := Cash.Proof.both _ _ _ _ _ _ _ q87 q84 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q133 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                      have q134 := @Cash.Proof.both ℝ _ q121 q122 q93 q116 Cash.Proof.z Cash.Proof.z Cash.Proof.z q133 q112 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                      have q138 := @Cash.Proof.left1 ℝ _ q114 q93 q121 Cash.Proof.z q114 q87 (@Cash.Proof.azr ℝ q4 q114)
                      have q139 := @Cash.Proof.both ℝ _ q115 q116 q121 q122 q114 Cash.Proof.z q114 q138 q84 (@Cash.Proof.azr ℝ q4 q114)
                      have q140 := @Cash.Proof.left1 ℝ _ q109 q117 (Cash.Proof.node q121 q122) q114 (Cash.Proof.node q109 q114) q139 (@Cash.Proof.aj ℝ q4 q109 q114)
                      have q142 := Cash.Proof.right1 _ _ _ _ _ q103 (@Cash.Proof.azr ℝ q4 q109)
                      have q145 := fun (q1 : ¬fuel t K w ≤ w / q2) => have q135 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q122 q121 _ (@Cash.Proof.normAtom ℝ q4 (fuel t K w))
                        (@Cash.Proof.normNeg ℝ _ _ q93 q121 (Eq.trans (@Cash.Rules.div_rule ℝ q4 w q2) q94) q87) (@Cash.Proof.ajs ℝ _ q122 q121)) (Cash.Proof.negLE _ _ _ q1) :); have q136 := (@Cash.L.negD ℝ _ (Cash.Proof.node q121 q122)
                        (Cash.Proof.node q93 q116) 1 q134 (Cash.L.packD _ _ q135) :); have q137 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q121 q122) Cash.Proof.Kind.gt (Cash.L.negD _ _ 2 q132 q136) :);
                        have q141 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q124 q131) q137 q140 :); have q143 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q81 q141 q142 :);
                        have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q69 q143 q108 :); (Cash.Proof.hfalse q144 :)
                      exact Classical.byContradiction q145))

theorem fuel_upper (w : ℝ) :
    t.fuel K w ≤ (w - rdLog K / 2) / t.L :=
  div_le_div_of_nonneg_right (sub_le_self _ (by (set_option backward.isDefEq.respectTransparency false in
                                                 rename_i qi1 qi2
                                                 have q2 := @NumberField.to_charZero _ _ qi2
                                                 let q3 : ℝ := Nat.cast (finrank ℚ K)
                                                 let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                 let q5 := q3⁻¹
                                                 have q6 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q5 1 Cash.Proof.eps)
                                                 have q7 := Cash.Proof.preL (Nat.cast t.m) _ _ _ 1 (Cash.Proof.preL (Band.ell t.b) _ _ _ 1 q6)
                                                 have q8 := @Cash.Proof.mLeaf _ q4 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 (@Eq.refl Bool true)
                                                 have q10 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 t.m)
                                                 have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Band.ell_pos t.b)
                                                 have q12 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps)
                                                 have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (Nat.cast t.m) _ _ _ 1 q12) rfl
                                                 have q15 := fun (q9 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.ell t.b) 1 Cash.Proof.eps))) 2) => Cash.L.Product.conflict _ _ _ q13 5 1 _
                                                   (Cash.L.packD _ _ q10) (Cash.L.packD _ _ q11) q9 (@Eq.refl Bool true)
                                                 have q22 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) q22
                                                 have q24 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                 have q25 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q23 q24
                                                 have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 (finrank ℚ K))
                                                 have q29 := fun (q21 : q3 < 0) => have q26 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q25 q21 :); have q28 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q26) (Cash.L.negD _ _ 5 q22
                                                   (Cash.L.packD _ _ q27)) :); (Cash.L.botD _ q28 :)
                                                 have q31 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 Cash.Proof.eps)) 2) => have q20 := (fun (q17 : 0 ≤ q5) =>
                                                   have q18 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                   (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q17 :); have q19 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q18) q16 :); (Cash.L.botD _ q19 :) :);
                                                   (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q3)) q20 q29 :)
                                                 have q32 := @Cash.Rules.div_rule ℝ q4 (Nat.cast t.m * Band.ell t.b) q3
                                                 have q33 := Eq.trans q32 (@Cash.Proof.normMul ℝ _ _ q5 _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) q13)
                                                   (@Cash.Proof.normAtom ℝ _ q5) q8)
                                                 have q34 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.ell t.b) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q33 q34) (@Cash.Proof.azl ℝ _ _)
                                                 have q37 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast t.m) 1 (Cash.Proof.pre (Band.ell t.b) 1 (Cash.Proof.pre q5 1 Cash.Proof.eps))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q39 := fun (q1 : ¬0 ≤ Nat.cast t.m * Band.ell t.b / q3) => have q36 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q35 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                                   (Cash.L.Product.conflict _ _ _ q8 _ _ 2 (Cash.L.refute _ _ q15) (Cash.L.refute _ _ q31) (Cash.L.negD _ _ 1 q37 (Cash.L.packD _ _ q36)) rfl :)
                                                 exact Classical.byContradiction q39))) (by positivity)

set_option maxHeartbeats 4000000 in
theorem fuel_gap (w : ℝ) :
    (w - rdLog K / 2) / t.L ≤ t.fuel K w + t.b.ell := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q1 := rdLog K
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := w - q1 / 2
   let q4 : ℝ := Nat.cast t.m
   let q5 := Band.ell t.b
   have q6 := @NumberField.to_charZero _ _ qi2
   let q7 : ℝ := Nat.cast (finrank ℚ K)
   let q8 := q4 * q5 / q7
   let q9 : ℝ := Nat.cast t.L
   let q10 := q3 / q9
   have q11 := @congrArg _ Prop _ _ (fun _a => q10 ≤ _a + q5) (@sub_div ℝ instDivisionRing q3 q8 q9)
   let q13 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q14 := Cash.Proof.pre q5 1 Cash.Proof.eps
   have q15 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q14)
   have q16 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q15 rfl
   have q17 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q4) (@Cash.Proof.normAtom ℝ q13 q5) q16
   let q18 := q7⁻¹
   let q19 := Cash.Proof.pre q18 1 Cash.Proof.eps
   have q20 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q19)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q4 _ _ _ 1 q20) (@Eq.refl Bool true)
   have q22 := Cash.Proof.normMul _ _ _ _ _ q17 (@Cash.Proof.normAtom ℝ q13 q18) q21
   have q23 := Eq.trans (@Cash.Rules.div_rule ℝ q13 (q4 * q5) q7) q22
   let q24 := q9⁻¹
   let q25 := Cash.Proof.pre q4 1 (Cash.Proof.pre q5 1 q19)
   have q26 := Cash.Proof.preR q24 _ _ _ 1 (@Cash.Proof.epsR ℝ q13 q25)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := Cash.Proof.normMul _ _ _ _ _ q23 (@Cash.Proof.normAtom ℝ q13 q24) q27
   let q29 := Cash.Proof.pre q24 1 q25
   have q30 := @Cash.Proof.cLeaf ℝ q13 q29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q31 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q13 q8 q9) q28) q30
   have q32 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q5) q31 (@Cash.Proof.aj ℝ _ _ _)
   let q35 := Cash.Proof.pre (log q9) 1 Cash.Proof.eps
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
   let q37 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
   let q39 := Cash.Proof.pre (Cash.L.Lg q38) 1 Cash.Proof.eps
   let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q39
   let q41 := Cash.Proof.node q36 q40
   have q43 := @Cash.Proof.cLeaf ℝ q13 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q44 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q38 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q38 q43 (@Cash.Proof.azl ℝ q13 q38)
   have q45 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q13 (⟨1, 0, 0⟩) rfl)
   have q46 := @Cash.Proof.cLeaf ℝ q13 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q47 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q13) q46
   have q48 := @Cash.Proof.ajs ℝ q13 q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q4) q47 q48
   have q50 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q49 (And.left (mL t))
   have q51 := @Cash.Proof.cLeaf ℝ q13 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q52 := Cash.Proof.both _ _ _ _ _ _ _ q43 q51 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q53 := @Cash.Proof.cLeaf ℝ q13 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q54 := Cash.Proof.both _ _ _ _ _ _ _ q46 q53 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q55 := Cash.L.negD _ _ 6 q54 (Cash.L.negD _ _ 5 q52 (Cash.L.packD _ _ q50))
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q39
   have q58 := fun (q42 : Cash.L.D q38 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q38) (@Cash.L.linkOne ℝ q13 Cash.L.Rules.realLaw) q44 (@Cash.Proof.azr ℝ q13 q56) _ 1 5 _ q42 q45 q55
     (@Cash.L.topD ℝ q13 q56) (@Eq.refl Bool true)
   have q59 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q9 q4 _ _ _ (@Cash.Proof.normAtom ℝ _ q9) (@Cash.Proof.normNeg ℝ _ q4 q38 _ (@Cash.Proof.normAtom ℝ q13 q4) q51) (@Cash.Proof.ajs ℝ _ _ _)) (And.left
     (And.right (mL t)))
   let q60 := Cash.Proof.pre q9 1 Cash.Proof.eps
   have q61 := @Cash.Proof.cLeaf ℝ q13 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q62 := Cash.Proof.both _ _ _ _ _ _ _ q53 q61 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q63 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q13 q9) (@Cash.Proof.normAtom ℝ q13 (log q9))
   have q64 := @Cash.Proof.cLeaf ℝ q13 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q65 := Cash.Proof.leaf ⟨1, 0, 0⟩ q60
   have q66 := @Cash.Proof.left1 ℝ _ q38 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60) q65 Cash.Proof.z q38 q64 (@Cash.Proof.azr ℝ q13 q38)
   have q67 := @Cash.Proof.cLeaf ℝ q13 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
   have q69 := @Cash.Proof.left0 ℝ _ q68 q56 q36 Cash.Proof.z q56 q67 (@Cash.Proof.azl ℝ q13 q56)
   have q70 := @Cash.Proof.cLeaf ℝ q13 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q71 := @Cash.Proof.cLeaf ℝ q13 q39 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q72 := @Cash.Proof.both ℝ _ q36 q40 q68 q56 Cash.Proof.z Cash.Proof.z Cash.Proof.z q70 q71 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q75 := fun (q34 : Cash.L.D q41 2) => have q73 := (@Cash.L.negD ℝ _ q41 (Cash.Proof.node q68 q56) 2 q72 q34 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q38) q63 q66 q69 _ _ 6 1 (Cash.L.refute _ _ q58) (@Cash.L.topD ℝ q13 q65) (Cash.L.negD _ _ 5 q62 (Cash.L.packD _ _ q59)) q73 (@Eq.refl Bool true) :)
   have q76 := @Cash.L.unpackD ℝ q13 q41 Cash.Proof.Kind.ge (Cash.L.refute _ _ q75)
   let q78 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 (Cash.Proof.pre q4 1 q19))
   let q79 := Cash.Proof.pre (Cash.L.Lg q78) 1 Cash.Proof.eps
   let q80 := Cash.Proof.leaf ⟨1, 0, 0⟩ q79
   let q81 := Cash.Proof.pre q24 1 Cash.Proof.eps
   let q82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 (Cash.Proof.pre q4 1 (Cash.Proof.pre q18 1 q81)))
   let q83 := Cash.Proof.pre (Cash.L.Lg q82) 1 Cash.Proof.eps
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   let q85 := Cash.Proof.pre (log q9⁻¹) 1 Cash.Proof.eps
   let q86 := Cash.Proof.leaf ⟨1, 0, 0⟩ q85
   let q87 := Cash.Proof.node (Cash.Proof.node q80 q84) q86
   have q88 := Cash.Proof.preL q18 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q81)
   have q89 := Cash.Proof.preL q5 _ _ _ 1 (Cash.Proof.preL q4 _ _ _ 1 q88)
   have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
   have q91 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q9 q9 q65 _ (@Cash.Proof.normAtom ℝ q13 q9) (@Cash.Proof.normAtom ℝ q13 q9) (@Cash.Proof.normAtom ℝ q13 q24)) (@Cash.Proof.normAtom ℝ q13 (log q9⁻¹))
   have q92 := @Cash.Proof.cLeaf ℝ q13 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q93 := @Cash.Proof.cLeaf ℝ q13 q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q95 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl ℝ q13 q94)
   have q96 := Cash.Proof.both _ _ _ _ _ _ _ q95 q92 (@Cash.Proof.azr ℝ q13 q94)
   have q97 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q78) q91 (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q82) q90 (@Cash.Proof.aj ℝ q13 q80 q86) q96
   let q101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q5 1 q37)
   have q102 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q5 _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q5) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q13 Cash.Proof.z))
     (@Cash.Proof.azr ℝ _ _)) (Band.ell_pos t.b)
   have q103 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q13 q37)
   have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q106 := fun (q100 : Cash.L.D q101 6) => Cash.L.Product.conflict _ _ _ q104 _ 1 _ (Cash.L.refute _ _ q58) (Cash.L.packD _ _ q102) q100 (@Eq.refl Bool true)
   have q108 := And.right (And.right (@Cash.Rules.inv_rule ℝ q13 q7))
   let q114 := Cash.Proof.pre q7 1 Cash.Proof.eps
   have q115 := @Cash.Proof.cLeaf ℝ q13 q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q116 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q7) q115
   have q117 := @Cash.Proof.azl ℝ q13 (Cash.Proof.leaf ⟨0, 1, 0⟩ q114)
   have q118 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q13) q116 q117
   have q121 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q7) q47 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
   have q122 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q43 q115 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) (Cash.L.packD _ _ q121)
   have q123 := @Cash.Proof.cLeaf ℝ q13 q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q124 := Cash.Proof.both _ _ _ _ _ _ _ q46 q123 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q126 := fun (q120 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q114) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q7 _ _ (@Cash.Proof.normAtom ℝ q13 q7) (@Cash.Proof.normAtom ℝ _ _))
     (@Cash.L.linkOne ℝ q13 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q43 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q120 q45 (Cash.L.negD _ _ 6 q124 q122) (@Cash.L.topD ℝ _ _) rfl
   have q128 := fun (q113 : q7 ≤ 0) => have q119 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q118 q113 :); have q127 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q119) (Cash.L.negD _ _ _ q115 (Cash.L.refute _ _ q126)) :);
     (Cash.L.botD _ q127 :)
   have q129 := fun (q107 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) 6) => have q112 := (fun (q109 : 0 < q18) => have q110 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q18 _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q18)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q109 :); have q111 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q110) q107 :); (Cash.L.botD _ q111 :) :);
     (Or.elim (And.left q108) q112 q128 :)
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q5 q37 q19 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q19 q19 1 (@Cash.Proof.epsL ℝ q13 q19))) rfl
   have q132 := fun (q99 : Cash.L.D q78 6) => Cash.L.Product.conflict _ _ _ q130 _ _ _ (Cash.L.refute _ _ q106) (Cash.L.refute _ _ q129) q99 (@Eq.refl Bool true)
   have q134 := And.right (And.right (@Cash.Rules.inv_rule ℝ q13 q9))
   have q143 := fun (q141 : Cash.L.D q65 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q38) q63 q66 q69 _ _ 6 7 (Cash.L.refute _ _ q58) q141 (Cash.L.negD _ _ 5 q62 (Cash.L.packD _ _ q59))
     (@Cash.L.negD ℝ _ q41 _ 7 q72 (@Cash.L.topD ℝ _ q41)) rfl
   have q145 := fun (q139 : q9 ≤ 0) => have q140 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q9 _ _ _ (@Cash.Proof.normZero ℝ q13) (@Cash.Proof.normNeg ℝ _ q9 q65 _ (@Cash.Proof.normAtom ℝ q13 q9) q61)
     (@Cash.Proof.azl ℝ _ _)) q139 :); have q144 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q140) (Cash.L.negD _ _ _ q61 (Cash.L.refute _ _ q143)) :); (Cash.L.botD _ q144 :)
   have q146 := fun (q133 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q81) 6) => have q138 := (fun (q135 : 0 < q24) => have q136 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q24 _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q24)
     (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q13) (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q135 :); have q137 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q136) q133 :); (Cash.L.botD _ q137 :) :);
     (Or.elim (And.left q134) q138 q145 :)
   have q148 := fun (q98 : Cash.L.D q82 6) => Cash.L.Product.conflict _ _ _ q90 _ _ _ (Cash.L.refute _ _ q132) (Cash.L.refute _ _ q146) q98 rfl
   have q149 := @Cash.L.weaken ℝ _ q82 1 3 rfl (Cash.L.refute _ _ q148)
   have q150 := @Cash.Proof.cLeaf ℝ q13 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q151 := @Cash.Proof.cLeaf ℝ q13 q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q152 := @Cash.Proof.cLeaf ℝ q13 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q153 := Cash.Proof.leaf ⟨0, 1, 0⟩ q79
   have q154 := @Cash.Proof.both ℝ _ q80 q84 q153 q94 Cash.Proof.z Cash.Proof.z Cash.Proof.z q151 q152 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q155 := Cash.Proof.both _ _ _ _ _ _ _ q154 q150 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q157 := fun (q77 : Cash.L.D q87 3) => Cash.L.orClash _ _ _ _ q97 q149 (Cash.L.negD _ _ _ q155 q77)
   have q158 := @Cash.L.unpackD ℝ q13 q87 Cash.Proof.Kind.eq (Cash.L.refute _ _ q157)
   have q159 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q68 _ _ (@Cash.Proof.normNeg ℝ _ _ q36 q68 (@Cash.Proof.normAtom ℝ q13 (log q9)) q70) (@Cash.Proof.normNeg ℝ _ _ q86 _ (@Cash.Proof.normAtom ℝ q13
     (log q9⁻¹)) q150) (@Cash.Proof.aj ℝ _ q68 _)) (And.right (And.right (Cash.L.Rules.inv q9)))
   have q160 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q68 _ q36 q86 _ _ _ q67 q92 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) (Cash.L.packD _ _ q159)
   have q161 := @Cash.L.unpackD ℝ q13 (Cash.Proof.node q36 q86) Cash.Proof.Kind.eq q160
   have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q35) rfl
   have q163 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q85) rfl
   have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ _ q68 _)
   let q166 := Cash.Proof.pre (Cash.L.Lg q101) 1 Cash.Proof.eps
   let q167 := Cash.Proof.leaf ⟨1, 0, 0⟩ q166
   let q168 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) 1 Cash.Proof.eps
   let q169 := Cash.Proof.leaf ⟨0, 1, 0⟩ q168
   let q170 := Cash.Proof.node (Cash.Proof.node q167 q169) q40
   have q171 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q38) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q101) q104 (@Cash.Proof.ajs ℝ _ q56 _)
     (@Cash.Proof.both ℝ _ _ q40 _ q56 q167 _ q167 (@Cash.Proof.left1 ℝ _ q167 q169 _ _ q167 (@Cash.Proof.cLeaf ℝ _ q168 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ q167)) q71 (@Cash.Proof.azr ℝ _ q167))
   have q172 := @Cash.L.weaken ℝ _ q101 1 3 rfl (Cash.L.refute _ _ q106)
   have q173 := fun (q165 : Cash.L.D q170 3) => Cash.L.orClash _ _ _ _ q171 q172 q165
   have q174 := @Cash.L.unpackD ℝ q13 q170 Cash.Proof.Kind.eq (Cash.L.refute _ _ q173)
   have q175 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q39) (@Eq.refl Bool true)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q166) rfl
   have q177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q168) (@Eq.refl Bool true)
   let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q166
   let q179 := Cash.Proof.leaf ⟨1, 0, 0⟩ q168
   have q180 := Cash.Proof.mulL _ _ _ _ _ _ q176 q177 (@Cash.Proof.aj ℝ q13 q178 q179)
   let q181 := Cash.Proof.node q178 q179
   have q182 := Cash.Proof.mulL _ _ _ _ _ _ q180 q175 (@Cash.Proof.aj ℝ q13 q181 q56)
   let q184 := Cash.Proof.node q94 q169
   have q185 := @Cash.Proof.cLeaf ℝ q13 q168 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q186 := @Cash.Proof.left1 ℝ _ q94 q169 q179 Cash.Proof.z q94 q185 (@Cash.Proof.azr ℝ q13 q94)
   have q187 := Cash.Proof.normMul _ _ _ _ _ (@Eq.trans ℝ q8 _ q78 (@Cash.Rules.div_rule ℝ q13 (q4 * q5) q7) (@Cash.Proof.normMul ℝ _ _ q18 q101 _ q78 (@Cash.Proof.normMul ℝ _ q4 q5 q38 _ q101 (@Cash.Proof.normAtom ℝ q13 q4)
     (@Cash.Proof.normAtom ℝ q13 q5) q104) (@Cash.Proof.normAtom ℝ q13 q18) q130)) (@Cash.Proof.normAtom ℝ q13 q24) q90
   have q188 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q189 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 q5) q188
   have q190 := @Cash.Proof.aj ℝ q13 q82 (Cash.Proof.leaf ⟨0, 1, 0⟩ q14)
   have q191 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q13 q8 q9) q187) q189 q190
   have q193 := @Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)
   have q194 := @Cash.Proof.cLeaf ℝ q13 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q195 := Cash.Proof.left1 _ _ _ _ _ q194 (@Cash.Proof.azr ℝ q13 q82)
   have q199 := @Cash.Proof.cLeaf ℝ q13 q168 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q200 := @Cash.Proof.left1 ℝ _ q178 q179 q169 Cash.Proof.z q178 q199 (@Cash.Proof.azr ℝ q13 q178)
   let q201 := Cash.Proof.node q94 q178
   have q202 := @Cash.Proof.right1 ℝ _ q94 q169 q181 q178 q201 q200 (@Cash.Proof.aj ℝ q13 q94 q178)
   have q203 := Cash.Proof.left0 _ _ _ _ _ q202 (@Cash.Proof.aj ℝ q13 q201 q56)
   have q206 := @Cash.Proof.right0 ℝ _ q94 q178 q84 Cash.Proof.z q178 q152 (@Cash.Proof.azl ℝ q13 q178)
   let q207 := Cash.Proof.node q68 q178
   have q208 := @Cash.Proof.right1 ℝ _ q68 q201 q84 q178 q207 q206 (@Cash.Proof.aj ℝ q13 q68 q178)
   have q209 := Cash.Proof.left1 _ _ _ _ _ q208 (@Cash.Proof.aj ℝ q13 q80 q207)
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ q209 (@Cash.Proof.right0 ℝ _ _ q56 q86 _ q56 q150 (@Cash.Proof.azl ℝ q13 q56)) (@Cash.Proof.aj ℝ _ _ q56)
   let q212 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
   have q213 := @Cash.Proof.cLeaf ℝ q13 q212 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q214 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 (log q7)) q213
   let q215 := Cash.Proof.pre (log q7⁻¹) 1 Cash.Proof.eps
   have q216 := @Cash.Proof.cLeaf ℝ q13 q215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q13 (log q7⁻¹)) q216
   let q218 := Cash.Proof.leaf ⟨0, 1, 0⟩ q212
   let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q215
   have q220 := Cash.Proof.normSub _ _ _ _ _ q214 q217 (@Cash.Proof.aj ℝ q13 q218 q219)
   have q221 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q220 (And.right (And.right (Cash.L.Rules.inv q7)))
   have q222 := @Cash.Proof.cLeaf ℝ q13 q212 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q223 := @Cash.Proof.cLeaf ℝ q13 q215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q224 := Cash.Proof.leaf ⟨1, 0, 0⟩ q212
   let q225 := Cash.Proof.leaf ⟨1, 0, 0⟩ q215
   have q226 := @Cash.Proof.both ℝ _ q218 q219 q224 q225 Cash.Proof.z Cash.Proof.z Cash.Proof.z q222 q223 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q227 := @Cash.L.unpackD ℝ q13 (Cash.Proof.node q224 q225) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q226 (Cash.L.packD _ _ q221))
   have q228 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q212) (@Eq.refl Bool true)
   have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q215) rfl
   have q230 := @Cash.Proof.mulL ℝ _ q224 q225 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q218 q219 (Cash.Proof.node q218 q219) q228 q229 (@Cash.Proof.aj ℝ q13 q218 q219)
   let q232 := Cash.Proof.node q80 q178
   let q233 := Cash.Proof.node q232 q219
   have q234 := @Cash.Proof.cLeaf ℝ q13 q166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q235 := Cash.Proof.left1 _ _ _ _ _ q234 (@Cash.Proof.azr ℝ q13 q80)
   have q236 := @Cash.Proof.both ℝ _ q232 q219 q167 q225 q80 Cash.Proof.z q80 q235 q223 (@Cash.Proof.azr ℝ q13 q80)
   have q237 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q7 q7 _ _ (@Cash.Proof.normAtom ℝ q13 q7) (@Cash.Proof.normAtom ℝ q13 q7) (@Cash.Proof.normAtom ℝ q13 q18)) (@Cash.Proof.normAtom ℝ q13 (log q7⁻¹))
   have q238 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q101) q237 (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q78) q130 (@Cash.Proof.aj ℝ q13 q167 q225) q236
   have q239 := @Cash.L.weaken ℝ _ q78 1 3 rfl (Cash.L.refute _ _ q132)
   have q240 := fun (q231 : Cash.L.D q233 3) => Cash.L.orClash _ _ _ _ q238 q239 q231
   have q241 := @Cash.L.unpackD ℝ q13 q233 Cash.Proof.Kind.eq (Cash.L.refute _ _ q240)
   have q242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q215) rfl
   have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q13 q79) (@Eq.refl Bool true)
   have q244 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q13 q166) rfl
   let q245 := Cash.Proof.node q153 q167
   have q246 := @Cash.Proof.mulL ℝ _ q80 q178 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q153 q167 q245 q243 q244 (@Cash.Proof.aj ℝ q13 q153 q167)
   have q247 := Cash.Proof.mulL _ _ _ _ _ _ q246 q242 (@Cash.Proof.aj ℝ q13 q245 q225)
   have q248 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q227 q230) (Cash.Proof.heqMul _ _ _ q241 q247) (@Cash.Proof.right1 ℝ _ q245 q225 _ q218 _ (@Cash.Proof.left1 ℝ _ q218 q219 q225 _ q218 q223 (@Cash.Proof.azr ℝ _ q218))
     (@Cash.Proof.aj ℝ _ q245 q218))
   have q251 := fun (q249 : Cash.L.D q224 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q7 _ q224 (@Cash.Proof.normAtom ℝ q13 q7) (@Cash.Proof.normAtom ℝ q13 (log q7))) (@Cash.L.linkOne ℝ q13 Cash.L.Rules.realLaw)
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q43 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q13 q224) _ 1 5 _ (@Cash.L.topD ℝ _ _) q45 (Cash.L.negD _ _ 6 q124 q122) q249 rfl
   have q252 := @Cash.L.unpackD ℝ q13 q224 Cash.Proof.Kind.ge (Cash.L.refute _ _ q251)
   have q253 := Cash.Proof.left1 _ _ _ _ _ q222 (@Cash.Proof.azr ℝ q13 q245)
   have q254 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q248 q252 q253
   have q255 := @Cash.Proof.left1 ℝ _ q68 q178 q167 Cash.Proof.z q68 q234 (@Cash.Proof.azr ℝ q13 q68)
   have q256 := @Cash.Proof.both ℝ _ q80 q207 q153 q167 Cash.Proof.z q68 q68 q151 q255 (@Cash.Proof.azl ℝ q13 q68)
   have q257 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node q80 q207) q56 q245 q68 (Cash.Proof.node q68 q56) q256 (@Cash.Proof.aj ℝ q13 q68 q56)
   have q260 := fun (q33 : ¬q8 / q9 ≤ q5) => have q192 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q191 (@Cash.Proof.negLE ℝ _ _ q5 q33) :); have q197 := (fun (q183 : Cash.L.D q184 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q13 Cash.L.Rules.realLaw q82) q193 q195 q186 _ 1 1 _ (@Cash.L.topD ℝ q13 q82) (Cash.L.packD _ _ q102) (Cash.L.packD _ _ q192) q183 (@Eq.refl Bool true) :); have q198 := (@Cash.L.unpackD ℝ q13 q184 Cash.Proof.Kind.gt
     (Cash.L.refute _ _ q197) :); have q204 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q174 q182) q198 q203 :); have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q161 q164) q204
     (@Cash.Proof.both ℝ _ q68 _ q201 q56 _ _ _ (@Cash.Proof.aj ℝ _ q68 q201) (@Cash.Proof.aj ℝ _ _ q56) (@Cash.Proof.aj ℝ _ _ _)) :); have q211 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q158 q205 q210 :);
     have q258 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q211 q254 q257 :); have q259 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q76 q258 q72 :); (Cash.Proof.hfalse q259 :)
   have q261 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q32 (Classical.byContradiction q260)
   have q262 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q13 Cash.Proof.eps) rfl
   have q263 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q13 2) q262
   have q264 := @Cash.Proof.epsR ℝ q13 (Cash.Proof.pre q1 1 Cash.Proof.eps)
   have q265 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q264 rfl
   have q266 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 q1) q263 q265
   have q267 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre q1 1 Cash.Proof.eps) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
   have q268 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q13 q1 2) q266) q267
   have q269 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q13 w) q268 (@Cash.Proof.ajs ℝ _ _ _)
   have q270 := Cash.Proof.preL q1 _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q81)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q270 rfl
   have q272 := Cash.Proof.preL w _ _ _ 1 (@Cash.Proof.epsL ℝ q13 q81)
   have q273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q272 rfl
   let q274 := Cash.Proof.pre q1 1 q81
   let q275 := Cash.Proof.leaf ⟨0, 1, 1⟩ q274
   have q276 := @Cash.Proof.ajs ℝ q13 q275 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 q81))
   have q277 := Cash.Proof.normMul _ _ _ _ _ q269 (@Cash.Proof.normAtom ℝ q13 q24) (Cash.Proof.mulL _ _ _ _ _ _ q271 q273 q276)
   have q278 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ q13 q3 q9) q277) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ q13 q8 q9) q28) q30)
     (@Cash.Proof.left1 ℝ _ _ q275 _ _ _ (@Cash.Proof.ajs ℝ _ q275 _) (@Cash.Proof.aj ℝ _ _ _))) (@Cash.Proof.normAtom ℝ q13 q5) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
   have q279 := @Cash.Proof.cLeaf ℝ q13 (Cash.Proof.pre w 1 q81) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q280 := Cash.Proof.both _ _ _ _ _ _ _ q188 q279 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q281 := @Cash.Proof.cLeaf ℝ q13 q29 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q282 := @Cash.Proof.cLeaf ℝ q13 q274 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q283 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q29) q275 (Cash.Proof.leaf ⟨1, 0, 0⟩ q29) (Cash.Proof.leaf ⟨1, 0, 1⟩ q274) Cash.Proof.z Cash.Proof.z Cash.Proof.z q281 q282 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q284 := Cash.Proof.both _ _ _ _ _ _ _ q280 q283 (@Cash.Proof.azl ℝ q13 Cash.Proof.z)
   have q285 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q13 q3 q9) q277) (Cash.Proof.normNeg _ _ _ q278 q284) (@Cash.Proof.both ℝ _ _ q275 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ q279 (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.right1 ℝ _ _ _ q275 _ _ q282 (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have q289 := fun (q12 : ¬q10 ≤ q3 / q9 - q8 / q9 + q5) => have q286 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q285 (@Cash.Proof.negLE ℝ _ q10 _ q12) :); have q287 := (Cash.L.negD _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q194 q30
     (@Cash.Proof.azl ℝ q13 Cash.Proof.z)) (Cash.L.packD _ _ q286) :); have q288 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q261) q287 :); (Cash.L.botD _ q288 :)
   exact @id (q10 ≤ fuel t K w + q5) (Eq.mpr (id q11) (Classical.byContradiction q289)))

theorem cost_eq (x : Batch P K) :
    t.cost x = t.a * x.excess t.high t.m / t.L := by
  rw [cost,e,h,←t.payment,Batch.excess]
  ring

theorem copy {x y : Batch P K} (c : x.Copy y) :
    t.e y = t.e x ∧ t.h y ≤ t.h x ∧ t.cost y ≤ t.cost x := by
  have e : t.e y = t.e x := by rw [Wing.e,Wing.e,c.e]
  have h : t.h y ≤ t.h x := by
    rw [Wing.h,Wing.h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c.h (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                         have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                         let q4 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                                                                         have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                         have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q5
                                                                         have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (span t))
                                                                         have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                         have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q9
                                                                         have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                         have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                                         have q15 := fun (q1 : ¬0 ≤ t.a) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2
                                                                           (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                                                         exact Classical.byContradiction q15))) (by positivity)
  exact ⟨e,h,sub_le_sub h (by rw [e])⟩

theorem units : t.hu N / t.a = t.eu K N * dimℚ K := by
  unfold eu hu
  have p : 0 < t.a := by (set_option backward.isDefEq.respectTransparency false in
                          let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                          have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                          let q4 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                          have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                          have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q5
                          have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (span t))
                          have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                          have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q9
                          have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                          have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                          have q15 := fun (q1 : ¬0 < t.a) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q8
                            (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                          exact Classical.byContradiction q15)
  have d : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2 _
                             have q2 := @NumberField.to_charZero _ _ qi2
                             let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                             have q4 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                               (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 (finrank ℚ K))
                             have q5 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q6 := @Cash.Proof.normAtom ℝ q3 (Nat.cast (finrank ℚ K))
                             have q7 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q8 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q6 q7) q8
                             have q12 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                             have q13 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                             have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q13
                             have q15 := Cash.Proof.normSub _ _ _ _ _ q6 q14 (@Cash.Proof.ajs ℝ _ _ _)
                             have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (@deg_one _ _ qi2)
                             have q17 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                             have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q7 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q19 := Cash.Proof.both _ _ _ _ _ _ _ q13 q5 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                             have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q16))
                             have q22 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (finrank ℚ K)))) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (Cash.Proof.negLT _ _ _ q1) :); have q11 := (Cash.L.intersect _ 5 6
                               (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q5 (Cash.L.packD _ _ q10)) :);
                               (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q11 q12 q20 (@Cash.L.topD ℝ _ _) rfl :)
                             exact Classical.byContradiction q22)
  field_simp

variable [Nonempty N]

theorem per_lane :
    (t.eu K N * lanes N = 1 / (dimℚ K * t.L)) ∧
    (t.hu N * lanes N = t.a / t.L) := by unfold eu hu; constructor <;> field_simp

theorem eu_pos : 0 < t.eu K N := by unfold eu; (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2 qi3 qi4
                                                let q2 : ℝ := Nat.cast (Fintype.card N)
                                                have q3 := @NumberField.to_charZero _ _ qi2
                                                let q4 : ℝ := Nat.cast (finrank ℚ K)
                                                let q5 := q2 * q4 * Nat.cast t.L
                                                let q6 := 1 / q5
                                                let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q9 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                                let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                have q11 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q8 q10)
                                                have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 0⟩) rfl)
                                                have q14 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q15 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q8) q14
                                                have q16 := @Cash.Proof.ajs ℝ q8 q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                                have q17 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.m)) q15 q16
                                                have q18 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q17 (And.left (mL t))
                                                have q19 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q20 := Cash.Proof.both _ _ _ _ _ _ _ q11 q19 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q21 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q22 := Cash.Proof.both _ _ _ _ _ _ _ q14 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q23 := Cash.L.negD _ _ 6 q22 (Cash.L.negD _ _ 5 q20 (Cash.L.packD _ _ q18))
                                                have q25 := fun (q7 : Cash.L.D q10 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw) q12
                                                  (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q7 q13 q23 (@Cash.L.topD ℝ _ _) rfl
                                                let q27 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                                let q28 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
                                                have q29 := Cash.Proof.preL q4 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q27)
                                                have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q29) (@Eq.refl Bool true)
                                                let q32 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q32)
                                                have q34 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi4)
                                                have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) q15 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
                                                have q37 := @Cash.Proof.cLeaf ℝ q8 q32 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q38 := Cash.Proof.both _ _ _ _ _ _ _ q11 q37 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q39 := @Cash.Proof.cLeaf ℝ q8 q32 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q40 := Cash.Proof.both _ _ _ _ _ _ _ q14 q39 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q41 := Cash.L.negD _ _ 6 q40 (Cash.L.negD _ _ 5 q38 (Cash.L.packD _ _ q36))
                                                have q43 := fun (q35 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q8 Cash.L.Rules.realLaw)
                                                  (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q11 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q35 q13 q41 (@Cash.L.topD ℝ _ _) rfl
                                                have q44 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q8 q32)
                                                have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                                                have q47 := fun (q31 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ q45 1 _ _ (Cash.L.packD _ _ q34) (Cash.L.refute _ _ q43) q31 (@Eq.refl Bool true)
                                                let q49 := Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 q27)
                                                let q50 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
                                                have q52 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                  (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q8 (finrank ℚ K))
                                                have q54 := fun (q51 : Cash.L.D q33 2) => Cash.L.Product.conflict _ _ _ q45 1 5 _ (Cash.L.packD _ _ q34) (Cash.L.packD _ _ q52) q51 rfl
                                                have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q8) (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.L)) q55 (@Cash.Proof.azr ℝ q8 q28)
                                                have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 (@Cash.Rules.natNonneg ℝ q8 t.L)
                                                have q59 := fun (q48 : Cash.L.D q50 2) => Cash.L.Product.conflict _ _ _ q30 _ 5 _ (Cash.L.refute _ _ q54) (Cash.L.packD _ _ q57) q48 rfl
                                                have q61 := And.right (And.right (@Cash.Rules.inv_rule ℝ q8 q5))
                                                let q63 := q5⁻¹
                                                let q65 := Cash.Proof.pre q63 1 Cash.Proof.eps
                                                have q66 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q65) (@Eq.refl Bool true)
                                                have q67 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q8) (@Cash.Proof.normAtom ℝ q8 q63) q66
                                                have q68 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q69 := @Cash.Proof.normNeg ℝ _ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q65) (Cash.Proof.leaf ⟨0, 1, 0⟩ q65) (Eq.trans (@Cash.Rules.div_rule ℝ q8 1 q5) q67) q68
                                                have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) q69 (@Cash.Proof.azl ℝ _ _)
                                                have q72 := @Cash.Proof.cLeaf ℝ q8 q65 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q76 := @Cash.Proof.cLeaf ℝ q8 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q77 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normMul ℝ _ q2 q4 _ _ q33 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q4) q45) (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.L)) q30
                                                have q78 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q8) (Cash.Proof.normNeg _ _ _ q77 q76) (@Cash.Proof.azl ℝ _ _)
                                                have q86 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q28 _ _ (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q10 _
                                                  (@Cash.Proof.normAtom ℝ q8 (Nat.cast t.m)) q19) (@Cash.Proof.aj ℝ _ q28 _)) (Lm t)
                                                have q87 := @Cash.Proof.cLeaf ℝ q8 q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q88 := Cash.Proof.both _ _ _ _ _ _ _ q87 q21 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q89 := @Cash.Proof.cLeaf ℝ q8 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q90 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q27) q10 q28 Cash.Proof.z q10 q89 (@Cash.Proof.azl ℝ q8 q10)
                                                let q91 := Cash.Proof.pre (Cash.L.Lg q28) 1 Cash.Proof.eps
                                                have q92 := @Cash.Proof.cLeaf ℝ q8 q91 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q93 := Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps
                                                let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
                                                have q95 := Cash.Proof.left0 _ _ _ _ _ q92 (@Cash.Proof.azl ℝ q8 q94)
                                                have q96 := @Cash.Proof.cLeaf ℝ q8 q91 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q97 := @Cash.Proof.cLeaf ℝ q8 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                                let q99 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
                                                have q100 := @Cash.Proof.both ℝ _ q98 q99 (Cash.Proof.leaf ⟨0, 1, 0⟩ q91) q94 Cash.Proof.z Cash.Proof.z Cash.Proof.z q96 q97 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                                have q101 := Cash.L.negD _ _ _ q100 (@Cash.L.topD ℝ q8 (Cash.Proof.node q98 q99))
                                                have q103 := fun (q1 : ¬0 < q6) => have q71 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q70 (Cash.Proof.negLT _ _ _ q1) :); have q74 := (fun (q62 : 0 < q63) =>
                                                  have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q63 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q63) q55 (@Cash.Proof.azr ℝ _ _)) q62 :);
                                                  have q73 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q64) (Cash.L.negD _ _ 5 q72 (Cash.L.packD _ _ q71)) :); (Cash.L.botD _ q73 :) :); have q82 := (fun (q60 : Cash.L.D q50 1) =>
                                                  have q81 := (fun (q75 : q5 ≤ 0) => have q79 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q78 q75 :); have q80 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q79)
                                                  (@Cash.L.negD ℝ _ q50 _ 1 q76 q60) :); (Cash.L.botD _ q80 :) :); (Or.elim (And.left q61) q74 q81 :) :); have q83 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q59)
                                                  (Cash.L.refute _ _ q82) :); have q85 := (fun (q26 : Cash.L.D q28 (nat_lit 3)) => Cash.L.Product.conflict _ _ _ q30 _ _ _ (Cash.L.refute _ _ q47) q26 q83 rfl :);
                                                  (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q10) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q28) q90 q95 _ _ 6 7 (Cash.L.refute _ _ q25)
                                                     (Cash.L.refute _ _ q85) (Cash.L.negD _ _ 5 q88 (Cash.L.packD _ _ q86)) q101 (@Eq.refl Bool true) :)
                                                exact Classical.byContradiction q103)
theorem hu_pos : 0 < t.hu N := by unfold hu; (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2
                                              let q2 : ℝ := Nat.cast (Fintype.card N)
                                              let q3 := q2 * Nat.cast t.L
                                              let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                              let q6 : ℝ := Cash.Proof.pre (Nat.cast t.m) 1 Cash.Proof.eps
                                              let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                              have q8 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q9 := Cash.Proof.left0 _ _ _ _ _ q8 (@Cash.Proof.azl ℝ q5 q7)
                                              have q10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                              have q11 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q11
                                              have q13 := @Cash.Proof.ajs ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
                                              have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.m)) q12 q13
                                              have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 (And.left (mL t))
                                              have q16 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q17 := Cash.Proof.both _ _ _ _ _ _ _ q8 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q18 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q19 := Cash.Proof.both _ _ _ _ _ _ _ q11 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q20 := Cash.L.negD _ _ 6 q19 (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q15))
                                              have q22 := fun (q4 : Cash.L.D q7 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q9
                                                (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q4 q10 q20 (@Cash.L.topD ℝ _ _) rfl
                                              let q24 : ℝ := Cash.Proof.pre (Nat.cast t.L) 1 Cash.Proof.eps
                                              let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
                                              have q26 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@lane_pos _ _ qi2)
                                              let q28 := Cash.Proof.pre q2 1 q24
                                              let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                              have q30 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                              let q32 := q3⁻¹
                                              let q35 := Cash.Proof.pre q32 1 Cash.Proof.eps
                                              let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                              have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q38 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.a 1 Cash.Proof.eps))
                                              have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) q37 q38
                                              have q40 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q39 (And.left (span t))
                                              have q41 := @Cash.Proof.preL ℝ _ t.a Cash.Proof.eps q35 q35 1 (@Cash.Proof.epsL ℝ q5 q35)
                                              have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                                              have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t.a) (@Cash.Proof.normAtom ℝ q5 q32) q42
                                              let q44 := Cash.Proof.pre t.a 1 q35
                                              have q45 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q46 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 t.a q3) q43) q45
                                              have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q46 (@Cash.Proof.azl ℝ _ _)
                                              have q49 := @Cash.Proof.cLeaf ℝ q5 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q55 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q32) q54 (@Cash.Proof.azr ℝ q5 q36)
                                              have q60 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q24)
                                              have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                              have q62 := @Cash.Proof.normMul ℝ _ q2 (Nat.cast t.L) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) q25 q29 (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5
                                                (Nat.cast t.L)) q61
                                              have q63 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q64 := @Cash.Proof.normNeg ℝ _ q3 q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q28) q62 q63
                                              have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q64 (@Cash.Proof.azl ℝ _ _)
                                              have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) q54 (@Cash.Proof.azr ℝ q5 q25)
                                              have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q68 (@Cash.Rules.natNonneg ℝ q5 t.L)
                                              have q71 := fun (q67 : Cash.L.D q29 2) => Cash.L.Product.conflict _ _ _ q61 1 5 _ (Cash.L.packD _ _ q26) (@Cash.L.packD ℝ _ q25 Cash.Proof.Kind.ge q69) q67 rfl
                                              have q73 := fun (q59 : q3 < 0) => have q66 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q65 q59 :); have q72 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q66) (Cash.L.negD _ _ _ q63
                                                (Cash.L.refute _ _ q71)) :); (Cash.L.botD _ q72 :)
                                              have q75 := fun (q52 : Cash.L.D q36 2) => have q58 := (fun (q53 : 0 ≤ q32) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q55 q53 :); have q57 := (Cash.L.intersect _ 5 _
                                                (Cash.L.packD _ _ q56) q52 :); (Cash.L.botD _ q57 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q5 q3)) q58 q73 :)
                                              have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q25 _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast t.L)) (@Cash.Proof.normNeg ℝ _ _ q7 _ (@Cash.Proof.normAtom ℝ q5
                                                (Nat.cast t.m)) q16) (@Cash.Proof.aj ℝ _ q25 _)) (Lm t)
                                              have q88 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q89 := Cash.Proof.both _ _ _ _ _ _ _ q88 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q90 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              have q91 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q24) q7 q25 Cash.Proof.z q7 q90 (@Cash.Proof.azl ℝ q5 q7)
                                              let q92 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
                                              have q93 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q94 := Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps
                                              let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
                                              have q96 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl ℝ q5 q95)
                                              have q97 := @Cash.Proof.cLeaf ℝ q5 q92 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                              have q98 := @Cash.Proof.cLeaf ℝ q5 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                              let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q92
                                              let q100 := Cash.Proof.leaf ⟨0, 1, 0⟩ q94
                                              have q101 := @Cash.Proof.both ℝ _ q99 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q92) q95 Cash.Proof.z Cash.Proof.z Cash.Proof.z q97 q98 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                              have q102 := Cash.L.negD _ _ _ q101 (@Cash.L.topD ℝ q5 (Cash.Proof.node q99 q100))
                                              have q104 := fun (q1 : ¬0 < t.a / q3) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q51 := (fun (q34 : Cash.L.D q36 1) =>
                                                Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q35 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q35 q35 1 (@Cash.Proof.epsL ℝ _ q35)) rfl) 1 _ 6 (Cash.L.packD _ _ q40) q34 (Cash.L.negD _ _ 5 q49
                                                (Cash.L.packD _ _ q48)) rfl :); have q76 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q51) (Cash.L.refute _ _ q75) :); have q78 := (fun (q31 : 0 < q32) =>
                                                have q33 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q32 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q32) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q31 :); have q77 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q33) (@Cash.L.weaken ℝ _ q36 4 6 rfl q76) :);
                                                (Cash.L.botD _ q77 :) :); have q83 := (fun (q27 : Cash.L.D q29 1) => have q82 := (fun (q79 : q3 ≤ 0) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q65 q79 :);
                                                have q81 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q80) (Cash.L.negD _ _ _ q63 q27) :); (Cash.L.botD _ q81 :) :); (Or.elim (And.left q30) q78 q82 :) :); have q84 := (Cash.L.intersect _ _ _
                                                (Cash.L.refute _ _ q83) (Cash.L.refute _ _ q71) :); have q86 := (fun (q23 : Cash.L.D q25 (nat_lit 3)) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q24 _ _ _ _
                                                (@Cash.Proof.preL ℝ _ q2 _ q24 q24 1 (@Cash.Proof.epsL ℝ _ q24)) rfl) 1 _ _ (Cash.L.packD _ _ q26) q23 q84 rfl :);
                                                (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q25) q91 q96 _ _ 6 7 (Cash.L.refute _ _ q22)
                                                   (Cash.L.refute _ _ q86) (Cash.L.negD _ _ 5 q89 (Cash.L.packD _ _ q87)) q102 (@Eq.refl Bool true) :)
                                              exact Classical.byContradiction q104)

variable {N}

theorem energy (x : Batch.On P K N) :
    t.eu K N * x.desk.e = t.e x.batch := by
  rw [←lanes_e,←mul_assoc,(t.per_lane N).1,e]; ring

theorem height (x : Batch.On P K N) :
    t.hu N * x.desk.ht = t.h x.batch := by
  rw [←lanes_h,←mul_assoc,(t.per_lane (K := K) N).2,h]; ring

variable {t} {ι : K →+* F} {v w : ℝ}

theorem cash_out [Spectrum.WAPI] [IsGalois ℚ K]
    {x : Desk P α} {X : α → N → 𝓞 K}
    (m : Mark ι t.high t.m x X) (c : Cubic w X) (r : Reveal x X)
    {ε : ℝ} (p : 0 < ε) :
    ∃ y : Batch P K, t.Fly ι w y ∧ t.e y = t.eu K N * x.H X ∧
      t.h y ≤ t.hu N * r.r + ε := by
  obtain ⟨y,h,e,c⟩ := m.batch c r (div_pos p (t.hu_pos N))
  refine ⟨y,h,?_,?_⟩
  · rw [Wing.e,←e,←mul_assoc,(t.per_lane N).1]; ring
  · have b := mul_le_mul_of_nonneg_left c (t.hu_pos N).le
    rw [←mul_assoc,(t.per_lane (K := K) N).2,mul_add,mul_div_cancel₀ _ (t.hu_pos N).ne'] at b
    rwa [Wing.h,mul_div_right_comm]

variable [Laws P] [IsGalois ℚ K] [Harvest P] {x : Batch P K}

theorem Fly.nonneg (h : t.Fly ι w x) : 0 ≤ t.cost x := by
  rw [cost_eq]
  exact div_nonneg (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                    have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                    let q4 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                                    have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q5
                                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (span t))
                                    have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                    have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q9
                                    have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                    have q15 := fun (q1 : ¬0 ≤ t.a) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2 (Cash.L.packD _ _ q7)
                                      (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                    exact Classical.byContradiction q15)) h.harvest) (by positivity)


theorem Fly.descend [Spectrum.WAPI] (h : t.Fly ι w x)
    (le : v ≤ w) (big : 4 * HR.rad K ≤ exp v) :
    ∃ y : Batch P K, t.Fly ι v y ∧ t.cost y ≤ t.cost x ∧
      t.deficit v y ≤ t.deficit w x + (4 * HR.rad K / exp v + 3 * exp (v-w))/t.L := by
  obtain ⟨y,i,c,e⟩ := Sealed.descend h le big
  refine ⟨y,i,?_,?_⟩
  · rw [cost_eq,cost_eq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c (by (set_option backward.isDefEq.respectTransparency false in
                                                                       let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                       have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                       let q4 := Cash.Proof.pre t.a 1 Cash.Proof.eps
                                                                       have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                       have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q3 q5
                                                                       have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (span t))
                                                                       have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                       have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                       have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 t.a) q9
                                                                       have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                                       have q15 := fun (q1 : ¬0 ≤ t.a) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.intersect _ 1 2
                                                                         (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 1 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                                                       exact Classical.byContradiction q15))) (by positivity)
  · generalize 4 * HR.rad K / exp v + 3 * exp (v-w) = l at *
    have g : t.e x ≤ t.e y + ((w-v) + l)/t.L := by
      have q := div_le_div_of_nonneg_right e (show 0 ≤ dimℚ K * t.L by positivity)
      rw [add_div,mul_div_mul_left _ _ (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qqi1 qqi2 _ _ _ _
                                            have qq2 := @NumberField.to_charZero _ _ qqi2
                                            let qq3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                            have qq4 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq5 := @Cash.Proof.normAtom ℝ qq3 (Nat.cast (finrank ℚ K))
                                            have qq6 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq7 := @Cash.Proof.azl ℝ qq3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 Cash.Proof.eps))
                                            have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq5 qq6) qq7
                                            have qq10 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                            have qq11 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                            have qq12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq3) qq11
                                            have qq13 := Cash.Proof.normSub _ _ _ _ _ qq5 qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                            have qq14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq13 (@deg_one _ _ qqi2)
                                            have qq15 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                            have qq16 := Cash.Proof.both _ _ _ _ _ _ _ qq15 qq6 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                            have qq17 := Cash.Proof.both _ _ _ _ _ _ _ qq11 qq4 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                            have qq18 := Cash.L.negD _ _ 6 qq17 (Cash.L.negD _ _ 5 qq16 (Cash.L.packD _ _ qq14))
                                            have qq20 := fun (qq1 : @Not (@Ne ℝ (Nat.cast (finrank ℚ K)) 0)) => have qq9 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq8 (Classical.byContradiction qq1) :);
                                              (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ qq3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) 4 1 5 _ (Cash.L.negD _ _ 4 qq4 (Cash.L.packD _ _ qq9)) qq10 qq18 (@Cash.L.topD ℝ _ _) rfl :)
                                            exact Classical.byContradiction qq20))] at q
      exact q
    unfold deficit
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ _
     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q3 : ℝ := (Nat.cast t.L)⁻¹
     have q4 := @Cash.Proof.epsR ℝ q2 (Cash.Proof.pre w 1 Cash.Proof.eps)
     have q5 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q3 _ _ _ 1 q4) rfl
     let q6 := Cash.Proof.pre v 1 Cash.Proof.eps
     have q7 := Cash.Proof.preR q3 _ _ _ 1 (@Cash.Proof.epsR ℝ q2 q6)
     have q8 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q7 rfl
     let q9 := Cash.Proof.pre q3 1 (Cash.Proof.pre w 1 Cash.Proof.eps)
     let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
     let q11 := Cash.Proof.pre q3 1 q6
     let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     have q13 := Cash.Proof.mulL _ _ _ _ _ _ q5 q8 (@Cash.Proof.ajs ℝ q2 q10 q12)
     have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normSub ℝ _ w v _ _ _ (@Cash.Proof.normAtom ℝ _ w) (@Cash.Proof.normNeg ℝ _ v _ _ (@Cash.Proof.normAtom ℝ _ v) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.normAtom ℝ q2 q3) q13
     have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q2 (w - v) (Nat.cast t.L)) q14
     let q16 := Cash.Proof.pre (fuel t K v) 1 Cash.Proof.eps
     have q17 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q18 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (fuel t K v)) q17
     let q19 := Cash.Proof.pre (fuel t K w) 1 Cash.Proof.eps
     have q20 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (fuel t K w)) q18 q20
     have q22 := @Cash.Proof.cLeaf ℝ q2 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q23 := @Cash.Proof.cLeaf ℝ q2 q19 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q22 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q25 := Cash.Proof.normSub _ _ _ _ _ q15 (Cash.Proof.normNeg _ _ _ q21 q24) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q26 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q25 (@fuel_sub t _ _ qi4 w v)
     have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q16) rfl
     have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q11) (@Eq.refl Bool true)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q2 q9) (@Eq.refl Bool true)
     let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
     have q32 := Cash.Proof.mulL _ _ _ _ _ _ q28 q29 (@Cash.Proof.aj ℝ q2 q30 q31)
     have q33 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q30 q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q2 q19) rfl
     have q35 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q32 q27 q33) q34 (@Cash.Proof.aj ℝ _ _ _)
     have q36 := @Cash.Rules.div_rule ℝ q2 (w - v + l) (Nat.cast t.L)
     have q37 := @Cash.Proof.cLeaf ℝ q2 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 v) q37
     have q39 := @Cash.Proof.aj ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
     have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 w) q38 q39
     have q41 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre l 1 Cash.Proof.eps))
     have q42 := Cash.Proof.normAdd _ _ _ _ _ q40 (@Cash.Proof.normAtom ℝ q2 l) q41
     have q43 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     have q44 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL l _ _ _ 1 q43) rfl
     let q45 := Cash.Proof.pre l 1 (Cash.Proof.pre q3 1 Cash.Proof.eps)
     let q46 := Cash.Proof.node q12 q10
     have q47 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) q46
     have q48 := Cash.Proof.normMul _ _ _ _ _ q42 (@Cash.Proof.normAtom ℝ q2 q3) (Cash.Proof.mulL _ _ _ _ _ _ q44 q13 q47)
     have q49 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.e t y)) (Eq.trans q36 q48) (@Cash.Proof.right1 ℝ _ q46 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ q46 _))
     let q50 := Cash.Proof.pre (Wing.e t x) 1 Cash.Proof.eps
     have q51 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q52 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.e t x)) q51
     have q53 := Cash.Proof.normSub _ _ _ _ _ q49 q52 (@Cash.Proof.left0 ℝ _ q46 _ _ _ _ (@Cash.Proof.aj ℝ _ q46 _) (@Cash.Proof.aj ℝ _ _ _))
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 g
     have q55 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (fuel t K w)) q52 (@Cash.Proof.ajs ℝ _ _ _)) (@Eq.trans ℝ _ _ _ (@Cash.Rules.div_rule ℝ _ l _) (@Cash.Proof.normMul ℝ _ l q3 _ _ _
       (@Cash.Proof.normAtom ℝ q2 l) (@Cash.Proof.normAtom ℝ q2 q3) q44)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     have q56 := @Cash.Proof.cLeaf ℝ q2 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q57 := @Cash.Proof.cLeaf ℝ q2 q45 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q58 := Cash.Proof.leaf ⟨0, 1, 0⟩ q45
     let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q19
     have q60 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q45) (Cash.Proof.leaf ⟨1, 0, 0⟩ q19) q58 q59 Cash.Proof.z Cash.Proof.z Cash.Proof.z q57 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q61 := Cash.Proof.both _ _ _ _ _ _ _ q56 q60 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     let q62 := Cash.Proof.pre (Wing.e t y) 1 Cash.Proof.eps
     have q63 := @Cash.Proof.cLeaf ℝ q2 q62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.e t y)) q63
     have q65 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (fuel t K v)) q64 (@Cash.Proof.aj ℝ _ _ _)
     let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q67 := @Cash.Proof.aj ℝ q2 q66 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)
     have q68 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62) q58
     let q69 := Cash.Proof.node q58 (Cash.Proof.leaf ⟨0, 1, 0⟩ q62)
     have q70 := Cash.Proof.right0 _ _ _ _ _ q68 (@Cash.Proof.aj ℝ q2 q69 q59)
     have q71 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q66 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)) (Cash.Proof.node q69 q59)
     have q72 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q55 q61) (Cash.Proof.both _ _ _ _ _ _ _ q67 q70 q71)
     have q74 := @Cash.Proof.right1 ℝ _ q66 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) Cash.Proof.z q66 q56 (@Cash.Proof.azr ℝ q2 q66)
     have q75 := @Cash.Proof.left1 ℝ _ q46 (Cash.Proof.leaf ⟨0, 1, 0⟩ q50) (Cash.Proof.node q66 (Cash.Proof.leaf ⟨1, 0, 0⟩ q50)) q66 (Cash.Proof.node q46 q66) q74 (@Cash.Proof.aj ℝ q2 q46 q66)
     have q76 := Cash.Proof.both _ _ _ _ _ _ _ q57 q63 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q77 := Cash.Proof.right0 _ _ _ _ _ q76 (@Cash.Proof.azl ℝ q2 q59)
     have q78 := @Cash.Proof.aj ℝ q2 (Cash.Proof.node q46 q66) q59
     have q80 := @Cash.Proof.cLeaf ℝ q2 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q81 := @Cash.Proof.cLeaf ℝ q2 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q82 := @Cash.Proof.both ℝ _ q30 q31 q12 q10 Cash.Proof.z Cash.Proof.z Cash.Proof.z q80 q81 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q83 := @Cash.Proof.both ℝ _ (Cash.Proof.node q30 q31) (Cash.Proof.leaf ⟨0, 1, 0⟩ q16) q46 q66 Cash.Proof.z Cash.Proof.z Cash.Proof.z q82 q22 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q84 := Cash.Proof.both _ _ _ _ _ _ _ q83 q23 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
     have q86 := fun (q1 : ¬fuel t K v - Wing.e t y ≤ fuel t K w - Wing.e t x + l / Nat.cast t.L) => have q73 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q72 (@Cash.Proof.negLE ℝ _ _ _ q1) :);
       have q79 := (Cash.Proof.hadd _ _ _ _ _ q54 q73 (Cash.Proof.both _ _ _ _ _ _ _ q75 q77 q78) :); have q85 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q26 q35) q79 q84 :); (Cash.Proof.hfalse q85 :)
     exact Classical.byContradiction q86)

end Wing


/-- Working region for the LP on a kite. -/
def Kite.region (t : Kite) (P : Setup F S) {K : Type} [Field K] [NumberField K]
    (ι : K →+* F) : LP.Region :=
  fun u => (t.wing u).lot P ι

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
