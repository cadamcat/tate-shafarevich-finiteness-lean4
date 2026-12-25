-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Slim
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Finance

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

namespace Plan

variable (p : Plan K)

/-- Plan ready to perturb. -/
structure Ready (P : Setup F S) (ι : K →+* F) (extra : ℝ) : Prop where
  available : p.Available P ι
  works : p.Works P ι
  comfortable : p.Comfortable P ι
  margin : Nonempty (p.Margin P ι extra)

/-- Charge for gain Δ (excluding coarse premium). -/
def feeFor (Δ : ℝ) :=
  100*p.C*p.eps + 2*p.eps + (p.quote - p.t.q)*Δ + p.toll*(10*p.eps) +
    p.spread*(Δ + 10*p.eps)

theorem shift {a b : ℝ} (gap : a ≤ b - p.g) :
    exp b + exp a ≤ exp (b + p.t.L*p.eps) := by
  have u : exp a ≤ exp b * p.eps := by unfold eps; (set_option backward.isDefEq.respectTransparency false in
                                                    rename_i qi1 qi2
                                                    let q2 := rexp (-p.g)
                                                    let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                    let q5 := Cash.Proof.pre (rexp b) 1 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                    let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                    let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                    let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                    let q9 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                    let q10 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                                    let q11 := Cash.Proof.pre (log (rexp b)) 1 Cash.Proof.eps
                                                    let q12 := Cash.Proof.node q8 (Cash.Proof.node q10 (Cash.Proof.leaf ⟨0, 1, 0⟩ q11))
                                                    have q13 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                                    have q14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (rexp b) _ _ _ 1 q13) rfl
                                                    have q15 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) (@Cash.Proof.normAtom ℝ q4 (log (rexp b)))
                                                    have q16 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                                    let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                                    let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                    have q19 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q20 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q21 := Cash.Proof.both _ _ _ _ _ _ _ q19 q20 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q4 q8)
                                                    have q23 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q15 q16 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) q14 (@Cash.Proof.ajs ℝ q4 q17 q18) q22
                                                    have q25 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q26 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp b) 1 Cash.Proof.eps))
                                                    have q27 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) q25 q26
                                                    have q28 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q27 (And.left (Cash.L.Rules.exp b))
                                                    have q29 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q25 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-p.g)))
                                                    have q31 := fun (q24 : Cash.L.D q6 6) => Cash.L.Product.conflict _ _ _ q14 1 1 _ (Cash.L.packD _ _ q28) (Cash.L.packD _ _ q29) q24 rfl
                                                    have q32 := @Cash.L.weaken ℝ _ q6 1 3 rfl (Cash.L.refute _ _ q31)
                                                    have q33 := fun (q3 : Cash.L.D q12 3) => Cash.L.orClash _ _ _ _ q23 q32 q3
                                                    have q34 := @Cash.L.unpackD ℝ q4 q12 Cash.Proof.Kind.eq (Cash.L.refute _ _ q33)
                                                    let q35 := Cash.Proof.pre (log (rexp a)) 1 Cash.Proof.eps
                                                    have q36 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q37 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp a))) q36
                                                    let q38 := Cash.Proof.pre a 1 Cash.Proof.eps
                                                    have q39 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)
                                                    have q40 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 a) q37 q39
                                                    have q41 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q40 (And.right (Cash.L.Rules.exp a))
                                                    have q42 := @Cash.Proof.cLeaf ℝ q4 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q43 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q38
                                                    have q46 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) q45) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q44 (Cash.L.packD _ _ q41))
                                                    have q47 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q35) rfl
                                                    have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q38) rfl
                                                    have q49 := Cash.Proof.mulL _ _ _ _ _ _ q47 q48 (@Cash.Proof.aj ℝ _ _ _)
                                                    let q50 := Cash.Proof.pre p.g 1 Cash.Proof.eps
                                                    have q51 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q52 := Cash.Proof.both _ _ _ _ _ _ _ q51 q19 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q53 := @Cash.Proof.cLeaf ℝ q4 q50 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q54 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.g) q53
                                                    have q55 := @Cash.Proof.cLeaf ℝ q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q56 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q2)) q55
                                                    let q57 := Cash.Proof.leaf ⟨0, 1, 0⟩ q50
                                                    have q58 := @Cash.Proof.normSub ℝ _ (-p.g) (log q2) q57 q10 (Cash.Proof.node q57 q10) q54 q56 (@Cash.Proof.aj ℝ q4 q57 q10)
                                                    have q59 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q58 (And.right (Cash.L.Rules.exp (-p.g)))
                                                    have q60 := @Cash.L.negD ℝ _ (Cash.Proof.node q57 q10) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q18) 4 q52 (Cash.L.packD _ _ q59)
                                                    have q61 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q50) q18) Cash.Proof.Kind.eq q60
                                                    let q63 := Cash.Proof.pre (rexp a) 1 Cash.Proof.eps
                                                    have q64 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q65 := Cash.Proof.left0 _ _ _ _ _ q64 (@Cash.Proof.azl ℝ q4 q6)
                                                    have q66 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63)
                                                    have q67 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q68 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp b)) (@Cash.Proof.normAtom ℝ q4 q2) q14
                                                    have q69 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5)
                                                    have q70 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp a)) (Cash.Proof.normNeg _ _ _ q68 q67) q69
                                                    have q72 := @Cash.Proof.cLeaf ℝ q4 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q73 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q74 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q63) (Cash.Proof.leaf ⟨0, 1, 0⟩ q5) (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q6 Cash.Proof.z Cash.Proof.z Cash.Proof.z q72 q73
                                                      (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q77 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q78 := Cash.Proof.both _ _ _ _ _ _ _ q77 q42 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                                    have q82 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q83 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp b))) q82
                                                    let q84 := Cash.Proof.pre b 1 Cash.Proof.eps
                                                    have q85 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84) (Cash.Proof.leaf ⟨0, 1, 0⟩ q11)
                                                    have q86 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 b) q83 q85
                                                    have q87 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q86 (And.right (Cash.L.Rules.exp b))
                                                    have q88 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                    have q89 := Cash.Proof.both _ _ _ _ _ _ _ q20 q88 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q90 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q89 (Cash.L.packD _ _ q87))
                                                    have q91 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ a _ q45 _ (@Cash.Proof.normSub ℝ _ b _ _ q57 _ (@Cash.Proof.normAtom ℝ q4 b) q54
                                                      (@Cash.Proof.ajs ℝ _ _ q57)) (@Cash.Proof.normNeg ℝ _ a _ q45 (@Cash.Proof.normAtom ℝ q4 a) q43) (@Cash.Proof.left1 ℝ _ q57 _ q45 _ _ (@Cash.Proof.ajs ℝ _ _ q45)
                                                      (@Cash.Proof.aj ℝ _ q57 _))) gap
                                                    have q92 := @Cash.Proof.cLeaf ℝ q4 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q88 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q94 := Cash.Proof.both _ _ _ _ _ _ _ q51 q93 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q95 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                    have q96 := Cash.Proof.both _ _ _ _ _ _ _ q43 q95 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q97 := Cash.Proof.both _ _ _ _ _ _ _ q53 q96 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                    have q98 := Cash.L.negD _ _ 6 q97 (Cash.L.negD _ _ 5 q94 (Cash.L.packD _ _ q91))
                                                    have q99 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q57 (Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84))) Cash.Proof.Kind.ge q98
                                                    have q100 := Cash.Proof.right1 _ _ _ _ _ q95 (@Cash.Proof.azr ℝ q4 q45)
                                                    have q101 := @Cash.Proof.left1 ℝ _ q17 (Cash.Proof.leaf ⟨0, 1, 0⟩ q84) (Cash.Proof.node q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q84)) q45 (Cash.Proof.node q17 q45) q100
                                                      (@Cash.Proof.aj ℝ q4 q17 q45)
                                                    have q102 := @Cash.Proof.aj ℝ q4 q57 (Cash.Proof.node q17 q45)
                                                    have q103 := Cash.Proof.hadd _ _ _ _ _ q90 q99 (Cash.Proof.right1 _ _ _ _ _ q101 q102)
                                                    have q105 := @Cash.Proof.right1 ℝ _ q17 q45 (Cash.Proof.leaf ⟨1, 0, 0⟩ q38) Cash.Proof.z q17 q43 (@Cash.Proof.azr ℝ q4 q17)
                                                    have q106 := @Cash.Proof.right1 ℝ _ q18 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35) (Cash.Proof.leaf ⟨0, 1, 0⟩ q35) Cash.Proof.z q18 q42 (@Cash.Proof.azr ℝ q4 q18)
                                                    have q107 := Cash.Proof.both _ _ _ _ _ _ _ q106 q105 (@Cash.Proof.aj ℝ q4 q18 q17)
                                                    have q108 := @Cash.Proof.aj ℝ q4 q79 (Cash.Proof.node q18 q17)
                                                    have q111 := fun (q1 : ¬rexp a ≤ rexp b * q2) => have q71 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q70 (Cash.Proof.negLE _ _ _ q1) :); have q76 := (fun (q62 : Cash.L.D
                                                      (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q35)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ _ _ _
                                                      (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ q4 (log (rexp a)))) q65 (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 q42 (@Cash.Proof.azr ℝ q4 q8)) _ _ 2 _ (Cash.L.refute _ _ q31) q66
                                                      (Cash.L.negD _ _ 1 q74 (Cash.L.packD _ _ q71)) q62 rfl :); have q80 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node q79 (Cash.Proof.leaf ⟨1, 0, 0⟩ q35)) Cash.Proof.Kind.gt
                                                      (Cash.L.negD _ _ _ q78 (Cash.L.refute _ _ q76)) :); have q81 := (Cash.Proof.hadd _ _ _ _ _ q61 q80 (@Cash.Proof.both ℝ _ _ q18 q79 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q79)
                                                      (@Cash.Proof.aj ℝ _ q18 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q104 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q81 q103 (@Cash.Proof.both ℝ _ _ _ q57 _ q79 _ _
                                                      (@Cash.Proof.left0 ℝ _ _ q79 q57 _ q79 q53 (@Cash.Proof.azl ℝ _ q79)) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q79 _)) :); have q109 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                                      (Cash.Proof.heqMul _ _ _ q46 q49) q104 (Cash.Proof.right1 _ _ _ _ _ q107 q108) :); have q110 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q34 q109
                                                      (@Cash.Proof.both ℝ _ q8 _ q79 _ _ _ _ q77 q21 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q110 :)
                                                    exact Classical.byContradiction q111)
  rw [exp_add]
  have e : p.eps + 1 ≤ exp (p.t.L*p.eps) := by (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1 qi2
                                                let q2 : ℝ := Nat.cast p.t.L
                                                let q3 := rexp (q2 * eps p)
                                                let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                let q6 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                                let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q6)
                                                let q8 := Cash.Proof.node q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
                                                have q9 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
                                                have q10 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q9 rfl
                                                have q11 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q6)
                                                have q12 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q11 rfl
                                                have q13 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 q6))
                                                have q14 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q15 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
                                                have q16 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q14 q15
                                                have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q16 (And.left (@eps_pos _ _ qi2 p))
                                                have q20 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) q20
                                                have q22 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)
                                                have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q5) q21 q22
                                                let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                                have q28 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                have q29 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q5) q29
                                                have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast p.t.m)) q30 (@Cash.Proof.ajs ℝ _ _ _)
                                                have q32 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (And.left (mL p.t))
                                                have q33 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q34 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q35 := Cash.Proof.both _ _ _ _ _ _ _ q33 q34 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q37 := Cash.Proof.both _ _ _ _ _ _ _ q29 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q38 := Cash.L.negD _ _ 6 q37 (Cash.L.negD _ _ 5 q35 (Cash.L.packD _ _ q32))
                                                have q40 := fun (q27 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                                  Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                                  (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q27 q28 q38 (@Cash.L.topD ℝ _ _) rfl
                                                have q41 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q26 _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q5
                                                  (Nat.cast p.t.m)) q34) (@Cash.Proof.aj ℝ _ q26 _)) (Lm p.t)
                                                have q42 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ q26 _ _ _ _ _ _ q20 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (Cash.L.packD _ _ q41)
                                                have q43 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                                have q44 := @Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q45 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                                have q46 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q47 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                have q48 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q49 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q50 := Cash.Proof.both _ _ _ _ _ _ _ q48 q49 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q51 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                  (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                                have q53 := fun (q25 : Cash.L.D q26 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q43 (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q26) (Cash.Proof.left0 _ _ _ _ _ q44 q45)
                                                  (Cash.Proof.left0 _ _ _ _ _ q46 q47) _ _ 6 7 (Cash.L.refute _ _ q40) q25 q42 (Cash.L.negD _ _ _ q50 q51) (@Eq.refl Bool true)
                                                have q54 := @Cash.L.weaken ℝ _ q26 1 3 rfl (Cash.L.refute _ _ q53)
                                                have q56 := fun (q19 : q2 = 0) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q23 q19 :); have q55 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q24)
                                                  (Cash.L.negD _ _ _ q20 q54) :); (Cash.L.botD _ q55 :)
                                                have q61 := fun (q18 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q6)) 1) => have q60 := (fun (q57 : 1 ≤ q2) =>
                                                  have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ q26 _ _ (@Cash.Proof.normAtom ℝ q5 q2) q30 (@Cash.Proof.ajs ℝ _ q26 _)) q57 :);
                                                  have q59 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ _ _ q26 _ _ _ q29 q44 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q18) :);
                                                  (Cash.L.botD _ q59 :) :); (Or.elim (Cash.L.Rules.natGap p.t.L) q56 q60 :)
                                                have q63 := fun (q4 : Cash.L.D q8 2) => Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q10 q12 q13) 1 _ 1 (Cash.L.packD _ _ q17) (Cash.L.refute _ _ q61) (@Cash.L.negD ℝ _ q8 _ 2
                                                  (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q4) rfl
                                                have q64 := @Cash.L.unpackD ℝ q5 q8 Cash.Proof.Kind.ge (Cash.L.refute _ _ q63)
                                                have q65 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                have q66 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) (@Cash.Proof.normOne ℝ q5) q65
                                                let q67 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                have q68 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q69 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q68
                                                let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q67
                                                have q71 := @Cash.Proof.aj ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))) q70
                                                let q74 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                let q75 := Cash.Proof.leaf ⟨1, 0, 0⟩ q74
                                                have q76 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q14 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp
                                                  (q2 * eps p)))
                                                let q78 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q70
                                                have q79 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                have q82 := Cash.Proof.preR (eps p) _ _ _ 1 (@Cash.Proof.epsR ℝ q5 q6)
                                                have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
                                                have q85 := fun (q81 : Cash.L.D q7 6) => Cash.L.Product.conflict _ _ _ q83 _ 1 _ (Cash.L.refute _ _ q53) (Cash.L.packD _ _ q17) q81 (@Eq.refl Bool true)
                                                have q86 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q2) (@Cash.Proof.normAtom ℝ q5 (eps p)) q83
                                                have q87 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q87
                                                have q89 := @Cash.Proof.aj ℝ q5 q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q74)
                                                have q90 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q86 q88 q89) (And.right (Cash.L.Rules.exp (q2 * eps p)))
                                                have q91 := @Cash.Proof.cLeaf ℝ q5 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q92 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (eps p) 1 q6) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q91 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q94 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (eps p) 1 q6) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q95 := Cash.Proof.left0 _ _ _ _ _ q94 (@Cash.Proof.azl ℝ q5 q75)
                                                have q96 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q97 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps))
                                                have q98 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                have q99 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg q75) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q100 := Cash.Proof.both _ _ _ _ _ _ _ q98 q99 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q101 := @Cash.L.topD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q7) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                  (Cash.L.Lg q75) 1 Cash.Proof.eps)))
                                                have q103 := fun (q80 : Cash.L.D q75 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q75) (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q7) q95
                                                  (Cash.Proof.left0 _ _ _ _ _ q96 q97) _ _ 4 7 q80 (Cash.L.refute _ _ q85) (Cash.L.negD _ _ 4 q93 (Cash.L.packD _ _ q90)) (Cash.L.negD _ _ _ q100 q101) (@Eq.refl Bool true)
                                                have q105 := fun (q77 : Cash.L.D q78 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q3 _ q75 (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _))
                                                  (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q33 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q5 q75) 1 _ 6 _ (Cash.L.packD _ _ q76) q79
                                                  (@Cash.L.negD ℝ _ q78 _ 5 (@Cash.Proof.both ℝ _ _ q70 _ _ _ _ _ q29 (@Cash.Proof.cLeaf ℝ _ q67 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q77)
                                                  (Cash.L.refute _ _ q103) rfl
                                                have q106 := @Cash.L.weaken ℝ _ q78 2 3 rfl (Cash.L.refute _ _ q105)
                                                have q107 := @Cash.Proof.cLeaf ℝ q5 q67 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                have q108 := Cash.Proof.both _ _ _ _ _ _ _ q29 q107 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q109 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _)
                                                have q110 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                have q111 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                have q112 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q67)
                                                have q113 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q91 q111) q112
                                                have q116 := fun (q73 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.node q70 q75)) 5) => have q114 := (Cash.L.negD _ _ _
                                                  (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q29 (@Cash.Proof.both ℝ _ q70 q75 _ _ _ _ _ q107 q87 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q73 :);
                                                  (Cash.L.tangent _ _ _ _ q109 (Cash.Proof.left0 _ _ _ _ _ q33 q110) q113 (Cash.L.packD _ _ q76) (Cash.L.negD _ _ _ q108 q106) q114 :)
                                                have q117 := Cash.Proof.both _ _ _ _ _ _ _ q29 (@Cash.Proof.both ℝ _ q70 q75 _ _ _ _ _ q107 q87 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                have q118 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (Cash.Proof.leaf
                                                  ⟨0, 1, 0⟩ q74))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q117 (Cash.L.refute _ _ q116))
                                                have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q74) rfl
                                                have q120 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (eps p) 1 q6)
                                                have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 (@Eq.refl Bool true)
                                                have q122 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 q6)) q75
                                                have q123 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q90)) (Cash.Proof.mulL _ _ _ _ _ _ q121 q119 q122)
                                                have q124 := Cash.Proof.hadd _ _ _ _ _ q118 q123 (@Cash.Proof.both ℝ _ _ _ _ q75 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (Cash.Proof.left1 _ _ _ _ _ q91 q111) (@Cash.Proof.aj ℝ _ _ _))
                                                have q127 := fun (q1 : ¬eps p + 1 ≤ q3) => have q72 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q66 q69 q71) (Cash.Proof.negLE _ _ _ q1) :);
                                                  have q125 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q72)) q124 (@Cash.Proof.both ℝ _ _ q70 _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q29 q13
                                                  (@Cash.Proof.azl ℝ _ _)) q107 (@Cash.Proof.azr ℝ _ _)) :); have q126 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q64 q125 (@Cash.Proof.both ℝ _ q7 _ _ _ _ _ _ q92
                                                  (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q126 :)
                                                exact Classical.byContradiction q127)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q5 := fun (q1 : ¬rexp b + rexp a ≤ rexp b * rexp (Nat.cast p.t.L * eps p)) => have q2 : (0 : ℝ) < (rexp b) := ((exp_pos b) :); have q3 : ((rexp b * rexp (Nat.cast p.t.L * eps p)) : ℝ) < (rexp b + rexp a) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination u + (mul_nonneg (le_of_lt (sub_pos.mpr q2)) (sub_nonneg.mpr e)) + q3 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q5)

theorem fit_clip :
    exp p.inner + exp (p.v-p.g) ≤ exp (p.v+2*p.t.L*p.eps) := by
  rw [show p.v + 2*p.t.L*p.eps = p.inner + p.t.L*p.eps by unfold inner; ring]
  exact p.shift (by unfold inner; (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1 qi2
                                   have q2 := @Cash.Rules.natNonneg ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) p.t.L
                                   have q7 := fun (q1 : ¬p.v - p.g ≤ p.v + Nat.cast p.t.L * eps p - p.g) => have q3 : (0 : ℝ) ≤ (Nat.cast p.t.L) := (q2 :); have q4 : (0 : ℝ) < (eps p) := ((And.left (@eps_pos _ _ qi2 p)) :);
                                     have q5 : ((p.v + Nat.cast p.t.L * eps p - p.g) : ℝ) < (p.v - p.g) := ((not_le.mp q1) :);
                                     (lt_irrefl _ (by linear_combination (mul_nonneg (sub_nonneg.mpr q3) (le_of_lt (sub_pos.mpr q4))) + q5 : (0 : ℝ) < 0) :)
                                   exact Classical.byContradiction q7))

variable {p} {ι : K →+* F} [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {extra : ℝ} {w w' : ℝ}


set_option maxHeartbeats 4000000 in
private theorem Trial.clipped [Fintype N] [Nonempty N] (s : p.Trial P ι N)
    {x : Batch.On P K N} (fx : p.t.Fly ι w x.batch)
    {H} (slim : s.rig.Slim p.inner H) (b : p.t.fuel K p.v - 12*p.eps ≤ p.t.eu K N * H)
    (big : 4 * HR.rad K / exp (p.v - p.g) ≤ p.eps) :
    ∃ y : Batch P K, p.t.Fly ι (p.v-p.g) y ∧ p.t.h y ≤ p.t.h x.batch ∧
      p.t.deficit (p.v-p.g) y ≤ p.t.gain x s.rig + 16 * p.eps := by
  obtain ⟨y,f,c,d⟩ := Wing.clip fx slim p.fit_clip (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 qi2 _ _ _ _ _
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                        let q3 := rexp (p.v - p.g)
                                                        let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                        let q6 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
                                                        let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                                                        let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                        have q9 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q5 q6)
                                                        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q11 (@Cash.Proof.azr ℝ q5 q6)
                                                        have q13 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (And.left (@eps_pos _ _ qi2 p))
                                                        have q14 := @Cash.L.topD ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                        have q15 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q18 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) q18
                                                        have q20 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
                                                        have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q5) q19 q20
                                                        have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 (And.right (@eps_pos _ _ qi2 p))
                                                        have q24 := fun (q4 : Cash.L.D q8 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q6) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q10
                                                          (@Cash.Proof.azr ℝ q5 q8) 1 _ 6 _ (Cash.L.packD _ _ q13) q14 (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q22)) q4 rfl
                                                        have q25 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q26 := @Cash.L.unpackD ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q25 (Cash.L.refute _ _ q24))
                                                        let q28 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                        let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)) 1 Cash.Proof.eps)
                                                        let q30 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                        let q31 := Cash.Proof.node q29 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30)
                                                        have q32 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)
                                                        have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                                        let q34 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
                                                        have q35 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q33 (@Cash.L.topD ℝ q5 q34)
                                                        have q36 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q11 (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp
                                                          (p.v - p.g)))
                                                        have q37 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 q28) rfl
                                                        have q38 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) q37
                                                        have q39 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q40 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 q3) q39
                                                        have q41 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨4, 0, 0⟩ q28) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                        have q43 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q28) rfl
                                                        have q44 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps)
                                                        have q45 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q44 (@Eq.refl Bool true)
                                                        have q46 := @Cash.Proof.aj ℝ q5 q34 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
                                                        have q48 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) q44 rfl
                                                        let q54 := Cash.Proof.pre q3⁻¹ 1 Cash.Proof.eps
                                                        let q55 := Cash.Proof.pre (HR.rad K) 1 q54
                                                        let q56 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps)
                                                        let q57 := Cash.Proof.node q8 q56
                                                        have q58 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
                                                        have q60 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q54)
                                                        have q61 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
                                                        have q63 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q5 q34)
                                                        have q64 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl)
                                                        have q65 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q66 := Cash.Proof.both _ _ _ _ _ _ _ q15 q65 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q67 := @Cash.Proof.cLeaf ℝ q5 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q68 := Cash.Proof.both _ _ _ _ _ _ _ q9 q67 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q69 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q34 _ _ (@Cash.Proof.normAtom ℝ q5 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                          (@Cash.Proof.normOne ℝ q5) q15) (@Cash.Proof.ajs ℝ _ q34 _)) (@HR.one_le_rad _ _ qi2)
                                                        have q70 := Cash.L.negD _ _ 6 q66 (Cash.L.negD _ _ 5 q68 (Cash.L.packD _ _ q69))
                                                        have q72 := fun (q62 : Cash.L.D q34 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q34) (@Cash.L.linkOne ℝ q5 Cash.L.Rules.realLaw) q63
                                                          (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q62 q64 q70 (@Cash.L.topD ℝ _ _) rfl
                                                        have q74 := And.right (And.right (@Cash.Rules.inv_rule ℝ q5 q3))
                                                        have q82 := fun (q79 : q3 ≤ 0) => have q80 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q3 _ _ _ (@Cash.Proof.normZero ℝ q5) q40
                                                          (@Cash.Proof.azl ℝ _ _)) q79 :); have q81 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q80) (@Cash.L.negD ℝ _ _ _ 1 q39 (Cash.L.packD _ _ q36)) :); (Cash.L.botD _ q81 :)
                                                        have q83 := fun (q73 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q54) 6) => have q78 := (fun (q75 : 0 < q3⁻¹) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                          (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q5) (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                                                          (@Cash.Proof.azr ℝ _ _)) q75 :); have q77 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q76) q73 :); (Cash.L.botD _ q77 :) :); (Or.elim (And.left q74) q78 q82 :)
                                                        have q85 := fun (q59 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q55) 6) => Cash.L.Product.conflict _ _ _ q61 _ _ _ (Cash.L.refute _ _ q72) (Cash.L.refute _ _ q83) q59 rfl
                                                        have q86 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q58 (Cash.L.refute _ _ q85)
                                                        have q87 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                        have q88 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q60 rfl
                                                        have q89 := Cash.Proof.normMul _ _ _ _ _ q38 (@Cash.Proof.normAtom ℝ _ _) q88
                                                        have q90 := Eq.trans (@Cash.Rules.div_rule ℝ q5 (4 * HR.rad K) q3) q89
                                                        have q91 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (eps p)) (Cash.Proof.normNeg _ _ _ q90 q87) (@Cash.Proof.ajs ℝ _ q6 _)
                                                        have q92 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q91 big
                                                        have q93 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                        have q94 := Cash.Proof.both _ _ _ _ _ _ _ q93 q18 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q95 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
                                                        have q96 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
                                                        have q97 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) q96 rfl
                                                        have q98 := Cash.Proof.mulL _ _ _ _ _ _ q95 q97 (@Cash.Proof.aj ℝ _ _ _)
                                                        have q99 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) q98 (Cash.L.negD _ _ 5 q94 (Cash.L.packD _ _ q92))
                                                        have q100 := @Cash.Proof.cLeaf ℝ q5 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q101 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
                                                        have q102 := Cash.Proof.both _ _ _ _ _ _ _ q100 q101 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        have q103 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q5 q55) rfl
                                                        have q104 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 3⟩) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) q96 rfl
                                                        have q105 := Cash.Proof.mulL _ _ _ _ _ _ q103 q104 (@Cash.Proof.aj ℝ _ _ q6)
                                                        have q106 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q105 (Cash.L.negD _ _ _ q102 q99)
                                                        have q107 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)
                                                        have q108 := Cash.Proof.left0 _ _ _ _ _ q93 (@Cash.Proof.azl ℝ q5 q6)
                                                        have q109 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q110 := Cash.Proof.left1 _ _ _ _ _ q109 (@Cash.Proof.azr ℝ q5 q8)
                                                        have q112 := fun (q53 : Cash.L.D q57 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q6) q107 q108 q110 _ _ _ _
                                                          (@Cash.L.topD ℝ q5 q6) q86 q106 q53 (@Eq.refl Bool true)
                                                        have q113 := @Cash.L.unpackD ℝ q5 q57 Cash.Proof.Kind.ge (Cash.L.refute _ _ q112)
                                                        have q114 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q115 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q114
                                                        have q116 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                        have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹)) q116
                                                        have q118 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ q30) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps))
                                                        have q119 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q115 q117 q118) (And.right (And.right (Cash.L.Rules.inv q3)))
                                                        have q120 := @Cash.Proof.cLeaf ℝ q5 q30 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q121 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q122 := Cash.Proof.both _ _ _ _ _ _ _ q121 q120 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                                                        let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                                        have q124 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q123 (Cash.Proof.leaf ⟨1, 0, 0⟩ q30)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q122 (Cash.L.packD _ _ q119))
                                                        let q126 := Cash.Proof.node q29 (Cash.Proof.node q123 q56)
                                                        have q127 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q3 q3 _ _ (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ q5 q3) (@Cash.Proof.normAtom ℝ _ _))
                                                          (@Cash.Proof.normAtom ℝ q5 (log q3⁻¹))
                                                        have q128 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q129 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps))
                                                        have q130 := Cash.Proof.both _ _ _ _ _ _ _ q128 (Cash.Proof.left0 _ _ _ _ _ q121 q129) q129
                                                        have q131 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q32 q127 q107 q88 (@Cash.Proof.aj ℝ q5 q29 q123) q130
                                                        have q133 := fun (q125 : Cash.L.D q126 3) => Cash.L.orClash _ _ _ _ q131 (@Cash.L.posScaleD ℝ _ _ _ _ 3 (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) q58 (@Cash.L.weaken ℝ _ _ 1 3
                                                          (@Eq.refl Bool true) (Cash.L.refute _ _ q85))) (@Cash.L.negD ℝ _ q126 _ 3 (@Cash.Proof.both ℝ _ q29 _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                          (@Cash.Proof.both ℝ _ q123 q56 _ _ _ _ _ q116 q109 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) q125)
                                                        have q134 := @Cash.L.unpackD ℝ q5 q126 Cash.Proof.Kind.eq (Cash.L.refute _ _ q133)
                                                        have q135 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)) 1 Cash.Proof.eps)
                                                        have q136 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q135 (@Eq.refl Bool true)
                                                        have q137 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)
                                                        have q138 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q137 (@Eq.refl Bool true)
                                                        have q139 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps)
                                                        have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q139 (@Eq.refl Bool true)
                                                        have q141 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                          ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps))
                                                        have q142 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q28)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                          (Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q55)) 1 Cash.Proof.eps)))
                                                        have q143 := Cash.Proof.mulL _ _ _ _ _ _ q136 (Cash.Proof.mulL _ _ _ _ _ _ q138 q140 q141) q142
                                                        have q144 := Cash.Proof.hadd _ _ _ _ _ q124 (Cash.Proof.heqMul _ _ _ q134 q143) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q123 _ _ _ _ _ _ q116 (@Cash.Proof.aj ℝ _ _ _)
                                                          (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q145 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q113 q144 (@Cash.Proof.both ℝ _ q8 q56 _ _ _ _ _ (@Cash.Proof.aj ℝ _ q8 _) (@Cash.Proof.right1 ℝ _ _ _ q56 _ _ q109
                                                          (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                        have q147 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                        have q149 := fun (q1 : ¬4 * HR.rad K ≤ q3) => have q42 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q38 q40 q41) (Cash.Proof.negLE _ _ _ q1) :);
                                                          have q47 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q43 q45 q46) (Cash.L.packD _ _ q42) :);
                                                          have q49 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q33 q48 q41) q47 :); have q51 := (fun (q27 : Cash.L.D q31 6) =>
                                                          Cash.L.OrderBox.conflict _ _ _ _ _ _ q32 (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
                                                          (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ q29 _ _ _ q29 (@Cash.Proof.cLeaf ℝ _ q30 _ _ rfl) (@Cash.Proof.azr ℝ _ q29)) _ 1 _ _ q35
                                                          (Cash.L.packD _ _ q36) q49 q27 rfl :); have q52 := (@Cash.L.unpackD ℝ q5 q31 Cash.Proof.Kind.gt (Cash.L.refute _ _ q51) :);
                                                          have q146 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q52 q145 (@Cash.Proof.both ℝ _ q29 _ _ _ q8 _ q8 (@Cash.Proof.right1 ℝ _ q8 _ q29 _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _
                                                          (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ q5 q8)) q120 (@Cash.Proof.azr ℝ q5 q8)) :); have q148 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q26 q146 q147 :);
                                                          (Cash.Proof.hfalse q148 :)
                                                        exact Classical.byContradiction q149))
  refine ⟨y,f,c,d.trans ?_⟩
  let v := p.v + 2*p.t.L*p.eps
  have fuel : p.t.fuel K v - p.t.fuel K p.v = 2*p.eps := by
    rw [Wing.fuel_sub]
    unfold v
    have l : 0 < (p.t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 _ _ _ _ _
                                  let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                  have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                  have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                  have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.m)) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                  have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (And.left (mL p.t))
                                  have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q14 := Cash.L.negD _ _ 6 q13 (Cash.L.negD _ _ 5 q11 (Cash.L.packD _ _ q8))
                                  have q16 := fun (q2 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                    Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _))
                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q2 q4 q14 (@Cash.L.topD ℝ _ _) rfl
                                  have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                    (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q3 p.t.L)
                                  have q18 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q19 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q20 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) q19
                                  have q21 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                  have q22 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q20 q21
                                  have q25 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q3
                                    (Nat.cast p.t.m)) q10) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                  have q26 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q12 q19 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (Cash.L.packD _ _ q25)
                                  have q27 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                  have q28 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))
                                  have q29 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                  have q30 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q31 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                  have q32 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                  have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                  have q34 := Cash.Proof.both _ _ _ _ _ _ _ q32 q33 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                  have q35 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                    (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                  have q37 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast p.t.L))) => have q23 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q22 (Cash.Proof.negLT _ _ _ q1) :); have q24 := (Cash.L.intersect _ 5 6
                                    (Cash.L.packD _ _ q17) (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q23)) :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ q27 q28 (Cash.Proof.left1 _ _ _ _ _ q18 q29) (Cash.Proof.left0 _ _ _ _ _ q30 q31) _ _ 6 7
                                                                                                                 (Cash.L.refute _ _ q16) q24 q26 (Cash.L.negD _ _ _ q34 q35) (@Eq.refl Bool true) :)
                                  exact Classical.byContradiction q37)
    field_simp; ring
  have big' : 4 * HR.rad K / exp v ≤ p.eps := by (set_option backward.isDefEq.respectTransparency false in
                                                  rename_i qi1 qi2 _ _ _ _ _
                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                  let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                  let q5 := p.v
                                                  let q6 := rexp (q5 - p.g)
                                                  let q7 := Cash.Proof.pre q6⁻¹ 1 Cash.Proof.eps
                                                  let q8 := Cash.Proof.pre (HR.rad K) 1 q7
                                                  let q9 := Cash.Proof.leaf ⟨4, 0, 0⟩ q8
                                                  let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
                                                  let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
                                                  let q12 := Cash.Proof.pre (eps p) 1 Cash.Proof.eps
                                                  let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                                  let q14 := Cash.Proof.pre (Cash.L.Lg q13) 1 Cash.Proof.eps
                                                  let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
                                                  have q16 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q17 := Cash.Proof.left1 _ _ _ _ _ q16 (@Cash.Proof.azr ℝ q4 q9)
                                                  have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                  have q20 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q7)
                                                  have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                                                  let q23 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                                  let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                                  have q25 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q26 := Cash.Proof.left0 _ _ _ _ _ q25 (@Cash.Proof.azl ℝ q4 q24)
                                                  have q27 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                  have q28 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q29 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q30 := Cash.Proof.both _ _ _ _ _ _ _ q28 q29 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q31 := @Cash.Proof.cLeaf ℝ q4 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q32 := Cash.Proof.both _ _ _ _ _ _ _ q25 q31 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q24 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q28)
                                                    (@Cash.Proof.ajs ℝ _ q24 _)) (@HR.one_le_rad _ _ qi2)
                                                  have q34 := Cash.L.negD _ _ 6 q30 (Cash.L.negD _ _ 5 q32 (Cash.L.packD _ _ q33))
                                                  have q36 := fun (q22 : Cash.L.D q24 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q24) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q26
                                                    (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q22 q27 q34 (@Cash.L.topD ℝ _ _) rfl
                                                  have q38 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q6))
                                                  let q44 := Cash.Proof.pre q6 1 Cash.Proof.eps
                                                  have q45 := @Cash.Proof.cLeaf ℝ q4 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q46 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) q45
                                                  have q47 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                  have q48 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q46 q47
                                                  have q50 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q6 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4)
                                                    (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (q5 - p.g)))
                                                  have q52 := fun (q43 : q6 ≤ 0) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q48 q43 :); have q51 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q49) (Cash.L.negD _ _ 1 q45
                                                    (Cash.L.packD _ _ q50)) :); (Cash.L.botD _ q51 :)
                                                  have q53 := fun (q37 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q7) 6) => have q42 := (fun (q39 : 0 < q6⁻¹) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                    (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                    (@Cash.Proof.azr ℝ _ _)) q39 :); have q41 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q40) q37 :); (Cash.L.botD _ q41 :) :); (Or.elim (And.left q38) q42 q52 :)
                                                  have q55 := fun (q19 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q8) 6) => Cash.L.Product.conflict _ _ _ q21 _ _ _ (Cash.L.refute _ _ q36) (Cash.L.refute _ _ q53) q19 rfl
                                                  have q56 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q18 (Cash.L.refute _ _ q55)
                                                  have q57 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q23) rfl
                                                  have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q57
                                                  have q59 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q20 rfl
                                                  have q60 := Cash.Proof.normMul _ _ _ _ _ q58 (@Cash.Proof.normAtom ℝ _ _) q59
                                                  have q61 := Eq.trans (@Cash.Rules.div_rule ℝ q4 (4 * HR.rad K) q6) q60
                                                  have q62 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                                  have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (eps p)) (Cash.Proof.normNeg _ _ _ q61 q62) (@Cash.Proof.ajs ℝ _ q13 _)
                                                  have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 big
                                                  have q65 := @Cash.Proof.cLeaf ℝ q4 q8 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                                  have q66 := @Cash.Proof.cLeaf ℝ q4 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q68 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q8) rfl
                                                  have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                                  have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q71 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) q70 (Cash.L.negD _ _ 5 q67 (Cash.L.packD _ _ q64))
                                                  have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q12) rfl
                                                  have q73 := @Cash.Proof.aj ℝ q4 q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                  have q74 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q18 q72 q73) q71
                                                  have q76 := fun (q3 : Cash.L.D (Cash.Proof.node q11 q15) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9)
                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q13) q17 (@Cash.Proof.left1 ℝ _ q11 q15 _ _ q11 (@Cash.Proof.cLeaf ℝ _ q14 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) _ _ _ _ q56
                                                    (@Cash.L.topD ℝ q4 q13) q74 q3 rfl
                                                  have q77 := @Cash.Proof.cLeaf ℝ q4 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q78 := @Cash.Proof.cLeaf ℝ q4 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q79 := Cash.Proof.both _ _ _ _ _ _ _ q77 q78 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q80 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) (Cash.Proof.leaf ⟨1, 0, 0⟩ q14)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q79 (Cash.L.refute _ _ q76))
                                                  have q81 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                                  have q82 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                  have q83 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q84 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                  have q85 := Cash.L.log2Upper _ _ q82 (Cash.Proof.left1 _ _ _ _ _ q83 q84)
                                                  have q86 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                  have q87 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                  have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q87 rfl
                                                  have q89 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q90 := Cash.L.posScaleD _ _ _ 1 q81 q89 (Cash.L.packD _ _ q85)
                                                  have q91 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q90
                                                  have q92 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                  have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) q87 rfl
                                                  have q94 := Cash.Proof.mulL _ _ _ _ _ _ q92 q93 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q95 := Cash.Proof.hmul _ _ _ _ _ q91 (@Cash.Proof.hpos ℝ q4 (⟨69314719, 0, 0⟩) rfl) q94
                                                  let q96 : ℝ := Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps
                                                  let q97 := Cash.Proof.pre (eps p) 1 q96
                                                  have q98 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q97) (@Eq.refl Bool true)
                                                  let q99 := Cash.Proof.pre q5 1 Cash.Proof.eps
                                                  have q100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q99) rfl
                                                  have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                  let q102 := q5 + 2 * Nat.cast p.t.L * eps p
                                                  let q103 := rexp q102
                                                  let q104 := Cash.Proof.pre (log q103) 1 Cash.Proof.eps
                                                  have q105 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q4 q104) (@Eq.refl Bool true)
                                                  let q106 := Cash.Proof.leaf ⟨1, 0, 1⟩ q99
                                                  let q107 := Cash.Proof.leaf ⟨0, 1, 1⟩ q104
                                                  have q108 := Cash.Proof.mulL _ _ _ _ _ _ q100 q105 (@Cash.Proof.aj ℝ q4 q106 q107)
                                                  let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                                                  let q110 := Cash.Proof.node q106 q107
                                                  have q111 := Cash.Proof.mulL _ _ _ _ _ _ q98 q108 (@Cash.Proof.aj ℝ q4 q109 q110)
                                                  have q112 := Cash.Proof.preR (eps p) _ _ _ 1 (@Cash.Proof.epsR ℝ q4 q96)
                                                  have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q112 rfl
                                                  have q114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q96) rfl
                                                  have q115 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.t.L)) q114
                                                  have q116 := Cash.Proof.normMul _ _ _ _ _ q115 (@Cash.Proof.normAtom ℝ q4 (eps p)) q113
                                                  have q117 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q116 (@Cash.Proof.ajs ℝ _ _ _)
                                                  have q118 := @Cash.Proof.cLeaf ℝ q4 q104 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q118
                                                  let q120 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
                                                  let q121 := Cash.Proof.leaf ⟨0, 1, 0⟩ q104
                                                  have q122 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) (Cash.Proof.node q120 q121)
                                                  have q123 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q120 q121) q122
                                                  have q124 := @And.right (0 < q103) (log q103 = q102) (Cash.L.Rules.exp q102)
                                                  have q125 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q117 q119 q123) q124
                                                  have q126 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 1⟩) rfl) q111 (Cash.L.packD _ _ q125)
                                                  have q127 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q109 q110) Cash.Proof.Kind.eq q126
                                                  have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q97) rfl
                                                  have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q99) rfl
                                                  have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                  have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ _ _)
                                                  let q132 := Cash.Proof.leaf ⟨0, 1, 0⟩ q99
                                                  let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ q104
                                                  let q134 := Cash.Proof.node q132 q133
                                                  have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ q97) q134
                                                  have q136 := Cash.Proof.heqMul _ _ _ q127 (Cash.Proof.mulL _ _ _ _ _ _ q128 q131 q135)
                                                  let q137 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                  have q138 := @Cash.Proof.cLeaf ℝ q4 q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q139 := Cash.Proof.both _ _ _ _ _ _ _ q28 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q140 := @Cash.Proof.cLeaf ℝ q4 q137 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q141 := Cash.Proof.both _ _ _ _ _ _ _ q25 q140 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q142 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q28)
                                                    (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
                                                  have q143 := Cash.L.negD _ _ 6 q139 (Cash.L.negD _ _ 5 q141 (Cash.L.packD _ _ q142))
                                                  let q144 := Cash.Proof.leaf ⟨1, 0, 0⟩ q137
                                                  let q145 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q144
                                                  have q146 := @Cash.L.unpackD ℝ q4 q145 Cash.Proof.Kind.ge q143
                                                  have q147 := Cash.Proof.hadd _ _ _ _ _ q136 q146 (@Cash.Proof.left0 ℝ _ _ q134 q145 _ _ (@Cash.Proof.right1 ℝ _ _ q144 _ _ _ (@Cash.Proof.aj ℝ _ _ q144) (@Cash.Proof.aj ℝ _ _ _))
                                                    (@Cash.Proof.aj ℝ _ _ q134))
                                                  have q149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q112 rfl
                                                  have q150 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.t.L)) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                    (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 p.t.L)
                                                  have q151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q152 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (eps p)) q151 (@Cash.Proof.azr ℝ q4 q13)
                                                  have q153 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q152 (And.left (@eps_pos _ _ qi2 p))
                                                  have q155 := fun (q148 : Cash.L.D q109 2) => Cash.L.Product.conflict _ _ _ q149 5 1 _ (Cash.L.packD _ _ q150) (Cash.L.packD _ _ q153) q148 (@Eq.refl Bool true)
                                                  have q156 := @Cash.L.unpackD ℝ q4 q109 Cash.Proof.Kind.ge (Cash.L.refute _ _ q155)
                                                  have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q97) rfl
                                                  have q158 := @Cash.Proof.hmul ℝ _ Cash.Proof.Kind.ge Cash.Proof.Kind.gt q109 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) q156 (@Cash.Proof.hpos ℝ q4
                                                    (⟨2, 0, 0⟩) rfl) q157
                                                  have q159 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q144
                                                  have q160 := @Cash.Proof.cLeaf ℝ q4 q97 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                  have q161 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q97) q144 (Cash.Proof.leaf ⟨2, 0, 0⟩ q97) Cash.Proof.z q144 q160 (@Cash.Proof.azl ℝ q4 q144)
                                                  have q162 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q161 q159) (@Cash.Proof.aj ℝ q4 q145 q134)
                                                  have q163 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q147 q158 q162
                                                  have q164 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) rfl
                                                  have q165 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps) q144
                                                  let q166 := Cash.Proof.node (Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps) q144
                                                  have q167 := @Cash.Proof.aj ℝ q4 q166 (Cash.Proof.leaf ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                  have q168 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q164 q165) q167
                                                  have q169 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q166 (Cash.Proof.leaf ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) q134
                                                  have q170 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q95 q163 (Cash.Proof.right0 _ _ _ _ _ q168 q169)
                                                  let q172 := Cash.Proof.pre (rexp v)⁻¹ 1 Cash.Proof.eps
                                                  let q173 := Cash.Proof.pre (HR.rad K) 1 q172
                                                  let q174 := Cash.Proof.leaf ⟨4, 0, 0⟩ q173
                                                  let q175 := Cash.Proof.pre (Cash.L.Lg q174) 1 Cash.Proof.eps
                                                  let q176 := Cash.Proof.leaf ⟨1, 0, 0⟩ q175
                                                  let q177 := Cash.Proof.pre (log (rexp v)⁻¹) 1 Cash.Proof.eps
                                                  let q178 := Cash.Proof.leaf ⟨0, 1, 0⟩ q177
                                                  let q179 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q23)) 1 Cash.Proof.eps
                                                  let q180 := Cash.Proof.leaf ⟨0, 1, 0⟩ q179
                                                  let q181 := Cash.Proof.node q176 (Cash.Proof.node q178 q180)
                                                  have q182 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ q23)
                                                  have q183 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q4 q172)
                                                  have q184 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q183 rfl
                                                  have q185 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q103 q103 _ _ (@Cash.Proof.normAtom ℝ _ q103) (@Cash.Proof.normAtom ℝ _ q103) (@Cash.Proof.normAtom ℝ _ _))
                                                    (@Cash.Proof.normAtom ℝ q4 (log (rexp v)⁻¹))
                                                  let q186 := Cash.Proof.leaf ⟨1, 0, 0⟩ q179
                                                  let q187 := Cash.Proof.leaf ⟨1, 0, 0⟩ q177
                                                  have q188 := @Cash.Proof.cLeaf ℝ q4 q177 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q189 := @Cash.Proof.cLeaf ℝ q4 q179 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q190 := @Cash.Proof.both ℝ _ q178 q180 q187 q186 Cash.Proof.z Cash.Proof.z Cash.Proof.z q188 q189 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q191 := @Cash.Proof.left1 ℝ _ q176 (Cash.Proof.node q178 q180) (Cash.Proof.node q187 q186) Cash.Proof.z q176 q190 (@Cash.Proof.azr ℝ q4 q176)
                                                  have q192 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q182 q185 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q174) q184 (@Cash.Proof.ajs ℝ q4 q186 q187) q191
                                                  have q193 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q173) (@Eq.refl Bool true)
                                                  let q195 := Cash.Proof.leaf ⟨1, 0, 0⟩ q173
                                                  have q196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
                                                  have q198 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 (rexp v)))
                                                  let q204 := Cash.Proof.pre q103 1 Cash.Proof.eps
                                                  have q205 := @Cash.Proof.cLeaf ℝ q4 q204 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q206 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q103) q205
                                                  have q207 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q204)
                                                  have q208 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q206 q207
                                                  have q210 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q103 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q103) q151 (@Cash.Proof.azr ℝ _ _)) (And.left
                                                    (Cash.L.Rules.exp q102))
                                                  have q212 := fun (q203 : rexp v ≤ 0) => have q209 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q208 q203 :); have q211 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q209)
                                                    (Cash.L.negD _ _ 1 q205 (Cash.L.packD _ _ q210)) :); (Cash.L.botD _ q211 :)
                                                  have q213 := fun (q197 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q172) 6) => have q202 := (fun (q199 : 0 < (rexp v)⁻¹) => have q200 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                                    (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                    (@Cash.Proof.azr ℝ _ _)) q199 :); have q201 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q200) q197 :); (Cash.L.botD _ q201 :) :); (Or.elim (And.left q198) q202 q212 :)
                                                  have q215 := fun (q194 : Cash.L.D q195 6) => Cash.L.Product.conflict _ _ _ q196 _ _ _ (Cash.L.refute _ _ q36) (Cash.L.refute _ _ q213) q194 (@Eq.refl Bool true)
                                                  have q216 := @Cash.L.weaken ℝ _ q195 1 3 rfl (Cash.L.refute _ _ q215)
                                                  have q217 := @Cash.L.posScaleD ℝ _ q195 q174 (Cash.Proof.leaf ⟨4, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q193 q216
                                                  have q218 := fun (q171 : Cash.L.D q181 3) => Cash.L.orClash _ _ _ _ q192 q217 q171
                                                  have q219 := @Cash.L.unpackD ℝ q4 q181 Cash.Proof.Kind.eq (Cash.L.refute _ _ q218)
                                                  have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q175) (@Eq.refl Bool true)
                                                  have q221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q177) rfl
                                                  have q222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q179) (@Eq.refl Bool true)
                                                  have q223 := @Cash.Proof.mulL ℝ _ q178 q180 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q187 q186 (Cash.Proof.node q187 q186) q221 q222 (@Cash.Proof.aj ℝ q4 q187 q186)
                                                  let q224 := Cash.Proof.leaf ⟨0, 1, 0⟩ q175
                                                  have q225 := @Cash.Proof.aj ℝ q4 q224 (Cash.Proof.node q187 q186)
                                                  have q226 := Cash.Proof.heqMul _ _ _ q219 (Cash.Proof.mulL _ _ _ _ _ _ q220 q223 q225)
                                                  have q227 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                                  have q228 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                  have q229 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                  have q230 := Cash.L.log2Lower _ _ q82 (Cash.Proof.left0 _ _ _ _ _ q228 q229)
                                                  have q231 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q232 := Cash.Proof.both _ _ _ _ _ _ _ q228 q231 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q233 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                  have q234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q87 rfl
                                                  have q235 := Cash.Proof.mulL _ _ _ _ _ _ q233 q234 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q236 := Cash.L.posScaleD _ _ _ 2 q227 q235 (Cash.L.negD _ _ 1 q232 (Cash.L.packD _ _ q230))
                                                  have q237 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                                  have q238 := Cash.Proof.both _ _ _ _ _ _ _ q28 q237 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q239 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                    ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q238 q236)
                                                  have q240 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                  have q241 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) q87 rfl
                                                  have q242 := Cash.Proof.mulL _ _ _ _ _ _ q240 q241 (@Cash.Proof.aj ℝ _ _ _)
                                                  have q243 := Cash.Proof.hmul _ _ _ _ _ q239 (@Cash.Proof.hpos ℝ q4 (⟨69314718, 0, 0⟩) rfl) q242
                                                  let q244 := Cash.Proof.pre p.g 1 Cash.Proof.eps
                                                  have q245 := @Cash.Proof.cLeaf ℝ q4 q244 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q246 := Cash.Proof.both _ _ _ _ _ _ _ q140 q245 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q247 := @Cash.Proof.cLeaf ℝ q4 q244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q248 := Cash.Proof.both _ _ _ _ _ _ _ q138 q247 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q249 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ q144 _ (@Cash.Proof.normAtom ℝ _ _) q140)
                                                    (@Cash.Proof.ajs ℝ _ _ _)) (@large _ _ qi2 p)
                                                  have q250 := Cash.L.negD _ _ 6 q246 (Cash.L.negD _ _ 5 q248 (Cash.L.packD _ _ q249))
                                                  let q251 := Cash.Proof.leaf ⟨0, 1, 0⟩ q137
                                                  let q252 := Cash.Proof.leaf ⟨1, 0, 0⟩ q244
                                                  have q253 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q251 q252) Cash.Proof.Kind.ge q250
                                                  have q254 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q243 q253 (@Cash.Proof.both ℝ _ _ _ q251 q252 _ _ _ (@Cash.Proof.aj ℝ _ _ q251) (@Cash.Proof.aj ℝ _ _ q252) (@Cash.Proof.aj ℝ _ _ _))
                                                  let q255 := Cash.Proof.node q251 q224
                                                  have q256 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 69314718, 0⟩ Cash.Proof.eps) q255
                                                  have q257 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q224 q251) q256
                                                  let q258 := Cash.Proof.node q186 q252
                                                  have q259 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q258
                                                  have q260 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q186 q252) q259
                                                  let q261 := Cash.Proof.node (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q258
                                                  have q262 := Cash.Proof.left1 _ _ _ _ _ q260 (@Cash.Proof.aj ℝ q4 q187 q261)
                                                  have q263 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 69314718, 0⟩ Cash.Proof.eps) q255) (Cash.Proof.node q187 q261)
                                                  have q264 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q226 q254 (Cash.Proof.both _ _ _ _ _ _ _ q257 q262 q263)
                                                  have q265 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) rfl
                                                  have q266 := @Cash.Proof.right0 ℝ _ q251 q224 q144 Cash.Proof.z q224 q140 (@Cash.Proof.azl ℝ q4 q224)
                                                  have q267 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps) q144 (Cash.Proof.leaf ⟨0, 69314718, 0⟩ Cash.Proof.eps) q255 Cash.Proof.z q224 q224 q265 q266
                                                    (@Cash.Proof.azl ℝ q4 q224)
                                                  have q268 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
                                                  have q269 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q258 (Cash.Proof.leaf
                                                    ⟨0, 100000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q258 q268 (@Cash.Proof.azl ℝ q4 q258)
                                                  have q270 := Cash.Proof.right1 _ _ _ _ _ q269 (@Cash.Proof.aj ℝ q4 q187 q258)
                                                  let q271 := Cash.Proof.node q187 q258
                                                  have q272 := Cash.Proof.both _ _ _ _ _ _ _ q267 q270 (@Cash.Proof.aj ℝ q4 q224 q271)
                                                  have q273 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q224 q271) q134
                                                  have q274 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q170 q264 (Cash.Proof.left0 _ _ _ _ _ q272 q273)
                                                  have q275 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 p.g) q247
                                                  have q276 := @Cash.Proof.ajs ℝ q4 q120 (Cash.Proof.leaf ⟨0, 1, 0⟩ q244)
                                                  have q277 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q5) q275 q276
                                                  let q278 := Cash.Proof.pre (log q6) 1 Cash.Proof.eps
                                                  have q279 := @Cash.Proof.cLeaf ℝ q4 q278 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q280 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log q6)) q279
                                                  let q281 := Cash.Proof.leaf ⟨0, 1, 0⟩ q278
                                                  have q282 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q244) (Cash.Proof.node q281 q120)
                                                  have q283 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q4 q120 q281) q282
                                                  have q284 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q277 q280 q283) (And.right (Cash.L.Rules.exp (q5 - p.g)))
                                                  have q285 := @Cash.Proof.cLeaf ℝ q4 q278 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q286 := @Cash.Proof.cLeaf ℝ q4 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  let q287 := Cash.Proof.leaf ⟨1, 0, 0⟩ q278
                                                  have q288 := @Cash.Proof.both ℝ _ q281 q120 q287 q132 Cash.Proof.z Cash.Proof.z Cash.Proof.z q285 q286 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q289 := Cash.Proof.both _ _ _ _ _ _ _ q245 q288 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q290 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q252 (Cash.Proof.node q287 q132)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q289 (Cash.L.packD _ _ q284))
                                                  have q291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q244) rfl
                                                  have q292 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q278) (@Eq.refl Bool true)
                                                  have q293 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q99) rfl
                                                  have q294 := @Cash.Proof.mulL ℝ _ q287 q132 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q281 q120 (Cash.Proof.node q281 q120) q292 q293 (@Cash.Proof.aj ℝ q4 q281 q120)
                                                  have q295 := Cash.Proof.heqMul _ _ _ q290 (Cash.Proof.mulL _ _ _ _ _ _ q291 q294 q282)
                                                  let q297 := Cash.Proof.pre (log q6⁻¹) 1 Cash.Proof.eps
                                                  let q298 := Cash.Proof.leaf ⟨0, 1, 0⟩ q297
                                                  let q299 := Cash.Proof.node (Cash.Proof.node q11 q180) q298
                                                  have q300 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q6 q6 _ _ (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ q4 q6) (@Cash.Proof.normAtom ℝ _ _))
                                                    (@Cash.Proof.normAtom ℝ _ _)
                                                  let q301 := Cash.Proof.leaf ⟨1, 0, 0⟩ q297
                                                  have q302 := Cash.Proof.left1 _ _ _ _ _ q189 (@Cash.Proof.azr ℝ q4 q11)
                                                  have q303 := @Cash.Proof.cLeaf ℝ q4 q297 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q304 := Cash.Proof.both _ _ _ _ _ _ _ q302 q303 (@Cash.Proof.azr ℝ q4 q11)
                                                  have q305 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q182 q300 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q9) q59 (@Cash.Proof.aj ℝ q4 q186 q301) q304
                                                  have q307 := fun (q296 : Cash.L.D q299 3) => Cash.L.orClash _ _ _ _ q305 (@Cash.L.posScaleD ℝ _ _ q9 _ 3 (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q18 (@Cash.L.weaken ℝ _ _ 1 3
                                                    (@Eq.refl Bool true) (Cash.L.refute _ _ q55))) q296
                                                  have q308 := @Cash.L.unpackD ℝ q4 q299 Cash.Proof.Kind.eq (Cash.L.refute _ _ q307)
                                                  have q309 := Cash.Proof.hadd _ _ _ _ _ q295 q308 (@Cash.Proof.both ℝ _ _ _ _ q298 _ _ _ (@Cash.Proof.right1 ℝ _ q11 q180 _ _ _ (@Cash.Proof.ajs ℝ _ _ q180) (@Cash.Proof.aj ℝ _ q11 _))
                                                    (@Cash.Proof.aj ℝ _ _ q298) (@Cash.Proof.aj ℝ _ _ _))
                                                  let q311 := Cash.Proof.node q176 q15
                                                  have q312 := @Cash.Proof.left1 ℝ _ q174 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) q13 Cash.Proof.z q174 q16 (@Cash.Proof.azr ℝ q4 q174)
                                                  have q313 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q193 (@Cash.L.topD ℝ q4 q195)
                                                  have q314 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (eps p)) q66
                                                  have q315 := @Cash.Proof.aj ℝ q4 q174 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12)
                                                  have q316 := Cash.Proof.normSub _ _ _ _ _ (@Eq.trans ℝ _ _ q174 (@Cash.Rules.div_rule ℝ _ _ _) (@Cash.Proof.normMul ℝ _ _ _ _ _ q174 q58 (@Cash.Proof.normAtom ℝ _ _) q184)) q314 q315
                                                  have q318 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q173) rfl
                                                  have q319 := @Cash.Proof.aj ℝ q4 q195 (Cash.Proof.leaf ⟨0, 1, 3⟩ q12)
                                                  have q320 := @Cash.Proof.mulL ℝ _ q174 (Cash.Proof.leaf ⟨0, 1, 0⟩ q12) (Cash.Proof.leaf ⟨1, 0, 3⟩ Cash.Proof.eps) q195 (Cash.Proof.leaf ⟨0, 1, 3⟩ q12) (Cash.Proof.node q195 (Cash.Proof.leaf
                                                    ⟨0, 1, 3⟩ q12)) q318 q69 q319
                                                  have q323 := Cash.Proof.left1 _ _ _ _ _ q78 (@Cash.Proof.azr ℝ q4 q176)
                                                  have q327 := @Cash.Proof.cLeaf ℝ q4 q104 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q328 := Cash.Proof.both _ _ _ _ _ _ _ q188 q327 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q329 := And.right (And.right (Cash.L.Rules.inv (rexp v)))
                                                  have q330 := @Cash.Proof.cLeaf ℝ q4 q177 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q331 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp v)⁻¹)) q330
                                                  have q332 := @Cash.Proof.normSub ℝ _ (-log (rexp v)) (log (rexp v)⁻¹) q121 q178 (Cash.Proof.node q178 q121) q119 q331 (@Cash.Proof.ajs ℝ q4 q121 q178)
                                                  have q333 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q332 q329
                                                  have q334 := @Cash.L.negD ℝ _ (Cash.Proof.node q178 q121) (Cash.Proof.node q187 q133) 4 q328 (Cash.L.packD _ _ q333)
                                                  have q335 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q187 q133) Cash.Proof.Kind.eq q334
                                                  have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q177) rfl
                                                  have q337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q104) rfl
                                                  have q338 := Cash.Proof.mulL _ _ _ _ _ _ q336 q337 (@Cash.Proof.aj ℝ q4 q178 q121)
                                                  have q340 := Cash.Proof.both _ _ _ _ _ _ _ q285 q303 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q341 := @Cash.Proof.cLeaf ℝ q4 q297 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q342 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q341
                                                  have q343 := Cash.Proof.normSub _ _ _ _ _ q280 q342 (@Cash.Proof.aj ℝ q4 q281 q298)
                                                  have q344 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q343 (And.right (And.right (Cash.L.Rules.inv q6)))
                                                  have q345 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q287 q301) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q340 (Cash.L.packD _ _ q344))
                                                  let q347 := Cash.Proof.node q180 (Cash.Proof.leaf ⟨0, 1, 0⟩ q244)
                                                  let q348 := Cash.Proof.node q11 q176
                                                  let q349 := Cash.Proof.node q178 q347
                                                  have q350 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q4 q11 q176) (@Cash.Proof.ajs ℝ q4 q347 q178) (@Cash.Proof.aj ℝ q4 q348 q349)
                                                  have q351 := @Cash.Proof.left0 ℝ _ q281 q120 q287 Cash.Proof.z q120 q285 (@Cash.Proof.azl ℝ q4 q120)
                                                  let q352 := Cash.Proof.node q15 q121
                                                  have q353 := Cash.Proof.right1 _ _ _ _ _ q303 (@Cash.Proof.azr ℝ q4 q352)
                                                  have q354 := Cash.Proof.both _ _ _ _ _ _ _ q351 q353 (@Cash.Proof.aj ℝ q4 q120 q352)
                                                  have q355 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node q348 q349) (Cash.Proof.node q120 q352)
                                                  have q357 := @Cash.Proof.cLeaf ℝ q4 q175 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q358 := @Cash.Proof.right1 ℝ _ q11 q176 q224 Cash.Proof.z q11 q357 (@Cash.Proof.azr ℝ q4 q11)
                                                  have q359 := @Cash.Proof.cLeaf ℝ q4 q179 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                  have q360 := @Cash.Proof.both ℝ _ q186 q252 q180 (Cash.Proof.leaf ⟨0, 1, 0⟩ q244) Cash.Proof.z Cash.Proof.z Cash.Proof.z q359 q247 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q361 := @Cash.Proof.both ℝ _ q187 q258 q178 q347 Cash.Proof.z Cash.Proof.z Cash.Proof.z q330 q360 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                  have q362 := @Cash.Proof.both ℝ _ q224 q271 q348 q349 q11 Cash.Proof.z q11 q358 q361 (@Cash.Proof.azr ℝ q4 q11)
                                                  have q363 := @Cash.Proof.cLeaf ℝ q4 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                  have q364 := Cash.Proof.right1 _ _ _ _ _ q118 (@Cash.Proof.azr ℝ q4 q15)
                                                  have q365 := Cash.Proof.both _ _ _ _ _ _ _ q363 q364 (@Cash.Proof.azl ℝ q4 q15)
                                                  have q366 := @Cash.Proof.both ℝ _ (Cash.Proof.node q224 q271) q134 (Cash.Proof.node q348 q349) (Cash.Proof.node q120 q352) q11 q15 (Cash.Proof.node q11 q15) q362 q365
                                                    (@Cash.Proof.aj ℝ q4 q11 q15)
                                                  have q369 := fun (q1 : ¬4 * HR.rad K / rexp v ≤ eps p) => have q317 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q316 (Cash.Proof.negLE _ _ _ q1) :);
                                                    have q321 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) q320 (Cash.L.packD _ _ q317) :); have q322 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4
                                                    (⟨4, 0, 0⟩) rfl) (@Cash.Proof.mulL ℝ _ q195 _ _ q174 _ _ q193 q72 (@Cash.Proof.aj ℝ _ q174 _)) q321 :); have q325 := (fun (q310 : Cash.L.D q311 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                                    (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q174) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q13) q312 q323 _ 1 _ _ q313 (Cash.L.packD _ _ q153) q322 q310 (@Eq.refl Bool true) :);
                                                    have q326 := (@Cash.L.unpackD ℝ q4 q311 Cash.Proof.Kind.gt (Cash.L.refute _ _ q325) :); have q339 := (Cash.Proof.hadd _ _ _ _ _ q326 (Cash.Proof.heqMul _ _ _ q335 q338)
                                                    (@Cash.Proof.both ℝ _ q176 q15 q178 q121 _ _ _ (@Cash.Proof.aj ℝ _ q176 q178) (@Cash.Proof.aj ℝ _ q15 q121) (@Cash.Proof.aj ℝ _ _ _)) :);
                                                    have q346 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q339 q345 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q287 q301 _ _ _ (@Cash.Proof.aj ℝ _ _ q301)
                                                    (@Cash.Proof.aj ℝ _ q287 _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q356 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q309 q346
                                                    (Cash.Proof.both _ _ _ _ _ _ _ q350 q354 q355) :); have q367 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q274 q356 q366 :);
                                                    have q368 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q367 (@Cash.Proof.both ℝ _ _ _ q11 q15 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true))
                                                    (@Cash.Proof.cLeaf ℝ _ q14 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q368 :)
                                                  exact Classical.byContradiction q369)
  have err : (4 * HR.rad K / exp v + 4 * HR.rad K / exp (p.v-p.g)) / p.t.L ≤ 2*p.eps := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 _ _ _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q3 := 4 * HR.rad K
     let q4 := rexp (p.v - p.g)
     let q5 : ℝ := Nat.cast p.t.L
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
     let q8 := (rexp v)⁻¹
     let q9 := q5⁻¹
     let q10 := Cash.Proof.pre q9 1 Cash.Proof.eps
     let q11 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q8 1 q10)
     have q12 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) (@Eq.refl Bool true)
     let q13 := Cash.Proof.pre (eps p) 1 Cash.Proof.eps
     have q14 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     let q15 := q4⁻¹
     let q16 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q15 1 q10)
     have q17 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) (@Eq.refl Bool true)
     let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     let q19 := Cash.Proof.leaf ⟨0, 1, 1⟩ q13
     have q20 := Cash.Proof.mulL _ _ _ _ _ _ q17 q14 (@Cash.Proof.aj ℝ q7 q18 q19)
     let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
     let q22 := Cash.Proof.node q18 q19
     have q23 := Cash.Proof.mulL _ _ _ _ _ _ q12 q20 (@Cash.Proof.aj ℝ q7 q21 q22)
     let q24 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q24) rfl
     have q26 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 4) (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) q25
     let q27 := Cash.Proof.pre q8 1 Cash.Proof.eps
     have q28 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q27)
     have q29 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q28 rfl
     have q30 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q7 q8) q29
     have q31 := Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 (rexp v)) q30
     let q32 := Cash.Proof.pre q15 1 Cash.Proof.eps
     have q33 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q32)
     have q34 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q33 (@Eq.refl Bool true)
     have q35 := Cash.Proof.normMul _ _ _ _ _ q26 (@Cash.Proof.normAtom ℝ q7 q15) q34
     have q36 := Cash.Proof.normAdd _ _ _ _ _ q31 (Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 q4) q35) (@Cash.Proof.ajs ℝ _ _ _)
     have q37 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q10)
     have q38 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q37) (@Eq.refl Bool true)
     have q39 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q10)
     have q40 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q39) (@Eq.refl Bool true)
     let q41 := Cash.Proof.leaf ⟨4, 0, 0⟩ q16
     let q42 := Cash.Proof.leaf ⟨4, 0, 0⟩ q11
     have q43 := Cash.Proof.mulL _ _ _ _ _ _ q38 q40 (@Cash.Proof.ajs ℝ q7 q41 q42)
     have q44 := Cash.Proof.normMul _ _ _ _ _ q36 (@Cash.Proof.normAtom ℝ q7 q9) q43
     have q45 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q13) rfl
     have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 (eps p)) q45
     have q47 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q48 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ _ _ q5) q44) (Cash.Proof.normNeg _ _ _ q46 q47) (@Cash.Proof.left1 ℝ _ q42 q41 _ _ _ (@Cash.Proof.aj ℝ _ q41 _) (@Cash.Proof.aj ℝ _ q42 _))
     let q52 := Cash.Proof.pre (HR.rad K) 1 q27
     have q53 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     let q54 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     have q55 := @Cash.Proof.ajs ℝ q7 q54 (Cash.Proof.leaf ⟨0, 4, 0⟩ q52)
     have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (eps p)) (Cash.Proof.normNeg _ _ _ q31 q53) q55
     have q57 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 big'
     have q58 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q59 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := Cash.Proof.both _ _ _ _ _ _ _ q58 q59 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q61 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q63 := Cash.Proof.mulL _ _ _ _ _ _ q61 q62 (@Cash.Proof.aj ℝ _ _ _)
     have q64 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q63 (Cash.L.negD _ _ 5 q60 (Cash.L.packD _ _ q57))
     have q65 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q66 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q68 := Cash.Proof.leaf ⟨1, 0, 3⟩ q13
     have q69 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) q68) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q67 q64)
     let q71 := Cash.Proof.pre q5 1 q10
     let q72 := Cash.Proof.leaf ⟨0, 1, 0⟩ q71
     let q73 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q72
     have q74 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
     let q76 := Cash.Proof.pre q5 1 Cash.Proof.eps
     have q77 := @Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q78 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q77
     have q79 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
     have q80 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q78 q79
     let q83 := Cash.Proof.leaf ⟨1, 0, 0⟩ q76
     have q84 := And.left (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
     have q86 := @Cash.Proof.cLeaf ℝ q7 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q87 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q9) q86
     have q88 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
     have q89 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q87 q88
     let q93 := Cash.Proof.pre (HR.rad K) 1 q32
     let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q93
     let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     have q96 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
     let q100 := Cash.Proof.leaf ⟨1, 0, 0⟩ q24
     have q101 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := Cash.Proof.left0 _ _ _ _ _ q101 (@Cash.Proof.azl ℝ q7 q100)
     have q103 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
     have q104 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q105 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q106 := Cash.Proof.both _ _ _ _ _ _ _ q104 q105 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q107 := @Cash.Proof.cLeaf ℝ q7 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q108 := Cash.Proof.both _ _ _ _ _ _ _ q101 q107 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q109 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q100 _ _ (@Cash.Proof.normAtom ℝ q7 (HR.rad K)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q104) (@Cash.Proof.ajs ℝ _ q100 _))
       (@HR.one_le_rad _ _ qi2)
     have q110 := Cash.L.negD _ _ 6 q106 (Cash.L.negD _ _ 5 q108 (Cash.L.packD _ _ q109))
     have q112 := fun (q99 : Cash.L.D q100 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q100) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q102 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q99 q103 q110
       (@Cash.L.topD ℝ _ _) rfl
     have q114 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q4))
     let q120 := Cash.Proof.pre q4 1 Cash.Proof.eps
     have q121 := @Cash.Proof.cLeaf ℝ q7 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q122 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q121
     have q123 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q120)
     have q124 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q122 q123
     have q126 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (p.v - p.g)))
     have q128 := fun (q119 : q4 ≤ 0) => have q125 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q124 q119 :); have q127 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q125) (Cash.L.negD _ _ 1 q121 (Cash.L.packD _ _ q126)) :);
       (Cash.L.botD _ q127 :)
     have q129 := fun (q113 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q32) 6) => have q118 := (fun (q115 : 0 < q15) => have q116 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q15 _ _ _ _
       (@Cash.Proof.normAtom ℝ q7 q15) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q115 :); have q117 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q116) q113 :);
       (Cash.L.botD _ q117 :) :); (Or.elim (And.left q114) q118 q128 :)
     have q131 := fun (q97 : Cash.L.D q94 6) => Cash.L.Product.conflict _ _ _ q98 _ _ _ (Cash.L.refute _ _ q112) (Cash.L.refute _ _ q129) q97 rfl
     have q132 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q96 (Cash.L.refute _ _ q131)
     have q133 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
     have q137 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 (rexp v)))
     have q143 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q144 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp v)) q143
     have q145 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps))
     have q146 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q144 q145
     have q148 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q149 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp v) 1 Cash.Proof.eps))
     have q150 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (rexp v)) q148 q149
     have q151 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q150 (And.left (Cash.L.Rules.exp v))
     have q153 := fun (q142 : rexp v ≤ 0) => have q147 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q146 q142 :); have q152 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q147) (Cash.L.negD _ _ 1 q143 (Cash.L.packD _ _ q151)) :);
       (Cash.L.botD _ q152 :)
     have q154 := fun (q136 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) 6) => have q141 := (fun (q138 : 0 < q8) => have q139 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q8)
       (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q138 :); have q140 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q139) q136 :); (Cash.L.botD _ q140 :) :);
       (Or.elim (And.left q137) q141 q153 :)
     have q156 := fun (q134 : Cash.L.D q95 6) => Cash.L.Product.conflict _ _ _ q135 _ _ _ (Cash.L.refute _ _ q112) (Cash.L.refute _ _ q154) q134 rfl
     have q157 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q133 (Cash.L.negD _ _ _ q65 (Cash.L.refute _ _ q156))
     let q158 := Cash.Proof.leaf ⟨4, 0, 0⟩ q93
     have q159 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q53
     have q160 := @Cash.Proof.left1 ℝ _ q158 (Cash.Proof.leaf ⟨4, 0, 0⟩ q52) (Cash.Proof.leaf ⟨0, 4, 0⟩ q52) Cash.Proof.z q158 q53 (@Cash.Proof.azr ℝ q7 q158)
     let q161 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ q52)) 1 Cash.Proof.eps
     have q162 := @Cash.Proof.cLeaf ℝ q7 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q163 := Cash.Proof.pre (Cash.L.Lg q158) 1 Cash.Proof.eps
     have q164 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q163)
     have q165 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q166 := Cash.Proof.mulL _ _ _ _ _ _ q96 q165 (@Cash.Proof.aj ℝ _ q158 _)
     have q168 := @Cash.Proof.cLeaf ℝ q7 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q169 := @Cash.Proof.cLeaf ℝ q7 q163 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q170 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q161) (Cash.Proof.leaf ⟨0, 1, 0⟩ q163) (Cash.Proof.leaf ⟨0, 1, 0⟩ q161) (Cash.Proof.leaf ⟨1, 0, 0⟩ q163) Cash.Proof.z Cash.Proof.z Cash.Proof.z q168 q169
       (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q171 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q161) (Cash.Proof.leaf ⟨0, 1, 0⟩ q163))
     have q173 := fun (q92 : Cash.L.D (Cash.Proof.node q94 q95) 6) => have q167 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q166 q92 :);
       (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q158) q159 q160 (Cash.Proof.left0 _ _ _ _ _ q162 q164) _ _ _ 7 q132 q157 q167 (Cash.L.negD _ _ _ q170 q171) (@Eq.refl Bool true) :)
     have q175 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)
     have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q177 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (eps p)) q148 (@Cash.Proof.azr ℝ q7 q54)
     have q178 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q177 (And.left (@eps_pos _ _ qi2 p))
     have q179 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q176 (Cash.L.packD _ _ q178)
     have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
     have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) rfl
     have q182 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨4, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q183 := @Cash.Proof.aj ℝ q7 q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ q13)
     have q184 := @Cash.Proof.aj ℝ q7 q42 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ q13))
     have q185 := Cash.Proof.mulL _ _ _ _ _ _ q180 (Cash.Proof.mulL _ _ _ _ _ _ q181 q182 q183) q184
     let q187 := Cash.Proof.node q42 q41
     have q188 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q189 := @Cash.Proof.left1 ℝ _ q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ q13) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) Cash.Proof.z q41 q188 (@Cash.Proof.azr ℝ q7 q41)
     have q190 := @Cash.Proof.left1 ℝ _ q42 (Cash.Proof.node q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ q13)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) q41 q187 q189 (@Cash.Proof.aj ℝ q7 q42 q41)
     let q191 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q13)) 1 Cash.Proof.eps
     have q192 := @Cash.Proof.cLeaf ℝ q7 q191 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q193 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q187) 1 Cash.Proof.eps)
     have q194 := Cash.Proof.left1 _ _ _ _ _ q192 (@Cash.Proof.azr ℝ q7 q193)
     have q195 := Cash.Proof.mulL _ _ _ _ _ _ q180 q181 (@Cash.Proof.aj ℝ q7 q42 q41)
     have q197 := @Cash.L.topD ℝ q7 (Cash.Proof.node q193 (Cash.Proof.leaf ⟨0, 1, 0⟩ q191))
     have q200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q37) rfl
     have q201 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q39) rfl
     have q202 := Cash.Proof.mulL _ _ _ _ _ _ q200 q201 (@Cash.Proof.ajs ℝ q7 q18 q21)
     have q208 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q7) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q209 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q208 (@Cash.Proof.azr ℝ q7 q83)
     have q218 := @Cash.Proof.cLeaf ℝ q7 q71 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q219 := Cash.Proof.preL q5 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q10)
     have q220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q219 rfl
     have q221 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) (@Cash.Proof.normAtom ℝ q7 q9) q220
     have q222 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q72
     have q223 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (Cash.Proof.normNeg _ _ _ q221 q218) q222
     have q229 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q71) rfl
     have q231 := Cash.Proof.mulL _ _ _ _ _ _ q229 q230 (@Cash.Proof.aj ℝ _ _ _)
     let q234 := Cash.Proof.pre (eps p) 1 q76
     let q235 : ℝ := Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps
     let q236 := Cash.Proof.pre (eps p) 1 q235
     let q237 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q234) (Cash.Proof.leaf ⟨0, 1, 0⟩ q236)
     have q238 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q235)
     have q239 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q238 rfl
     have q240 := Cash.Proof.preL (eps p) _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q76)
     have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q240 rfl
     have q242 := Cash.Proof.mulR _ _ _ _ _ _ q239 q241 (@Cash.Proof.ajs ℝ _ _ _)
     have q243 := @Cash.Proof.cLeaf ℝ q7 q235 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q244 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast p.t.m)) q243
     have q245 := @Cash.Proof.ajs ℝ q7 q83 (Cash.Proof.leaf ⟨0, 1, 0⟩ q235)
     have q246 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q244 q245
     have q247 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q246 (Lm p.t)
     have q248 := @Cash.Proof.cLeaf ℝ q7 q235 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q249 := Cash.Proof.both _ _ _ _ _ _ _ q248 q77 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q251 := fun (q233 : Cash.L.D q237 2) => Cash.L.Product.conflict _ _ _ q242 1 6 1 (Cash.L.packD _ _ q178) (Cash.L.negD _ _ 5 q249 (Cash.L.packD _ _ q247)) (@Cash.L.negD ℝ _ q237 _ 2 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
       (@Cash.Proof.cLeaf ℝ _ q234 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q236 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q233) rfl
     have q252 := @Cash.L.unpackD ℝ q7 q237 Cash.Proof.Kind.ge (Cash.L.refute _ _ q251)
     have q253 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q234) rfl
     have q254 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q236) rfl
     have q255 := Cash.Proof.mulL _ _ _ _ _ _ q253 q254 (@Cash.Proof.aj ℝ _ _ _)
     have q256 := Cash.Proof.hmul _ _ _ _ _ q252 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q255
     let q259 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q15 1 q71)
     let q260 := Cash.Proof.leaf ⟨1, 0, 0⟩ q259
     let q261 := Cash.Proof.pre q9 1 q235
     let q262 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q8 1 q261)
     let q263 := Cash.Proof.leaf ⟨0, 1, 0⟩ q262
     let q264 := Cash.Proof.leaf ⟨0, 1, 1⟩ q234
     let q265 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q8 1 q71)
     let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ q265
     let q267 := Cash.Proof.leaf ⟨1, 0, 1⟩ q236
     let q268 := Cash.Proof.node q266 q267
     let q269 := Cash.Proof.pre (HR.rad K) 1 (Cash.Proof.pre q15 1 q261)
     let q270 := Cash.Proof.leaf ⟨0, 1, 0⟩ q269
     let q271 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node q260 q263) q264) (Cash.Proof.node q268 q270)
     have q272 := Cash.Proof.preL q9 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q235)
     have q273 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (Cash.Proof.preL q8 _ _ _ 1 q272)
     have q274 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q273 (@Eq.refl Bool true)
     have q275 := Cash.Proof.preR q5 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q10)
     have q276 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (Cash.Proof.preL q8 _ _ _ 1 q275)
     have q277 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q276 rfl
     have q278 := Cash.Proof.mulR _ _ _ _ _ _ q274 q277 (@Cash.Proof.aj ℝ _ _ _)
     have q279 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (Cash.Proof.preL q15 _ _ _ 1 q272)
     have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q279 (@Eq.refl Bool true)
     have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) q238 rfl
     have q282 := Cash.Proof.mulL _ _ _ _ _ _ q280 q281 (@Cash.Proof.ajs ℝ _ _ _)
     have q283 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (Cash.Proof.preL q15 _ _ _ 1 q275)
     have q284 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q283 (@Eq.refl Bool true)
     have q285 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q240 rfl
     have q286 := Cash.Proof.mulL _ _ _ _ _ _ q284 q285 (@Cash.Proof.aj ℝ _ _ _)
     have q287 := Cash.Proof.mulR _ _ _ _ _ _ q282 q286 (@Cash.Proof.ajs ℝ _ _ _)
     have q288 := Cash.Proof.mulL _ _ _ _ _ _ q278 q287 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     have q289 := @Cash.Proof.cLeaf ℝ q7 q234 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q290 := @Cash.Proof.cLeaf ℝ q7 q259 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q291 := @Cash.Proof.cLeaf ℝ q7 q262 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q292 := Cash.Proof.both _ _ _ _ _ _ _ q290 q291 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q293 := Cash.Proof.both _ _ _ _ _ _ _ q292 q289 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q294 := @Cash.Proof.cLeaf ℝ q7 q269 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q295 := @Cash.Proof.cLeaf ℝ q7 q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q296 := @Cash.Proof.cLeaf ℝ q7 q236 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q297 := Cash.Proof.both _ _ _ _ _ _ _ q295 q296 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q298 := Cash.Proof.both _ _ _ _ _ _ _ q297 q294 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q299 := Cash.Proof.both _ _ _ _ _ _ _ q293 q298 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q303 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
     have q304 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 q3 q4) q35) q303
     have q305 := @Cash.Proof.ajs ℝ q7 q54 (Cash.Proof.leaf ⟨0, 4, 0⟩ q93)
     have q306 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (eps p)) q304 q305
     have q307 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q306 big
     have q308 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q309 := Cash.Proof.both _ _ _ _ _ _ _ q308 q59 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q310 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
     let q311 := Cash.Proof.leaf ⟨0, 1, 3⟩ q13
     have q312 := Cash.Proof.mulL _ _ _ _ _ _ q310 q62 (@Cash.Proof.aj ℝ q7 q94 q311)
     have q313 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 3⟩) rfl) q312 (Cash.L.negD _ _ 5 q309 (Cash.L.packD _ _ q307))
     have q314 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q315 := Cash.Proof.both _ _ _ _ _ _ _ q314 q66 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q316 := Cash.Proof.leaf ⟨0, 1, 0⟩ q93
     have q317 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node q316 q68) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q315 q313)
     let q318 := Cash.Proof.node q263 q316
     have q319 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q263 q316) (@Cash.Proof.aj ℝ q7 q260 q318)
     let q320 := Cash.Proof.node q260 q318
     have q321 := Cash.Proof.left0 _ _ _ _ _ q319 (@Cash.Proof.aj ℝ q7 q320 q264)
     let q322 := Cash.Proof.node q270 q68
     have q323 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q270 q68) (@Cash.Proof.aj ℝ q7 q268 q322)
     let q324 := Cash.Proof.node q320 q264
     have q325 := @Cash.Proof.aj ℝ q7 q324 (Cash.Proof.node q268 q322)
     let q328 := Cash.Proof.leaf ⟨1, 0, 0⟩ q236
     let q329 := Cash.Proof.node q328 (Cash.Proof.leaf ⟨0, 1, 0⟩ q13)
     have q330 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast p.t.m)) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q7) q104) (@Cash.Proof.ajs ℝ _ _ _))
       (And.left (mL p.t))
     have q331 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q101 q243 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q330)
     have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q333 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q238 rfl
     have q334 := Cash.Proof.mulR _ _ _ _ _ _ q332 q333 (@Cash.Proof.ajs ℝ _ q54 _)
     have q335 := @Cash.Proof.cLeaf ℝ q7 q236 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q336 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q337 := Cash.Proof.both _ _ _ _ _ _ _ q335 q336 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q339 := fun (q327 : Cash.L.D q329 2) => Cash.L.Product.conflict _ _ _ q334 1 6 1 (Cash.L.packD _ _ q178) q331 (Cash.L.negD _ _ _ q337 q327) (@Eq.refl Bool true)
     have q340 := @Cash.L.unpackD ℝ q7 q329 Cash.Proof.Kind.ge (Cash.L.refute _ _ q339)
     have q341 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q236) rfl
     have q342 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q343 := Cash.Proof.mulL _ _ _ _ _ _ q341 q342 (@Cash.Proof.aj ℝ q7 q267 q19)
     have q344 := Cash.Proof.hmul _ _ _ _ _ q340 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q343
     have q345 := @Cash.Proof.aLeaf ℝ q7 q236 (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) rfl
     let q346 := Cash.Proof.node q266 q328
     have q347 := @Cash.Proof.left1 ℝ _ q266 q267 q267 q328 q346 q345 (@Cash.Proof.aj ℝ q7 q266 q328)
     have q348 := @Cash.Proof.aLeaf ℝ q7 q13 (⟨1, 0, 3⟩) (⟨0, 1, 1⟩) (⟨0, 1, 3⟩) rfl
     let q349 := Cash.Proof.node q270 q311
     have q350 := @Cash.Proof.left1 ℝ _ q270 q68 q19 q311 q349 q348 (@Cash.Proof.aj ℝ q7 q270 q311)
     have q351 := Cash.Proof.both _ _ _ _ _ _ _ q347 q350 (@Cash.Proof.aj ℝ q7 q346 q349)
     have q352 := @Cash.Proof.aj ℝ q7 q324 (Cash.Proof.node q346 q349)
     let q355 := Cash.Proof.leaf ⟨1, 0, 0⟩ q262
     let q356 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
     let q357 := Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     let q358 := Cash.Proof.leaf ⟨0, 1, 1⟩ q236
     let q359 := Cash.Proof.leaf ⟨1, 0, 1⟩ q13
     let q360 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q269) q359
     let q361 := Cash.Proof.node (Cash.Proof.node q355 q356) (Cash.Proof.node (Cash.Proof.node q357 q358) q360)
     have q362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
     have q363 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q273 rfl
     have q364 := Cash.Proof.mulR _ _ _ _ _ _ q362 q363 (@Cash.Proof.ajs ℝ q7 q21 q263)
     have q365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q16) rfl
     have q366 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q279 rfl
     have q367 := Cash.Proof.mulR _ _ _ _ _ _ q365 q366 (@Cash.Proof.aj ℝ q7 q18 q270)
     have q368 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q7 q13) rfl
     have q369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) q238 rfl
     have q370 := Cash.Proof.mulR _ _ _ _ _ _ q368 q369 (@Cash.Proof.ajs ℝ q7 q19 q267)
     let q371 := Cash.Proof.node q18 q267
     let q372 := Cash.Proof.node q270 q19
     have q373 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q18 q267) (@Cash.Proof.aj ℝ q7 q270 q19) (@Cash.Proof.aj ℝ q7 q371 q372)
     have q374 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q263 q21) (Cash.Proof.node q371 q372)
     have q375 := Cash.Proof.mulL _ _ _ _ _ _ q364 (Cash.Proof.mulL _ _ _ _ _ _ q367 q370 q373) q374
     have q376 := @Cash.Proof.cLeaf ℝ q7 q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q377 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q378 := Cash.Proof.both _ _ _ _ _ _ _ q376 q377 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q379 := @Cash.Proof.cLeaf ℝ q7 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q380 := @Cash.Proof.cLeaf ℝ q7 q236 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q381 := Cash.Proof.both _ _ _ _ _ _ _ q379 q380 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q382 := @Cash.Proof.cLeaf ℝ q7 q269 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q383 := @Cash.Proof.cLeaf ℝ q7 q13 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q384 := Cash.Proof.both _ _ _ _ _ _ _ q382 q383 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q385 := Cash.Proof.both _ _ _ _ _ _ _ q381 q384 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q386 := Cash.Proof.both _ _ _ _ _ _ _ q378 q385 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     let q391 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨2, 0, 0⟩ q259)) (Cash.Proof.node q72 (Cash.Proof.leaf ⟨0, 2, 0⟩ q93))) (Cash.Proof.node (Cash.Proof.leaf
       ⟨2, 0, 0⟩ q265) (Cash.Proof.leaf ⟨0, 2, 0⟩ q52))
     have q392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q393 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsL ℝ q7 q71) rfl
     have q394 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
     have q395 := Cash.Proof.preL q15 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q71)
     have q396 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q395) (@Eq.refl Bool true)
     have q397 := Cash.Proof.mulR _ _ _ _ _ _ q394 q396 (@Cash.Proof.ajs ℝ _ _ _)
     have q398 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q392 q393 q222) q397 (@Cash.Proof.both ℝ _ _ q72 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ q72 _) (@Cash.Proof.aj ℝ _ _ _))
     have q399 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q400 := Cash.Proof.preL q8 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q71)
     have q401 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (HR.rad K) _ _ _ 1 q400) (@Eq.refl Bool true)
     have q402 := Cash.Proof.mulR _ _ _ _ _ _ q399 q401 (@Cash.Proof.ajs ℝ _ _ _)
     have q403 := Cash.Proof.mulL _ _ _ _ _ _ q398 q402 (@Cash.Proof.aj ℝ _ _ _)
     have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
     have q408 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q259) rfl
     have q409 := Cash.Proof.mulL _ _ _ _ _ _ q407 q408 (@Cash.Proof.aj ℝ _ _ _)
     have q410 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q71) rfl
     have q411 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q93) rfl
     have q412 := Cash.Proof.mulL _ _ _ _ _ _ q410 q411 (@Cash.Proof.aj ℝ _ _ q94)
     let q413 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q259)
     let q414 := Cash.Proof.leaf ⟨1, 0, 1⟩ q71
     let q415 := Cash.Proof.node q414 q94
     have q416 := Cash.Proof.mulL _ _ _ _ _ _ q409 q412 (@Cash.Proof.aj ℝ q7 q413 q415)
     have q417 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q265) rfl
     have q418 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q52) rfl
     have q419 := Cash.Proof.mulL _ _ _ _ _ _ q417 q418 (@Cash.Proof.aj ℝ _ _ q95)
     let q420 := Cash.Proof.leaf ⟨0, 1, 0⟩ q265
     have q421 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q413 q415) (Cash.Proof.node q420 q95)
     let q423 := Cash.Proof.node q355 q414
     have q424 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q355 q414) (@Cash.Proof.aj ℝ q7 q423 q94)
     let q425 := Cash.Proof.node q423 q94
     have q426 := Cash.Proof.right1 _ _ _ _ _ q424 (@Cash.Proof.aj ℝ q7 q413 q425)
     have q427 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q413 q425) q356
     let q428 := Cash.Proof.node q357 q95
     have q429 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q357 q95) (@Cash.Proof.aj ℝ q7 q428 q358)
     let q430 := Cash.Proof.node q428 q358
     have q431 := Cash.Proof.right1 _ _ _ _ _ q429 (@Cash.Proof.aj ℝ q7 q420 q430)
     have q432 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node q420 q430) q360
     have q433 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q426 q427) (Cash.Proof.left0 _ _ _ _ _ q431 q432) (@Cash.Proof.aj ℝ _ _ _)
     have q434 := @Cash.Proof.right0 ℝ _ q355 q414 q263 Cash.Proof.z q414 q291 (@Cash.Proof.azl ℝ q7 q414)
     have q435 := @Cash.Proof.cLeaf ℝ q7 q93 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q436 := @Cash.Proof.both ℝ _ q263 q316 q423 q94 q414 Cash.Proof.z q414 q434 q435 (@Cash.Proof.azr ℝ q7 q414)
     have q437 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q414
     have q438 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps)
     have q439 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q290 q438) q436 q437
     have q440 := @Cash.Proof.aj ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 1⟩ Cash.Proof.eps) q414) (Cash.Proof.node q356 q264)
     have q441 := Cash.Proof.both _ _ _ _ _ _ _ q439 (@Cash.Proof.ajs ℝ q7 q264 q356) q440
     have q442 := @Cash.Proof.aLeaf ℝ q7 q236 (⟨1, 0, 0⟩) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     let q443 := Cash.Proof.node q428 q267
     have q444 := @Cash.Proof.right1 ℝ _ q428 q358 q328 q267 q443 q442 (@Cash.Proof.aj ℝ q7 q428 q267)
     have q445 := Cash.Proof.both _ _ _ _ _ _ _ q295 q444 (@Cash.Proof.azl ℝ q7 q443)
     have q446 := @Cash.Proof.aLeaf ℝ q7 q13 (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) (⟨1, 0, 3⟩) rfl
     have q447 := Cash.Proof.both _ _ _ _ _ _ _ q294 q446 (@Cash.Proof.azl ℝ q7 q68)
     have q448 := Cash.Proof.both _ _ _ _ _ _ _ q445 q447 (@Cash.Proof.aj ℝ q7 q443 q68)
     have q449 := Cash.Proof.both _ _ _ _ _ _ _ q441 q448 (@Cash.Proof.aj ℝ _ _ _)
     have q451 := @Cash.Proof.aLeaf ℝ q7 q13 (⟨1, 0, 3⟩) (⟨1, 0, 3⟩) (⟨1, 0, 1⟩) rfl
     have q452 := @Cash.Proof.cLeaf ℝ q7 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q453 := @Cash.Proof.right1 ℝ _ q357 q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ q52) Cash.Proof.z q357 q452 (@Cash.Proof.azr ℝ q7 q357)
     have q454 := Cash.Proof.both _ _ _ _ _ _ _ q453 q380 (@Cash.Proof.azr ℝ q7 q357)
     have q455 := Cash.Proof.both _ _ _ _ _ _ _ q454 q451 (@Cash.Proof.aj ℝ q7 q357 q359)
     have q456 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q457 := @Cash.Proof.cLeaf ℝ q7 q71 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
     have q458 := Cash.Proof.both _ _ _ _ _ _ _ q456 q457 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
     have q459 := @Cash.Proof.cLeaf ℝ q7 q234 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q460 := @Cash.Proof.right1 ℝ _ q356 q264 (Cash.Proof.leaf ⟨1, 0, 1⟩ q234) Cash.Proof.z q356 q459 (@Cash.Proof.azr ℝ q7 q356)
     have q461 := Cash.Proof.both _ _ _ _ _ _ _ q458 q460 (@Cash.Proof.azl ℝ q7 q356)
     have q462 := @Cash.Proof.aj ℝ q7 q356 (Cash.Proof.node q357 q359)
     have q465 := fun (q1 : ¬(q3 / rexp v + q3 / q4) / q5 ≤ 2 * eps p) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q48 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q50 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7
       (⟨1, 0, 3⟩) rfl) q23 (Cash.L.packD _ _ q49) :); have q51 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q21 q22) Cash.Proof.Kind.gt q50 :); have q186 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q185 q50 :);
       have q199 := (fun (q174 : Cash.L.D (Cash.Proof.node q21 q18) 6) => have q196 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨4, 0, 0⟩) rfl) q195 q174 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q187) q175 q190 q194 _ _ _ _ q196 q179 q186 q197 (@Eq.refl Bool true) :) :); have q204 := (fun (q91 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q10) 6) => Cash.L.Product.conflict _ _ _ q202 _ _ _
       (Cash.L.refute _ _ q173) q91 (Cash.L.refute _ _ q199) (@Eq.refl Bool true) :); have q206 := (fun (q85 : q9 ≤ 0) => have q90 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q89 q85 :); have q205 := (Cash.L.intersect _ 5 2
       (Cash.L.packD _ _ q90) (Cash.L.negD _ _ _ q86 (Cash.L.refute _ _ q204)) :); (Cash.L.botD _ q205 :) :); have q213 := (fun (q82 : Cash.L.D q83 6) => have q212 := (fun (q207 : 0 < q5) =>
       have q210 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q209 q207 :); have q211 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q210) q82 :); (Cash.L.botD _ q211 :) :); (Or.elim q84 q206 q212 :) :);
       have q214 := (@Cash.L.weaken ℝ _ q83 1 3 rfl (Cash.L.refute _ _ q213) :); have q216 := (fun (q75 : q5 = 0) => have q81 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q80 q75 :); have q215 := (Cash.L.intersect _ 4 3
       (Cash.L.packD _ _ q81) (Cash.L.negD _ _ _ q77 q214) :); (Cash.L.botD _ q215 :) :); have q227 := (fun (q70 : Cash.L.D q73 3) => have q226 := (fun (q217 : q5 * q9 = 1) =>
       have q224 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q223 q217 :); have q225 := (Cash.L.intersect _ 4 _ (Cash.L.packD _ _ q224) q70 :); (Cash.L.botD _ q225 :) :); (Or.elim (And.right (And.right q74)) q216 q226 :) :);
       have q228 := (@Cash.L.unpackD ℝ q7 q73 Cash.Proof.Kind.eq (Cash.L.refute _ _ q227) :); have q232 := (Cash.Proof.hadd _ _ _ _ _ q69 (Cash.Proof.heqMul _ _ _ q228 q231) (@Cash.Proof.ajs ℝ _ _ _) :);
       have q257 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q232 q256 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ q68 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q68))
       (@Cash.Proof.aj ℝ _ _ _)) :); have q301 := (fun (q258 : Cash.L.D q271 2) => Cash.L.Product.conflict _ _ _ q288 _ 6 1 q50 (Cash.L.negD _ _ 5 q249 (Cash.L.packD _ _ q247)) (Cash.L.negD _ _ _ q299 q258) rfl :);
       have q302 := (@Cash.L.unpackD ℝ q7 q271 Cash.Proof.Kind.ge (Cash.L.refute _ _ q301) :); have q326 := (Cash.Proof.hadd _ _ _ _ _ q302 q317 (Cash.Proof.both _ _ _ _ _ _ _ q321 q323 q325) :);
       have q353 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q326 q344 (Cash.Proof.left1 _ _ _ _ _ q351 q352) :); have q388 := (fun (q354 : Cash.L.D q361 2) => Cash.L.Product.conflict _ _ _ q375 _ 6 1 q50 q331
       (Cash.L.negD _ _ _ q386 q354) rfl :); have q389 := (@Cash.L.unpackD ℝ q7 q361 Cash.Proof.Kind.ge (Cash.L.refute _ _ q388) :); have q405 := (fun (q390 : Cash.L.D q391 3) => Cash.L.Product.conflict _ _ _ q403 _ _ _ (@Cash.L.topD ℝ _ _)
       (Cash.L.refute _ _ q227) q390 rfl :); have q406 := (@Cash.L.unpackD ℝ q7 q391 Cash.Proof.Kind.eq (Cash.L.refute _ _ q405) :); have q422 := (Cash.Proof.heqMul _ _ _ q406 (Cash.Proof.mulL _ _ _ _ _ _ q416 q419 q421) :);
       have q450 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q353 (Cash.Proof.hadd _ _ _ _ _ q389 q422 q433) q449 :); have q463 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q257 q450
       (Cash.Proof.both _ _ _ _ _ _ _ q461 q455 q462) :); have q464 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q51 q463 (@Cash.Proof.both ℝ _ q21 q22 q356 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q11 _ _ (@Eq.refl Bool true))
       (@Cash.Proof.both ℝ _ q18 q19 q357 q359 _ _ _ (@Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q13 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) :);
       (Cash.Proof.hfalse q464 :)
     exact Classical.byContradiction q465)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ qi5 qi6 qi7
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := p.v + 2 * Nat.cast p.t.L * eps p
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have q8 := fun (q1 : ¬Wing.gain p.t x (rig s) + (Wing.fuel p.t K q3 - Wing.eu p.t K N * H) + (4 * HR.rad K / rexp q3 + 4 * HR.rad K / rexp (p.v - p.g)) / Nat.cast p.t.L ≤ Wing.gain p.t x (rig s) + 16 * eps p) =>
     have q6 : ((Wing.gain p.t x (rig s) + 16 * eps p) : ℝ) < (Wing.gain p.t x (rig s) + (Wing.fuel p.t K q3 - Wing.eu p.t K N * H) + (4 * HR.rad K / rexp q3 + 4 * HR.rad K / rexp (p.v - p.g)) / Nat.cast p.t.L) := ((not_le.mp q1) :);
     (lt_irrefl _ (by linear_combination fuel + q6 + err + b : (0 : ℝ) < 0) :)
   exact Classical.byContradiction q8)

/-- Perturbative improvement; also clipped packet if needed. -/
theorem advance (r : p.Ready P ι extra)
    (fit : exp w + exp p.outer ≤ exp w')
    (h : LP.Pair) (hh : h ∈ p.t.lot P ι w) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧
    ∃ h' ∈ p.t.lot P ι w',
      h'.x ≤ h.x + p.feeFor Δ + extra ∧
      h'.d = h.d - Δ + (w'-w)/p.t.L ∧
      h'.d ≤ 12*p.eps + (w'-p.v)/p.t.L ∧
      (4 * HR.rad K / exp (p.v - p.g) ≤ p.eps →
        ∃ k ∈ p.t.lot P ι (p.v - p.g),
          k.d ≤ Δ + 16*p.eps ∧
          k.x ≤ h.x + p.t.q * ((w - (p.v-p.g))/p.t.L + k.d - h.d)) := by
  obtain ⟨x,fx,rfl⟩ := hh
  let N := x.I × Fin p.period
  let z := x.spread (Equiv.refl N)
  have cp : x.Copy z.batch := x.copy_spread _
  obtain ⟨s⟩ := trial (N := N) r.available r.works (by simp [N])
  obtain ⟨m⟩ := r.margin
  obtain ⟨H,slim,b⟩ := s.slim r.comfortable
  obtain ⟨j⟩ := Swap.make z.desk z.inj s.rig
  obtain ⟨u,fu,e,c⟩ := Wing.step (fx.copy cp) j (s.bid r.comfortable m)
    s.run.tag s.run.size fit p.eps_pos.1
  refine ⟨_,p.t.gain_nonneg z s.rig,_,⟨u,fu,rfl⟩,?_,?_,?_,?_⟩ <;>
    dsimp only [Wing.pair]
  · apply le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      s.settled r.comfortable m i _ (j.shot i) (j.standby i))).trans c)
    unfold feeFor charge
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ qi5
     have q2 := @instNeZeroNatPeriod _ _ qi4 p
     have q3 := @instNonemptyOfInhabited (Fin (period p)) Fin.instInhabited
     have q4 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qi2 S P K qi3 x) q3
     let q5 := (quote p - Wing.q p.t) * Wing.gain p.t z (Trial.rig s)
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     let q7 := 10 * eps p
     let q8 := spread p * (Wing.gain p.t z (Trial.rig s) + q7)
     have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q11 := And.right (@Wing.copy _ _ qi2 _ _ p.t _ _ qi4 _ _ cp)
     have q15 := fun (q1 : ¬Wing.cost p.t (Batch.On.batch z) + (100 * p.C * eps p + eps p + extra) + q5 + toll p * q7 + q8 + eps p ≤ Wing.cost p.t x + (100 * p.C * eps p + 2 * eps p + q5 + toll p * q7 + q8) + extra) =>
       have q12 : ((Wing.cost p.t (Batch.On.batch z)) : ℝ) ≤ (Wing.cost p.t x) := ((And.right q11) :);
       have q13 : ((Wing.cost p.t x + (100 * p.C * eps p + 2 * eps p + q5 + toll p * q7 + q8) + extra) : ℝ) < (Wing.cost p.t (Batch.On.batch z) + (100 * p.C * eps p + eps p + extra) + q5 + toll p * q7 + q8 + eps p) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination q12 + q13 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q15)
  · rw [Wing.deficit,Wing.deficit,e,(p.t.copy cp).1,
      ←p.t.fuel_sub (K := K)]
    ring
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ qi5
     have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
     have q2 := @congrArg _ Prop _ _ (fun _a => _a ≤ 12 * eps p + (w' - p.v) / Nat.cast p.t.L) (@Wing.deficit.eq_1 _ _ qi2 S P p.t _ _ qi4 w' u)
     have q3 := @congrArg _ Prop _ _ (fun _a => Wing.fuel p.t K w' - _a ≤ 12 * eps p + (w' - p.v) / Nat.cast p.t.L) e
     have q4 := @instNeZeroNatPeriod _ _ qi4 p
     have q5 := @instNonemptyOfInhabited (Fin (period p)) Fin.instInhabited
     have q6 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qi2 S P K qi3 x) q5
     have q7 := @congrArg _ Prop _ _ (fun _a => Wing.fuel p.t K w' - (Wing.e p.t (Batch.On.batch z) + Wing.gain p.t z (Trial.rig s)) ≤ 12 * eps p + _a) (Eq.symm (@Wing.fuel_sub p.t _ _ qi4 w' p.v))
     have q9 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have q11 := @Cash.Proof.normAtom ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.eu p.t K N)
     have q12 := @Cash.Proof.normZero ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing })
     have q13 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.z ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))
     have q14 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q12 q13
     have q15 := @Cash.Proof.azr ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨1, 0, 0⟩) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.eu p.t K N) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
     have q16 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q11 q14 q15
     have q17 := @Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q16 (@Wing.eu_pos p.t _ _ qi4 _ _ q6)
     have q18 := @Cash.L.packD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ q17
     have q19 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.eu p.t K N) (nat_lit 1)
       (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q20 := @Cash.Proof.cLeaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.pre ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.eu p.t K N) (nat_lit 1)
       (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q21 := @Cash.Proof.normNeg _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ q11 q20
     have q22 := @Cash.Proof.azl ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (@Cash.Proof.leaf ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (⟨0, 1, 0⟩) (@Cash.Proof.pre ℝ
       ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.eu p.t K N) (nat_lit 1) (@Cash.Proof.eps ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }))))
     have q23 := @Cash.Proof.normSub _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ _ _ _ q12 q21 q22
     have q29 := fun (q10 : ¬0 ≤ Wing.eu p.t K N) => have q24 := (@Cash.Proof.certify _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) Cash.Proof.Kind.gt _ _ _ q23 (Cash.Proof.negLE _ _ _ q10) :);
       have q25 := (@Cash.L.packD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ q24 :); have q26 := (@Cash.L.negD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ _ 1 q19 q25 :);
       have q27 := (@Cash.L.intersect _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ 1 2 q18 q26 :); (@Cash.L.botD _ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) _ q27 :)
     have q30 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q9 (@Rig.income _ _ qi2 _ _ _ _ _ _ _ qi5 _ _ _ slim) (Classical.byContradiction q29)
     have q31 := @Wing.gain_lower _ _ qi2 _ _ _ _ qi4 _ p.I (N → 𝓞 K) _ q6 qi5 p.t z (Trial.rig s)
     have q35 := fun (q8 : ¬Wing.fuel p.t K w' - (Wing.e p.t (Batch.On.batch z) + Wing.gain p.t z (Trial.rig s)) ≤ 12 * eps p + (Wing.fuel p.t K w' - Wing.fuel p.t K p.v)) =>
       have q32 : ((Wing.eu p.t K N * H) : ℝ) ≤ (Wing.e p.t (Batch.On.batch z) + Wing.gain p.t z (Trial.rig s)) := ((LE.le.trans q30 q31) :);
       have q33 : ((12 * eps p + (Wing.fuel p.t K w' - Wing.fuel p.t K p.v)) : ℝ) < (Wing.fuel p.t K w' - (Wing.e p.t (Batch.On.batch z) + Wing.gain p.t z (Trial.rig s))) := ((not_le.mp q8) :);
       (lt_irrefl _ (by linear_combination b + q32 + q33 : (0 : ℝ) < 0) :)
     have q36 := Eq.mpr (id q3) (Eq.mpr (id q7) (Classical.byContradiction q35))
     exact Eq.mpr (id q2) q36)
  · intro big
    obtain ⟨y,f,q,d⟩ := s.clipped (fx.copy cp) slim b big
    refine ⟨_,⟨y,f,rfl⟩,d,?_⟩
    dsimp only [Wing.pair,Wing.deficit,Wing.cost]
    rw [←p.t.fuel_sub (K := K)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 _ _ _
     let qq2 := Wing.fuel p.t K (p.v - p.g)
     have qq3 := And.right (@Wing.copy _ _ qqi2 _ _ p.t _ _ qqi4 _ _ cp)
     have qq4 := @instNeZeroNatPeriod _ _ qqi4 p
     have qq5 := @instNonemptyOfInhabited (Fin (period p)) Fin.instInhabited
     have qq6 := @instNonemptyProd _ _ (@Batch.lanes_ne _ _ qqi2 S P K qqi3 x) qq5
     have qq10 := fun (qq1 : ¬Wing.h p.t y - Wing.q p.t * Wing.e p.t y ≤ Wing.h p.t x - Wing.q p.t * Wing.e p.t x + Wing.q p.t * (Wing.fuel p.t K w - qq2 + (qq2 - Wing.e p.t y) - (Wing.fuel p.t K w - Wing.e p.t x))) =>
       have qq7 : ((Wing.h p.t (Batch.On.batch z)) : ℝ) ≤ (Wing.h p.t x) := ((And.left qq3) :);
       have qq8 : ((Wing.h p.t x - Wing.q p.t * Wing.e p.t x + Wing.q p.t * (Wing.fuel p.t K w - qq2 + (qq2 - Wing.e p.t y) - (Wing.fuel p.t K w - Wing.e p.t x))) : ℝ) < (Wing.h p.t y - Wing.q p.t * Wing.e p.t y) := ((not_le.mp qq1) :);
       (lt_irrefl _ (by linear_combination q + qq7 + qq8 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq10)

end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
