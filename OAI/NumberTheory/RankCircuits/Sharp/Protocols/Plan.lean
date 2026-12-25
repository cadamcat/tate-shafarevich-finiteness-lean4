-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Floor
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Flight
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.BandCost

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

open Encoder

/-- Geometry for perturbation design. -/
structure Plan (K : Type) [Field K] [NumberField K] extends Design K where
  t : Wing
  C : ℝ
  D : ℝ
  B : ℝ
  g : ℝ
  soft : Bool
  abs : 1 ≤ C
  field : 1 ≤ D
  bound : 1 ≤ B
  large : C ≤ g
  good : toDesign.Good soft t.m t.L t.a t.b g C D B
  roomy : ∀ i, B ≤ toDesign.w i


namespace Plan

variable (p : Plan K)

abbrev d := p.toDesign

/-- Energy multiplier per lane. -/
def u := 1 / (dimℚ K * p.t.L)

/-- Height multiplier per lane. -/
def h := p.t.a / p.t.L

def θ := 2 * p.fee
def price (i) := p.t.a * (p.band i).mu

def eps := exp (-p.g)

def size := log (Nat.card p.M)
def error (i) := ∑ σ, exp (-p.prec i σ)
def ideal (i) := HR.vol K (p.w i) - (p.band i).ell

/-- Designed noise entropy cap, per lane. -/
def shelf (i) := p.ideal i + 4 * p.error i

/-- Designed noise entropy cap in working units. -/
def limit (i) := p.u * p.shelf i

/-- Reference cost, one sensor, in working units. -/
def refCost (i) := p.h * (p.band i).target K


theorem eps_pos : 0 < p.eps ∧ p.eps ≤ 1 := by unfold eps; constructor <;> (first
                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1 qi2
                                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                              have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-p.g)))
                                                                              have q4 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-p.g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q5 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-p.g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (-p.g))) q5
                                                                              have q7 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-p.g)) 1 Cash.Proof.eps))
                                                                              have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q6 q7
                                                                              have q11 := fun (q1 : ¬0 < rexp (-p.g)) => have q9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                have q10 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q3) (Cash.L.negD _ _ 5 q4 (Cash.L.packD _ _ q9)) :); (Cash.L.botD _ q10 :)
                                                                              exact Classical.byContradiction q11)
                                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1 qi2
                                                                              let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                              let q3 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C 1 Cash.Proof.eps)
                                                                              let q4 := Cash.Proof.pre p.g 1 Cash.Proof.eps
                                                                              have q5 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                              have q6 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q7 := Cash.Proof.left0 _ _ _ _ _ q6 (@Cash.Proof.azl ℝ q2 q3)
                                                                              have q9 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q10 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q2 q3)
                                                                              have q11 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl)
                                                                              have q12 := @Cash.Proof.cLeaf ℝ q2 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q13 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q14 := Cash.Proof.both _ _ _ _ _ _ _ q12 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q15 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.C 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q16 := Cash.Proof.both _ _ _ _ _ _ _ q9 q15 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                                (@Cash.Proof.normOne ℝ _) q12) (@Cash.Proof.ajs ℝ _ q3 _)) (@abs _ _ qi2 p)
                                                                              have q18 := Cash.L.negD _ _ 6 q14 (Cash.L.negD _ _ 5 q16 (Cash.L.packD _ _ q17))
                                                                              have q20 := fun (q8 : Cash.L.D q3 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q3)
                                                                                (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) q10 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q8 q11 q18 (@Cash.L.topD ℝ _ _) rfl
                                                                              have q22 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp (-p.g))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q25 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-p.g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q26 := Cash.Proof.both _ _ _ _ _ _ _ q9 q25 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q27 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (-p.g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q28 := Cash.Proof.both _ _ _ _ _ _ _ q12 q27 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q32 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 p.g) q32
                                                                              have q34 := Cash.Proof.normSub _ _ _ _ _ q33 (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) q22) (@Cash.Proof.aj ℝ _ _ _)
                                                                              have q35 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q34 (And.right (Cash.L.Rules.exp (-p.g)))
                                                                              have q36 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp (-p.g))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q37 := Cash.Proof.both _ _ _ _ _ _ _ q6 q36 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q38 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ _ _ _) q22
                                                                              have q39 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                              have q40 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-p.g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                                                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q41 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) 1 Cash.Proof.eps))
                                                                              have q42 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-p.g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                                                                (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                              have q43 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                              have q44 := Cash.Proof.both _ _ _ _ _ _ _ q42 q43 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q45 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp
                                                                                (-p.g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) 1 Cash.Proof.eps)))
                                                                              have q48 := Cash.Proof.both _ _ _ _ _ _ _ q32 q13 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                              have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.g) (@Cash.Proof.normNeg ℝ _ _ q3 _
                                                                                (@Cash.Proof.normAtom ℝ _ _) q15) (@Cash.Proof.aj ℝ _ _ _)) (@large _ _ qi2 p)
                                                                              have q50 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q3) 1 Cash.Proof.eps))
                                                                              have q51 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                                (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)) 1 Cash.Proof.eps)))
                                                                              have q53 := fun (q1 : ¬rexp (-p.g) ≤ 1) => have q24 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _
                                                                                (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q12) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :);
                                                                                have q29 := (Cash.L.negD _ _ 2 q28 (Cash.L.negD _ _ 1 q26 (Cash.L.packD _ _ q24)) :); have q31 := (fun (q23 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                (Cash.Proof.pre (log (rexp (-p.g))) 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _)
                                                                                (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q2 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q9 (@Cash.Proof.azl ℝ _ _))
                                                                                (@Cash.Proof.azr ℝ _ _) _ 1 1 _ (@Cash.L.topD ℝ _ _) q11 q29 q23 rfl :); have q47 := (fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q4) 5) =>
                                                                                Cash.L.OrderBox.conflict _ _ _ _ _ _ q5 q38 (Cash.Proof.left1 _ _ _ _ _ q22 q39) (Cash.Proof.left0 _ _ _ _ _ q40 q41) _ 2 4 7 q21 (Cash.L.negD _ _ _ q22
                                                                                (Cash.L.refute _ _ q31)) (Cash.L.negD _ _ 4 q37 (Cash.L.packD _ _ q35)) (Cash.L.negD _ _ _ q44 q45) (@Eq.refl Bool true) :);
                                                                                (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw q3) q5 q7 (Cash.Proof.left1 _ _ _ _ _ q43 q50) _ _ 6 _ (Cash.L.refute _ _ q20)
                                                                                   (Cash.L.refute _ _ q47) (Cash.L.negD _ _ 5 q48 (Cash.L.packD _ _ q49)) q51 (@Eq.refl Bool true) :)
                                                                              exact Classical.byContradiction q53))
theorem θ_pos : 0 < p.θ := by unfold θ; (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q3 := @Design.Good.fee_pos _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p)
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) q3
                                         let q6 := Cash.Proof.pre p.fee 1 Cash.Proof.eps
                                         have q7 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                         have q8 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                         have q9 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ _ _ _ _ (@Cash.Proof.normNat ℝ _ 2) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.mLeaf ℝ _ _ q6 q6 _ _ _
                                           (@Cash.Proof.epsL ℝ _ q6) rfl)) q9
                                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q10 (@Cash.Proof.azl ℝ _ _)
                                         have q15 := fun (q1 : ¬0 < 2 * p.fee) => have q12 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (Cash.Proof.negLT _ _ _ q1) :); have q13 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4
                                           (⟨1, 0, 1⟩) rfl) q7 (Cash.L.negD _ _ 5 q8 (Cash.L.packD _ _ q12)) :); (Cash.L.botD _ (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q5) q13) :)
                                         exact Classical.byContradiction q15)
theorem u_pos : 0 < p.u := by unfold u; (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2
                                         have q2 := @NumberField.to_charZero _ _ qi2
                                         let q3 : ℝ := Nat.cast (finrank ℚ K)
                                         let q4 : ℝ := Nat.cast p.t.L
                                         let q5 := q3 * q4
                                         let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q8 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
                                         have q9 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q9
                                         have q11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast p.t.m)) q10 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q11 (And.left (mL p.t))
                                         have q13 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q14 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q15 := Cash.Proof.both _ _ _ _ _ _ _ q13 q14 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                         have q16 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q17 := Cash.Proof.both _ _ _ _ _ _ _ q9 q16 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                         have q18 := Cash.L.negD _ _ 6 q17 (Cash.L.negD _ _ 5 q15 (Cash.L.packD _ _ q12))
                                         have q20 := fun (q6 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q6 q8 q18 (@Cash.L.topD ℝ _ _) rfl
                                         have q23 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) q10 (@Cash.Proof.ajs ℝ _ _ _)) (@deg_one _ _ qi2)
                                         have q24 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q25 := Cash.Proof.both _ _ _ _ _ _ _ q13 q24 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                         have q26 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q27 := Cash.Proof.both _ _ _ _ _ _ _ q9 q26 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                         have q28 := Cash.L.negD _ _ 6 q27 (Cash.L.negD _ _ 5 q25 (Cash.L.packD _ _ q23))
                                         have q30 := fun (q22 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                           (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q13 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q22 q8 q28 (@Cash.L.topD ℝ _ _) rfl
                                         let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                         have q33 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q7 (finrank ℚ K))
                                         have q34 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q7 p.t.L)
                                         have q36 := fun (q31 : Cash.L.D q32 2) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ q3 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 5 5 _ (Cash.L.packD _ _ q33)
                                           (Cash.L.packD _ _ q34) q31 rfl
                                         have q38 := And.right (And.right (@Cash.Rules.inv_rule ℝ q7 q5))
                                         have q41 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps)
                                         have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 (@Eq.refl Bool true)
                                         have q43 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q7) (@Cash.Proof.normAtom ℝ q7 (q5⁻¹)) q42
                                         have q44 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q45 := Cash.Proof.normNeg _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q7 1 q5) q43) q44
                                         have q46 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q45 (@Cash.Proof.azl ℝ _ _)
                                         have q48 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q5⁻¹ 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q52 := @Cash.Proof.epsL ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                         have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q52) rfl
                                         have q54 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q3) (@Cash.Proof.normAtom ℝ q7 q4) q53
                                         have q55 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q56 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) (Cash.Proof.normNeg _ _ _ q54 q55) (@Cash.Proof.azl ℝ _ _)
                                         have q64 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q7
                                           (Nat.cast p.t.m)) q14) (@Cash.Proof.aj ℝ _ _ _)) (Lm p.t)
                                         have q65 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q66 := Cash.Proof.both _ _ _ _ _ _ _ q65 q16 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
                                         have q67 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q68 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                         have q69 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre q4 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q70 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q71 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q72 := @Cash.Proof.azr ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                         have q73 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                           (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
                                         have q75 := fun (q1 : ¬0 < 1 / q5) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q46 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q50 := (fun (q39 : 0 < q5⁻¹) =>
                                           have q40 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q39 :); have q49 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q40) (Cash.L.negD _ _ 5 q48 (Cash.L.packD _ _ q47)) :);
                                           (Cash.L.botD _ q49 :) :); have q60 := (fun (q37 : Cash.L.D q32 1) => have q59 := (fun (q51 : q5 ≤ 0) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q56 q51 :);
                                           have q58 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q57) (@Cash.L.negD ℝ _ q32 _ 1 q55 q37) :); (Cash.L.botD _ q58 :) :); (Or.elim (And.left q38) q50 q59 :) :);
                                           have q61 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q36) (Cash.L.refute _ _ q60) :); have q63 := (fun (q21 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps)) 3) =>
                                           Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ q3 _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q30) q21 q61 rfl :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ q67 q68 (Cash.Proof.left0 _ _ _ _ _ q69 q70) (Cash.Proof.left1 _ _ _ _ _ q71 q72) _ _ 6 _ (Cash.L.refute _ _ q20) (Cash.L.refute _ _ q63)
                                              (Cash.L.negD _ _ 5 q66 (Cash.L.packD _ _ q64)) q73 (@Eq.refl Bool true) :)
                                         exact Classical.byContradiction q75)
theorem h_pos : 0 < p.h := by unfold h; (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 qi2
                                         let q2 : ℝ := Nat.cast p.t.L
                                         let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                         have q5 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                         have q6 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q4) q6
                                         have q8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast p.t.m)) q7 (@Cash.Proof.ajs ℝ _ _ _)
                                         have q9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q8 (And.left (mL p.t))
                                         have q10 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q11 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q13 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q14 := Cash.Proof.both _ _ _ _ _ _ _ q6 q13 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q15 := Cash.L.negD _ _ 6 q14 (Cash.L.negD _ _ 5 q12 (Cash.L.packD _ _ q9))
                                         have q17 := fun (q3 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast p.t.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) =>
                                           Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                           (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q3 q5 q15 (@Cash.L.topD ℝ _ _) rfl
                                         have q19 := And.right (And.right (@Cash.Rules.inv_rule ℝ q4 q2))
                                         let q21 := q2⁻¹
                                         let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q21 1 Cash.Proof.eps)
                                         have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
                                         have q26 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre q21 1 Cash.Proof.eps)
                                         have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.t.a _ _ _ 1 q26) rfl
                                         have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 p.t.a) (@Cash.Proof.normAtom ℝ q4 q21) q27
                                         have q29 := Eq.trans (@Cash.Rules.div_rule ℝ q4 p.t.a q2) q28
                                         have q30 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre q21 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q31 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) (Cash.Proof.normNeg _ _ _ q29 q30) (@Cash.Proof.azl ℝ _ _)
                                         have q33 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre q21 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q4) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                         have q39 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q21) q38 (@Cash.Proof.azr ℝ q4 q24)
                                         have q44 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                         have q45 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q44
                                         have q46 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                         have q47 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q45 q46
                                         have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) q38 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 p.t.L)
                                         have q51 := fun (q43 : q2 < 0) => have q48 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q47 q43 :); have q50 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q48) (Cash.L.negD _ _ 5 q44
                                           (Cash.L.packD _ _ q49)) :); (Cash.L.botD _ q50 :)
                                         have q53 := fun (q36 : Cash.L.D q24 2) => have q42 := (fun (q37 : 0 ≤ q21) => have q40 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q39 q37 :); have q41 := (Cash.L.intersect _ 5 _
                                           (Cash.L.packD _ _ q40) q36 :); (Cash.L.botD _ q41 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q4 q2)) q42 q51 :)
                                         have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4
                                           (Nat.cast p.t.m)) q11) (@Cash.Proof.ajs ℝ _ _ _)) (Lm p.t)
                                         have q64 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q13 q44 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (Cash.L.packD _ _ q63)
                                         have q65 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q66 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q2) (@Cash.Proof.normAtom ℝ q4 (log q2))
                                         have q67 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q68 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))
                                         have q69 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log q2) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                         have q70 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                         have q71 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast p.t.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                           (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2) 1 Cash.Proof.eps)))
                                         have q73 := fun (q1 : ¬0 < p.t.a / q2) => have q32 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q31 (Cash.Proof.negLT _ _ _ q1) :); have q35 := (fun (q23 : Cash.L.D q24 1) =>
                                           Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 _ 6 (Cash.L.packD _ _ q25) q23 (Cash.L.negD _ _ 5 q33
                                           (Cash.L.packD _ _ q32)) rfl :); have q54 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q35) (Cash.L.refute _ _ q53) :); have q56 := (fun (q20 : 0 < q21) =>
                                           have q22 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q21 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q21) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                           (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q20 :); have q55 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q22) (@Cash.L.weaken ℝ _ q24 4 6 rfl q54) :); (Cash.L.botD _ q55 :) :);
                                           have q61 := (fun (q18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) 1) => have q60 := (fun (q57 : q2 ≤ 0) =>
                                           have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q47 q57 :); have q59 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58) (Cash.L.negD _ _ _ q44 q18) :); (Cash.L.botD _ q59 :) :); (Or.elim
                                           (And.left q19) q56 q60 :) :); have q62 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q61) (Cash.L.packD _ _ q49) :);
                                           (Cash.L.OrderBox.conflict _ _ _ _ _ _ q65 q66 (Cash.Proof.left1 _ _ _ _ _ q67 q68) (Cash.Proof.left1 _ _ _ _ _ q69 q70) _ _ 6 _ (Cash.L.refute _ _ q17) q62 q64 q71 (@Eq.refl Bool true) :)
                                         exact Classical.byContradiction q73)

theorem price_bound (i) : 0 < p.price i ∧ p.price i ≤ p.C := by
  unfold price
  let b := p.band i
  exact ⟨by (set_option backward.isDefEq.respectTransparency false in
             rename_i qi1 qi2
             let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
             have q3 := @Cash.Proof.certify _ q2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
               (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
             have q4 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
               (Band.mu_pos (p.band i))
             have q5 := @Cash.Proof.epsL ℝ q2 (Cash.Proof.pre (Band.mu (p.band i)) 1 Cash.Proof.eps)
             have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL p.t.a _ _ _ 1 q5) (@Eq.refl Bool true)
             have q7 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 p.t.a) (@Cash.Proof.normAtom ℝ q2 (Band.mu (p.band i))) q6
             have q8 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre (Band.mu (p.band i)) 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
             have q9 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) (Cash.Proof.normNeg _ _ _ q7 q8) (@Cash.Proof.azl ℝ _ _)
             have q11 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre p.t.a 1 (Cash.Proof.pre (Band.mu (p.band i)) 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
             have q13 := fun (q1 : ¬0 < p.t.a * Band.mu (p.band i)) => have q10 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q9 (@Cash.Proof.negLT ℝ _ _ _ q1) :);
               (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 1 1 6 (Cash.L.packD _ _ q3) (Cash.L.packD _ _ q4) (Cash.L.negD _ _ 5 q11
                  (Cash.L.packD _ _ q10)) rfl :)
             exact Classical.byContradiction q13), by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 qi2
                                                       let q2 := p.t.a
                                                       let q3 := p.band i
                                                       let q4 := Band.mu q3
                                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                       let q7 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Band.ell q3) 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                                       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                       have q9 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (Band.ell_pos q3)
                                                       have q10 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                       have q11 := @Design.Good.ratio _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i
                                                       have q12 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Band.ell q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.ell q3)) q12
                                                       have q14 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Band.ell q3) 1 Cash.Proof.eps))
                                                       have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q13 q14
                                                       have q16 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q15 (ell_one _ q11)
                                                       have q17 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q18 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Band.ell q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q19 := Cash.Proof.both _ _ _ _ _ _ _ q17 q18 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q21 := fun (q5 : Cash.L.D q8 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
                                                         (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q6 q8) 1 _ 6 _ (Cash.L.packD _ _ q9) q10 (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q16)) q5 rfl
                                                       have q22 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q23 := @Cash.L.unpackD ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q22 (Cash.L.refute _ _ q21))
                                                       let q25 := q3.a
                                                       let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 (Cash.Proof.pre q25 1 Cash.Proof.eps))
                                                       let q27 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                                                       let q28 := Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q27)
                                                       have q30 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q25 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q25) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.pos q3)
                                                       have q31 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (Band.mu_pos q3)
                                                       have q33 := fun (q29 : Cash.L.D q26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preR ℝ _ q4 _ _ _ 1 (@Cash.Proof.epsR ℝ _ _)) rfl) 1 1 _
                                                         (Cash.L.packD _ _ q30) (Cash.L.packD _ _ q31) q29 rfl
                                                       have q34 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre q25 1 Cash.Proof.eps)
                                                       have q35 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 1 q34) (@Eq.refl Bool true)
                                                       have q36 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q25) (@Cash.Proof.normAtom ℝ q6 q4) q35
                                                       have q37 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q4 1 (Cash.Proof.pre q25 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q38 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Band.ell q3)) (Cash.Proof.normNeg _ _ _ q36 q37) (@Cash.Proof.aj ℝ _ _ _)
                                                       have q39 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q38 (And.left (band_ell b))
                                                       have q41 := fun (q24 : Cash.L.D q28 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26)
                                                         (@Cash.Proof.left1 ℝ _ _ _ q26 _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ q27 _ _ rfl)
                                                         (@Cash.Proof.azr ℝ q6 q8)) _ _ 5 _ (@Cash.L.topD ℝ _ _) (Cash.L.refute _ _ q33) (Cash.L.packD _ _ q39) q24 rfl
                                                       have q42 := @Cash.L.unpackD ℝ q6 q28 Cash.Proof.Kind.ge (Cash.L.refute _ _ q41)
                                                       let q44 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q25 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                                       let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps))
                                                       let q46 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps)
                                                       let q47 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) q46
                                                       have q49 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (span p.t))
                                                       have q51 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 p.C))
                                                       let q57 := Cash.Proof.pre p.C 1 Cash.Proof.eps
                                                       have q58 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q59 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 p.C) q58
                                                       have q60 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q57)
                                                       have q61 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q59 q60
                                                       have q64 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q65 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q57)
                                                       have q66 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                       have q67 := @Cash.Proof.cLeaf ℝ q6 q57 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q68 := Cash.Proof.both _ _ _ _ _ _ _ q17 q67 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q69 := Cash.Proof.both _ _ _ _ _ _ _ q64 q58 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q70 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 p.C) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q6) q17)
                                                         (@Cash.Proof.ajs ℝ _ _ _)) (@abs _ _ qi2 p)
                                                       have q71 := Cash.L.negD _ _ 6 q68 (Cash.L.negD _ _ 5 q69 (Cash.L.packD _ _ q70))
                                                       have q73 := fun (q63 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q57) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 p.C)
                                                         (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ q64 q65) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q63 q66 q71 (@Cash.L.topD ℝ _ _) rfl
                                                       have q75 := fun (q56 : p.C ≤ 0) => have q62 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q61 q56 :); have q74 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q62) (Cash.L.negD _ _ _ q58
                                                         (Cash.L.refute _ _ q73)) :); (Cash.L.botD _ q74 :)
                                                       have q76 := fun (q50 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) 6) => have q55 := (fun (q52 : 0 < p.C⁻¹) =>
                                                         have q53 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q52 :); have q54 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q53) q50 :); (Cash.L.botD _ q54 :) :);
                                                         (Or.elim (And.left q51) q55 q75 :)
                                                       have q77 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)
                                                       have q78 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q77) rfl
                                                       have q80 := fun (q48 : Cash.L.D q45 6) => Cash.L.Product.conflict _ _ _ q78 1 _ _ (Cash.L.packD _ _ q49) (Cash.L.refute _ _ q76) q48 (@Eq.refl Bool true)
                                                       have q81 := Eq.trans (@Cash.Rules.div_rule ℝ q6 q2 p.C) (@Cash.Proof.normMul ℝ _ q2 _ _ _ q45 (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ _) q78)
                                                       have q82 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q25) (Cash.Proof.normNeg _ _ _ q81 q82) (@Cash.Proof.ajs ℝ _ _ _)
                                                       have q84 := @Design.Good.lower _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i
                                                       have q85 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q84
                                                       have q86 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 (Cash.Proof.pre p.C⁻¹ 1 Cash.Proof.eps)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q87 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q25 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q88 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q89 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q25 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q90 := Cash.Proof.both _ _ _ _ _ _ _ q82 q89 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q91 := Cash.L.negD _ _ 6 q90 (Cash.L.negD _ _ 5 q88 (Cash.L.packD _ _ q85))
                                                       have q92 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q25 1 Cash.Proof.eps))
                                                       have q93 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q25 1 Cash.Proof.eps))
                                                       have q94 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q95 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44)
                                                       have q96 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q25 1 Cash.Proof.eps))
                                                       have q98 := fun (q43 : Cash.L.D q47 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q92 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) (Cash.Proof.left0 _ _ _ _ _ q86 q93)
                                                         (Cash.Proof.left1 _ _ _ _ _ q94 q95) _ _ 5 _ q96 (Cash.L.refute _ _ q80) q91 q43 (@Eq.refl Bool true)
                                                       have q99 := @Cash.L.unpackD ℝ q6 q47 Cash.Proof.Kind.ge (Cash.L.refute _ _ q98)
                                                       have q100 := Cash.Proof.hadd _ _ _ _ _ q42 q99 (@Cash.Proof.right0 ℝ _ _ q46 q28 _ _ (@Cash.Proof.aj ℝ _ q28 _) (@Cash.Proof.aj ℝ _ _ q46))
                                                       let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                                       let q103 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)
                                                       let q104 := Cash.Proof.node (Cash.Proof.node q102 q103) q46
                                                       have q105 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                       have q106 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 p.C) (@Cash.Proof.normAtom ℝ q6 p.C) (@Cash.Proof.normAtom ℝ _ _))
                                                         (@Cash.Proof.normAtom ℝ q6 (log p.C⁻¹))
                                                       have q107 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q108 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q109 := Cash.Proof.both _ _ _ _ _ _ _ q108 q107 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q110 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps))
                                                       have q111 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q105 q106 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) q78 (@Cash.Proof.aj ℝ q6 q102 q103) (Cash.Proof.left0 _ _ _ _ _ q109 q110)
                                                       have q112 := @Cash.L.weaken ℝ _ q45 1 3 rfl (Cash.L.refute _ _ q80)
                                                       have q113 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q114 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q115 := Cash.Proof.both _ _ _ _ _ _ _ q114 q113 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q116 := Cash.Proof.both _ _ _ _ _ _ _ q115 q94 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q118 := fun (q101 : Cash.L.D q104 3) => Cash.L.orClash _ _ _ _ q111 q112 (Cash.L.negD _ _ _ q116 q101)
                                                       have q119 := @Cash.L.unpackD ℝ q6 q104 Cash.Proof.Kind.eq (Cash.L.refute _ _ q118)
                                                       have q120 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)
                                                       have q121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q120 rfl
                                                       have q122 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)
                                                       have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q122 (@Eq.refl Bool true)
                                                       have q124 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                                       have q125 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps)
                                                       have q126 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q125 (@Eq.refl Bool true)
                                                       have q127 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                         (Cash.Proof.pre q2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                         (Cash.L.Lg q45) 1 Cash.Proof.eps))
                                                       have q128 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q123 q121 q124) q126 q127
                                                       let q130 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))) 1 Cash.Proof.eps
                                                       let q131 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                                       let q132 := Cash.Proof.pre (Cash.L.Lg q131) 1 Cash.Proof.eps
                                                       let q133 := Cash.Proof.leaf ⟨0, 1, 0⟩ q132
                                                       let q134 := Cash.Proof.node (Cash.Proof.node q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q130)) q133
                                                       have q135 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                                       have q136 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                                       have q137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q136) (@Eq.refl Bool true)
                                                       have q138 := @Cash.Proof.aj ℝ q6 q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q130)
                                                       have q139 := @Cash.Proof.cLeaf ℝ q6 q130 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q140 := Cash.Proof.both _ _ _ _ _ _ _ q108 q139 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q141 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q132)
                                                       have q142 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q105 q135 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q131) q137 q138 (Cash.Proof.left0 _ _ _ _ _ q140 q141)
                                                       have q145 := fun (q143 : Cash.L.D q131 6) => Cash.L.Product.conflict _ _ _ q137 1 1 _ (Cash.L.packD _ _ q49) (Cash.L.packD _ _ q31) q143 rfl
                                                       have q146 := @Cash.L.weaken ℝ _ q131 1 3 rfl (Cash.L.refute _ _ q145)
                                                       have q147 := @Cash.Proof.cLeaf ℝ q6 q132 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q148 := @Cash.Proof.cLeaf ℝ q6 q130 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q149 := Cash.Proof.both _ _ _ _ _ _ _ q114 q148 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q150 := Cash.Proof.both _ _ _ _ _ _ _ q149 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q152 := fun (q129 : Cash.L.D q134 3) => Cash.L.orClash _ _ _ _ q142 q146 (Cash.L.negD _ _ _ q150 q129)
                                                       have q153 := @Cash.L.unpackD ℝ q6 q134 Cash.Proof.Kind.eq (Cash.L.refute _ _ q152)
                                                       let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q130) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44))
                                                       have q156 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q44) (Cash.Proof.leaf ⟨1, 0, 0⟩ q130)
                                                       have q157 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q158 := Cash.Proof.both _ _ _ _ _ _ _ q139 q157 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q159 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                       have q160 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q92 q135 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) q35 q156 (Cash.Proof.left1 _ _ _ _ _ q158 q159)
                                                       have q161 := @Cash.L.weaken ℝ _ q26 1 3 rfl (Cash.L.refute _ _ q33)
                                                       have q162 := fun (q154 : Cash.L.D q155 3) => Cash.L.orClash _ _ _ _ q160 q161 q154
                                                       have q163 := @Cash.L.unpackD ℝ q6 q155 Cash.Proof.Kind.eq (Cash.L.refute _ _ q162)
                                                       have q164 := @Cash.Proof.aj ℝ q6 q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                       have q165 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                       have q166 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                       have q167 := Cash.Proof.both _ _ _ _ _ _ _ q164 (Cash.Proof.right0 _ _ _ _ _ q148 q165) q166
                                                       have q168 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node q102 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)) q133
                                                       have q169 := Cash.Proof.hadd _ _ _ _ _ q153 q163 (Cash.Proof.left0 _ _ _ _ _ q167 q168)
                                                       have q170 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27)
                                                       have q171 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                                                       have q172 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ q44))
                                                       have q173 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q108 q170) q171 q172
                                                       have q174 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps)) q133
                                                       have q175 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q27) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                                         (Cash.Proof.leaf ⟨0, 1, 0⟩ q44))) (Cash.Proof.node q133 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps)))
                                                       have q176 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q119 q128) q169 (Cash.Proof.both _ _ _ _ _ _ _ q173 q174 q175)
                                                       have q177 := @Cash.Proof.cLeaf ℝ q6 q27 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q178 := Cash.Proof.left1 _ _ _ _ _ q177 (@Cash.Proof.azr ℝ q6 q8)
                                                       have q179 := @Cash.Proof.cLeaf ℝ q6 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q180 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                                       have q181 := @Cash.Proof.aj ℝ q6 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                                       have q182 := Cash.Proof.both _ _ _ _ _ _ _ q178 (Cash.Proof.right1 _ _ _ _ _ q179 q180) q181
                                                       have q183 := Cash.Proof.right1 _ _ _ _ _ q94 (@Cash.Proof.azr ℝ q6 q133)
                                                       have q184 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))) q133
                                                       have q185 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q100 q176 (Cash.Proof.both _ _ _ _ _ _ _ q182 q183 q184)
                                                       let q186 := Cash.Proof.pre (log p.C) 1 Cash.Proof.eps
                                                       have q187 := @Cash.Proof.cLeaf ℝ q6 q186 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                       have q188 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log p.C)) q187
                                                       have q189 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log p.C⁻¹)) q113
                                                       have q190 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q186) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log p.C⁻¹) 1 Cash.Proof.eps))
                                                       have q191 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q188 q189 q190) (And.right (And.right (Cash.L.Rules.inv p.C)))
                                                       have q192 := @Cash.Proof.cLeaf ℝ q6 q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q193 := Cash.Proof.both _ _ _ _ _ _ _ q107 q192 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                       have q194 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q103 (Cash.Proof.leaf ⟨1, 0, 0⟩ q186)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q193 (Cash.L.packD _ _ q191))
                                                       have q196 := Cash.Proof.left1 _ _ _ _ _ q67 (@Cash.Proof.azr ℝ q6 q131)
                                                       have q204 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                       have q206 := fun (q1 : ¬q2 * q4 ≤ p.C) => have q197 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q131 _ _ (@Cash.Proof.normMul ℝ _ q2 q4 _ _ q131
                                                         (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ q6 q4) q137) q59 (@Cash.Proof.aj ℝ _ q131 _)) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q199 := (fun (q195 : Cash.L.D
                                                         (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q186) q133) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q131) (@Cash.L.linkGiven ℝ _ _ _ _ _
                                                         (@Cash.Proof.normAtom ℝ q6 p.C) (@Cash.Proof.normAtom ℝ q6 (log p.C))) q196 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q192 q141) _ _ 1 6 (@Cash.L.topD ℝ q6 q131) (Cash.L.refute _ _ q73)
                                                         (Cash.L.packD _ _ q197) (@Cash.L.negD ℝ _ _ _ 5 (@Cash.Proof.both ℝ _ _ q133 _ _ _ _ _ q187 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) q195) rfl :); have q200 := (Cash.L.negD _ _ _
                                                         (@Cash.Proof.both ℝ _ _ q133 _ _ _ _ _ q187 q147 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.refute _ _ q199) :); have q201 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf
                                                         ⟨0, 1, 0⟩ q186) (Cash.Proof.leaf ⟨1, 0, 0⟩ q132)) Cash.Proof.Kind.gt q200 :); have q202 := (Cash.Proof.hadd _ _ _ _ _ q194 q201 (@Cash.Proof.left1 ℝ _ q103 _ _ _ _
                                                         (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q187 q141) (@Cash.Proof.aj ℝ _ q103 _)) :); have q203 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q185 q202
                                                         (@Cash.Proof.both ℝ _ _ q133 q103 _ q8 _ q8 (@Cash.Proof.left1 ℝ _ q8 _ q103 _ q8 q107 (@Cash.Proof.azr ℝ q6 q8)) q147 (@Cash.Proof.azr ℝ q6 q8)) :);
                                                         have q205 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q23 q203 q204 :); (Cash.Proof.hfalse q205 :)
                                                       exact Classical.byContradiction q206)⟩

theorem error_bound (i) : 0 ≤ p.error i ∧ p.error i ≤ dimℚ K := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => (exp_pos _).le
  · have m : p.error i ≤ ∑ _σ : Arch K, (1 : ℝ) :=
      Finset.sum_le_sum fun σ _ => by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 qi2 _
                                       let q2 := p.prec i σ
                                       let q3 := -q2
                                       let q4 := rexp q3
                                       let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q7 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                       let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                       have q9 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                       have q10 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q6) q10
                                       have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q11 (@Cash.Proof.ajs ℝ _ _ _)
                                       have q14 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q15 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                       have q16 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q17 := Cash.Proof.both _ _ _ _ _ _ _ q14 q16 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q18 := @Cash.Proof.cLeaf ℝ q6 q15 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q19 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                         ⟨1, 0, 0⟩ q15) Cash.Proof.z Cash.Proof.z Cash.Proof.z q10 q18 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       let q23 := Cash.Proof.pre q2 1 Cash.Proof.eps
                                       have q24 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q26 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
                                       have q27 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q28 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q26 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q26 q27 (@Cash.Proof.azl ℝ q6 q26)
                                       have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                       have q30 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) q29 q9
                                       have q31 := @Design.Good.lo _ _ qi2 _ _ _ _ _ _ _ _ _ _ (@good _ _ qi2 p) i σ
                                       have q32 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                       have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 10) q32
                                       have q34 := @Cash.Proof.ajs ℝ q6 q26 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                       have q35 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q33 q34
                                       have q36 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q35 q31
                                       have q37 := Cash.Proof.both _ _ _ _ _ _ _ q27 q24 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q38 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                       have q39 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                                       have q40 := Cash.Proof.mulL _ _ _ _ _ _ q38 q39 (@Cash.Proof.aj ℝ _ _ _)
                                       have q41 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 9⟩) rfl) q40 (Cash.L.negD _ _ 5 q37 (Cash.L.packD _ _ q36))
                                       have q42 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                       have q43 := Cash.Proof.both _ _ _ _ _ _ _ q10 q42 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q44 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                       have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q23) rfl
                                       have q46 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q26
                                       have q47 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46) (Cash.L.negD _ _ _ q43 q41)
                                       have q48 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                       have q49 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                       have q50 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                       have q51 := Cash.L.assemble _ _ _ _ _ _ q48 q49 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨5, 0, 0⟩) rfl) q50 (@Cash.Proof.aj ℝ _ _ _)
                                       have q52 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q53 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q54 := Cash.Proof.both _ _ _ _ _ _ _ q52 q53 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       let q55 := Cash.Proof.pre (Cash.L.Lg q26) 1 Cash.Proof.eps
                                       let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
                                       have q57 := Cash.Proof.left1 _ _ _ _ _ q54 (@Cash.Proof.azr ℝ q6 q56)
                                       have q58 := @Cash.L.topD ℝ q6 (Cash.Proof.node q56 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                       have q60 := fun (q25 : Cash.L.D q26 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) q51 q28 q57 _ _ _ _ q25 q30 q47 q58 (@Eq.refl Bool true)
                                       have q61 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q24
                                       have q62 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q63 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q4)) q62
                                       have q64 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
                                       have q65 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q61 q63 q64) (And.right (Cash.L.Rules.exp q3))
                                       have q66 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q67 := @Cash.Proof.cLeaf ℝ q6 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q68 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) q8 q26 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q69 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q26) q24
                                       have q70 := @Cash.Proof.left1 ℝ _ q8 q26 (Cash.Proof.leaf ⟨0, 1, 0⟩ q23) Cash.Proof.z q8 q24 (@Cash.Proof.azr ℝ q6 q8)
                                       have q71 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q72 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                       have q73 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q72)
                                       have q74 := @Cash.Proof.cLeaf ℝ q6 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q75 := @Cash.Proof.cLeaf ℝ q6 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q76 := @Cash.Proof.both ℝ _ q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72) (Cash.Proof.leaf ⟨0, 1, 0⟩ q55) (Cash.Proof.leaf ⟨1, 0, 0⟩ q72) Cash.Proof.z Cash.Proof.z Cash.Proof.z q74 q75
                                         (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                       have q77 := @Cash.L.topD ℝ q6 (Cash.Proof.node q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ q72))
                                       have q79 := fun (q1 : ¬q4 ≤ 1) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q12 (Cash.Proof.negLE _ _ _ q1) :); have q20 := (Cash.L.negD _ _ 2 q19 (Cash.L.negD _ _ 1 q17
                                         (Cash.L.packD _ _ q13)) :); have q22 := (fun (q5 : Cash.L.D q8 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q4 _ q8 (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ _ _))
                                         (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q6 q8) _ 1 1 _
                                         (@Cash.L.topD ℝ _ _) q9 q20 q5 rfl :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q69 q70 (Cash.Proof.left0 _ _ _ _ _ q71 q73) _ 2 4 7
                                                                                   (Cash.L.refute _ _ q22) (Cash.L.negD _ _ _ q24 (Cash.L.refute _ _ q60)) (Cash.L.negD _ _ 4 q68 (Cash.L.packD _ _ q65)) (Cash.L.negD _ _ _ q76 q77)
                                                                                   (@Eq.refl Bool true) :)
                                       exact Classical.byContradiction q79)
    simpa [NumberField.Embeddings.card] using m

end Plan


namespace Plan
variable (p : Plan K)

theorem errors : ∑ i, p.u * p.error i ≤ p.eps := by
  rw [←Finset.mul_sum,u]
  have b : ∑ i, p.error i ≤ dimℚ K * p.t.L * p.eps := p.good.errors
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q2 := @NumberField.to_charZero _ _ qi2
   let q3 : ℝ := Nat.cast (finrank ℚ K) * Nat.cast p.t.L
   let q4 := ∑ i, error p i
   let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q7 : ℝ := Cash.Proof.pre (Nat.cast (finrank ℚ K)) 1 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps)
   let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 q7)
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
   let q10 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps)
   let q13 := Cash.Proof.node q9 q12
   let q16 := q3⁻¹
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q16 1 Cash.Proof.eps)
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q16 1 q10)
   let q20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps)
   have q21 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q22 := Cash.Proof.left1 _ _ _ _ _ q21 (@Cash.Proof.azr ℝ q6 q19)
   have q23 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q24 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (eps p)) q23 (@Cash.Proof.azr ℝ q6 q20)
   have q25 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q24 (And.left (@eps_pos _ _ qi2 p))
   have q26 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre q16 1 Cash.Proof.eps)
   have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 (@Eq.refl Bool true)
   have q28 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normOne ℝ q6) (@Cash.Proof.normAtom ℝ q6 q16) q27
   have q29 := Cash.Proof.preL q16 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q10)
   have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
   have q31 := Cash.Proof.normMul _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 1 q3) q28) (@Cash.Proof.normAtom ℝ q6 q4) q30
   have q32 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (eps p) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (eps p)) q32
   have q34 := @Cash.Proof.aj ℝ q6 q19 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (eps p) 1 Cash.Proof.eps))
   let q36 := Cash.Proof.pre (Cash.L.Lg q20) 1 Cash.Proof.eps
   have q37 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q38 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   have q40 := Cash.Proof.left0 _ _ _ _ _ q37 (@Cash.Proof.azl ℝ q6 q39)
   have q41 := @Cash.Proof.cLeaf ℝ q6 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q42 := @Cash.Proof.cLeaf ℝ q6 q38 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q43 := Cash.Proof.both _ _ _ _ _ _ _ q41 q42 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q44 := @Cash.L.topD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38))
   have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q52 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q16) q51 (@Cash.Proof.azr ℝ q6 q17)
   have q57 := @Cash.Proof.normAtom ℝ q6 (Nat.cast (finrank ℚ K))
   have q58 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Nat.cast p.t.L) 1 Cash.Proof.eps)
   have q59 := Cash.Proof.preL (Nat.cast (finrank ℚ K)) _ _ _ 1 q58
   have q60 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q59 rfl
   have q61 := Cash.Proof.normMul _ _ _ _ _ q57 (@Cash.Proof.normAtom ℝ q6 (Nat.cast p.t.L)) q60
   have q62 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) (Cash.Proof.normNeg _ _ _ q61 q62) (@Cash.Proof.azl ℝ _ _)
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
   have q67 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ q57 q51 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q6 (finrank ℚ K))
   have q68 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (Nat.cast p.t.L)) q51 (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q6 p.t.L)
   have q70 := fun (q65 : Cash.L.D q66 2) => Cash.L.Product.conflict _ _ _ q60 5 5 _ (Cash.L.packD _ _ q67) (Cash.L.packD _ _ q68) q65 rfl
   have q72 := fun (q56 : q3 < 0) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q63 q56 :); have q71 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q64) (Cash.L.negD _ _ _ q62 (Cash.L.refute _ _ q70)) :); (Cash.L.botD _ q71 :)
   have q74 := fun (q49 : Cash.L.D q17 2) => have q55 := (fun (q50 : 0 ≤ q16) => have q53 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q52 q50 :); have q54 := (Cash.L.intersect _ 5 _ (Cash.L.packD _ _ q53) q49 :);
     (Cash.L.botD _ q54 :) :); (Or.elim (And.left (@Cash.Rules.inv_rule ℝ q6 q3)) q55 q72 :)
   have q78 := Cash.Proof.preR (eps p) _ _ _ 1 (@Cash.Proof.epsR ℝ q6 q7)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q80 := Cash.Proof.normMul _ _ _ _ _ q61 (@Cash.Proof.normAtom ℝ q6 (eps p)) q79
   have q81 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q81
   have q83 := @Cash.Proof.aj ℝ q6 q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q10)
   have q84 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q80 q82 q83) b
   let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
   let q90 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
   let q91 := Cash.Proof.node (Cash.Proof.node q9 q89) (Cash.Proof.leaf ⟨0, 1, 0⟩ q90)
   have q92 := Cash.L.linkGiven _ _ _ q61 (@Cash.Proof.normAtom ℝ _ _)
   have q93 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   have q94 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q95 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q9 q89 _ _ q9 q37 (@Cash.Proof.azr ℝ _ q9)) q94 (@Cash.Proof.azr ℝ q6 q9)
   have q96 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q92 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) q79 q93 q95
   have q99 := And.left (And.right (@Cash.Rules.inv_rule ℝ q6 q3))
   have q101 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q16 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q16) q101
   have q103 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q16 1 Cash.Proof.eps))
   have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q102 q103
   have q109 := Cash.Proof.normSub _ _ _ _ _ q61 q51 (@Cash.Proof.azr ℝ q6 q66)
   have q119 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
   have q120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q36) rfl
   have q121 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)
   have q122 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q121 (@Eq.refl Bool true)
   have q123 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)
   have q124 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q36)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q90)
   have q125 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q122 q120 q123) q119 q124
   have q131 := @Cash.Proof.cLeaf ℝ q6 q90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q132 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q131
   let q133 := Cash.Proof.pre (log q3⁻¹) 1 Cash.Proof.eps
   have q134 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q135 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)) q134
   have q136 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (Cash.Proof.leaf ⟨0, 1, 0⟩ q133)
   have q137 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q132 q135 q136) (And.right (And.right (Cash.L.Rules.inv q3)))
   have q138 := @Cash.Proof.cLeaf ℝ q6 q133 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := Cash.Proof.both _ _ _ _ _ _ _ q94 q138 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q140 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ q133)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q139 (Cash.L.packD _ _ q137))
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q90) rfl
   have q142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
   have q143 := Cash.Proof.heqMul _ _ _ q140 (Cash.Proof.mulL _ _ _ _ _ _ q141 q142 q136)
   let q145 := Cash.Proof.node q39 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q133) q12)
   have q146 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ q17 _ (@Cash.Proof.invOther ℝ _ q3 q3 q66 q17 q61 q61 (@Cash.Proof.normAtom ℝ q6 q16)) (@Cash.Proof.normAtom ℝ q6 (log q3⁻¹)))
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) q30 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.left1 ℝ _ q39 _ _ _ q39 (@Cash.Proof.both ℝ _ _ q12 _ _ _ _ _ q138 (@Cash.Proof.cLeaf ℝ _ _ _ _
     (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ q39))
   have q150 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q6 q38) rfl
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q133) rfl
   have q152 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps)
   have q153 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q152 (@Eq.refl Bool true)
   have q154 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps))
   have q155 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q133) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps)))
   have q156 := Cash.Proof.mulL _ _ _ _ _ _ q150 (Cash.Proof.mulL _ _ _ _ _ _ q151 q153 q154) q155
   have q157 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps))
   have q158 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps))
   have q159 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q138 q157) q158
   have q160 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q38) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q90) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q11) 1 Cash.Proof.eps)))
   have q164 := fun (q1 : ¬1 / q3 * q4 ≤ eps p) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q33 q34) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q46 := (fun (q18 : Cash.L.D q19 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) q22 q40 _ 1 1 7 q18 (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q35) (Cash.L.negD _ _ _ q43 q44)
     (@Eq.refl Bool true) :); have q48 := (fun (q15 : Cash.L.D q17 4) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q10 _ _ _ _ (@Cash.Proof.preL ℝ _ q16 _ q10 q10 1 (@Cash.Proof.epsL ℝ _ q10)) rfl) _ _ _ q15
     (@Cash.L.topD ℝ q6 q11) (Cash.L.refute _ _ q46) rfl :); have q75 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q48) (Cash.L.refute _ _ q74) :); have q77 := (fun (q14 : Cash.L.D q11 6) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ q10 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q10 q10 1 (@Cash.Proof.epsL ℝ _ q10)) rfl) _ _ _ q75 q14 (Cash.L.refute _ _ q46) rfl :); have q86 := (fun (q5 : Cash.L.D q13 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q11) (@Cash.Proof.left1 ℝ _ q8 _ q11 _ q8 (@Cash.Proof.cLeaf ℝ _ q10 _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) (@Cash.Proof.left1 ℝ _ q9 q12 _ _ q9
     (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) _ _ 5 _ (@Cash.L.topD ℝ q6 q8) (Cash.L.refute _ _ q77) (Cash.L.packD _ _ q84) q5 rfl :); have q87 := (@Cash.L.unpackD ℝ q6 q13 Cash.Proof.Kind.ge (Cash.L.refute _ _ q86) :);
     have q107 := (fun (q100 : q16 ≤ 0) => have q105 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 q100 :); have q106 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q105) (@Cash.L.negD ℝ _ q17 _ 1 q101 q75) :);
     (Cash.L.botD _ q106 :) :); have q113 := (fun (q98 : Cash.L.D q66 6) => have q112 := (fun (q108 : 0 < q3) => have q110 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q109 q108 :); have q111 := (Cash.L.intersect _ 1 _
     (Cash.L.packD _ _ q110) q98 :); (Cash.L.botD _ q111 :) :); (Or.elim q99 q107 q112 :) :); have q115 := (fun (q97 : Cash.L.D q8 6) => Cash.L.Product.conflict _ _ _ q79 _ 1 _ (Cash.L.refute _ _ q113) (Cash.L.packD _ _ q25) q97 rfl :);
     have q116 := (@Cash.L.weaken ℝ _ q8 1 3 rfl (Cash.L.refute _ _ q115) :); have q117 := (fun (q88 : Cash.L.D q91 3) => Cash.L.orClash _ _ _ _ q96 q116 q88 :); have q118 := (@Cash.L.unpackD ℝ q6 q91 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q117) :); have q128 := (fun (q126 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q36) (Cash.Proof.leaf ⟨0, 1, 0⟩ q38)) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q20) q22 q40 _ 1 1 6 (@Cash.L.topD ℝ q6 q19) (Cash.L.packD _ _ q25) (Cash.L.packD _ _ q35) (@Cash.L.negD ℝ _ _ _ 5 q43 q126) rfl :);
     have q129 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node q89 q39) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q43 (Cash.L.refute _ _ q128)) :); have q130 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q118 q125) q129
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ q39 _ (@Cash.Proof.right0 ℝ _ q89 q39 _ _ q39 q41 (@Cash.Proof.azl ℝ q6 q39)) (@Cash.Proof.aj ℝ _ _ q39)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q147 := (@Cash.L.weaken ℝ _ q19 1 3 rfl (Cash.L.refute _ _ q46) :); have q148 := (fun (q144 : Cash.L.D q145 3) => Cash.L.orClash _ _ _ _ q146 q147 q144 :); have q149 := (@Cash.L.unpackD ℝ q6 q145 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q148) :); have q161 := (Cash.Proof.hadd _ _ _ _ _ q143 (Cash.Proof.heqMul _ _ _ q149 q156) (Cash.Proof.right1 _ _ _ _ _ q159 q160) :);
     have q162 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q130 q161 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ q39 _ _ _ (@Cash.Proof.cLeaf ℝ _ q38 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _))
     (@Cash.Proof.right0 ℝ _ _ _ _ _ _ q131 q157) (@Cash.Proof.aj ℝ _ _ _)) :); have q163 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q87 q162 (@Cash.Proof.both ℝ _ q9 q12 _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q163 :)
   exact Classical.byContradiction q164)


theorem mass (c : ℝ) :
    p.u * (dimℚ K * p.t.L * c) = c := by
  have d : 0 < dimℚ K := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2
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
  have l : 0 < (p.t.L:ℝ) := by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 qi2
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
  unfold u; field_simp

theorem price_eq (i) :
    p.h * ((p.band i).mu / dimℚ K) = p.price i * p.u := by unfold h price u; ring

theorem price_batch (i) (x : Batch P K) :
    p.h * x.excess (p.band i) 1 =
    p.h * x.h - p.price i * (p.u * x.e) := by
  rw [Batch.excess,Nat.cast_one,one_mul,mul_sub,←mul_assoc,p.price_eq,mul_assoc]

variable [Fintype N] [Nonempty N]

theorem emul (c : ℝ) : p.t.eu K N * (lanes N * c) = p.u * c := by
  rw [←mul_assoc, (p.t.per_lane N).1]; rfl

theorem hmul (c : ℝ) : p.t.hu N * (lanes N * c) = p.h * c := by
  rw [←mul_assoc, (p.t.per_lane (K := K) N).2]; rfl

end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
