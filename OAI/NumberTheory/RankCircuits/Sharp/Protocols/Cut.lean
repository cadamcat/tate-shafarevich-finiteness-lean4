-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Fold
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Coarse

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

open Analytic Filter NumberField

/-- Fixed-width packets at sharp excess. -/
def Cut (P : Setup F S) (ι : K →+* F) (D : ℝ) :=
  ∀ t : Wing, t.Narrow →
    ∀ g : ℝ, 1 ≤ g → ∀ w : ℝ, 4 * HR.rad K / exp w ≤ exp (-g) →
    ∃ x : Batch P K, t.Fly ι w x ∧
      t.deficit w x ≤ 4 * exp (-g) ∧
      t.cost x ≤ t.p * (rdLog K / 2) + D * (t.p * log (3/t.p) + g^6 / t.L)

namespace Studio

variable [Spectrum.WAPI] [IsGalois ℚ K] [IsTotallyComplex K]
  [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι : K →+* F} {C : ℝ} (s : Studio P ι C)

def stretch (C : ℝ) (c : 1 ≤ C) :=
  (LP.solution.sharp (10000*C) (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                    have q5 := fun (q1 : ¬1 ≤ 10000 * C) => have q3 : ((10000 * C) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 10000 * c : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5))).choose

def cutRate (C : ℝ) (c : 1 ≤ C) := stretch C c + 11

omit [Spectrum.WAPI] in
theorem cutRate_pos (C : ℝ) (c : 1 ≤ C) : 1 ≤ cutRate C c :=
  (LP.solution.sharp (10000*C) (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                    have q5 := fun (q1 : ¬1 ≤ 10000 * C) => have q3 : ((10000 * C) : ℝ) < 1 := ((not_le.mp q1) :); (lt_irrefl _ (by linear_combination q3 + 10000 * c : (0 : ℝ) < 0) :)
                                    exact Classical.byContradiction q5))).choose_spec.1.trans
    (le_add_of_nonneg_right (by norm_num))

include s

private theorem sharp (k : Kite) (g : ℝ) (h : 1 ≤ g) :
    LP.Reach (k.region P ι)
      (k.starting K + stretch C s.abs * (k.base.p * log (3/k.base.p) + g^6 / k.base.L))
      (exp (-g)) := by
  have c := s.abs
  have cal := s.calibrate.1
  obtain ⟨D,d,q⟩ := s.gates
  exact (LP.solution.sharp (10000*C) (by (set_option backward.isDefEq.respectTransparency false in
                                          have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                                          have qq5 := fun (qq1 : ¬1 ≤ 10000 * C) => have qq3 : ((10000 * C) : ℝ) < 1 := ((not_le.mp qq1) :); (lt_irrefl _ (by linear_combination qq3 + 10000 * c : (0 : ℝ) < 0) :)
                                          exact Classical.byContradiction qq5))).choose_spec.2 _ _
    (by (set_option backward.isDefEq.respectTransparency false in
         let qq2 : ℝ := Nat.cast k.base.L
         let qq4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
         have qq5 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq4 (⟨1, 0, 0⟩) rfl)
         have qq6 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq7 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ qq4) qq6
         have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast k.base.m)) qq7 (@Cash.Proof.ajs ℝ _ _ _)
         have qq9 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 (And.left (mL k.base))
         have qq10 := @Cash.Proof.cLeaf ℝ qq4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq11 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq12 := Cash.Proof.both _ _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq13 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq14 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq13 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq15 := Cash.L.negD _ _ 6 qq14 (Cash.L.negD _ _ 5 qq12 (Cash.L.packD _ _ qq9))
         have qq17 := fun (qq3 : Cash.L.D (K := ℝ) (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast k.base.m) (nat_lit 1) Cash.Proof.eps)) (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _
           (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkOne ℝ qq4 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 5 _ qq3 qq5 qq15
           (@Cash.L.topD ℝ _ _) rfl
         have qq20 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq20
         have qq22 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))
         have qq23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq4) qq21 qq22
         have qq30 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre qq2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq31 := Cash.Proof.both _ _ _ _ _ _ _ qq6 qq30 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq35 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 (Nat.cast k.base.m)) qq11)
           (@Cash.Proof.ajs ℝ _ _ _)) (Lm k.base)
         have qq36 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ qq13 qq20 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)) (Cash.L.packD _ _ qq35)
         have qq37 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
         have qq38 := @Cash.L.linkAtom ℝ qq4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))
         have qq39 := @Cash.Proof.azr ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))
         have qq40 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq41 := @Cash.Proof.azl ℝ qq4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq42 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq43 := @Cash.Proof.cLeaf ℝ qq4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq44 := Cash.Proof.both _ _ _ _ _ _ _ qq42 qq43 (@Cash.Proof.azl ℝ qq4 Cash.Proof.z)
         have qq45 := @Cash.L.topD ℝ qq4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq2 1 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq47 := fun (qq1 : ¬1 ≤ qq2) => have qq29 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ qq2 _ _ _ (@Cash.Proof.normOne ℝ qq4) qq21 (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ qq1) :);
           have qq33 := (fun (qq27 : 1 ≤ qq2) => have qq28 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq2 _ _ _ _ (@Cash.Proof.normAtom ℝ qq4 qq2) qq7 (@Cash.Proof.ajs ℝ _ _ _)) qq27 :);
           have qq32 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq28) (Cash.L.negD _ _ 1 qq31 (Cash.L.packD _ _ qq29)) :); (Cash.L.botD _ qq32 :) :); have qq34 := (fun (qq18 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq2 1 Cash.Proof.eps)) 3) => have qq26 := (fun (qq19 : qq2 = 0) => have qq24 := (Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq23 qq19 :); have qq25 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ qq24)
           (@Cash.L.negD ℝ _ _ _ 3 qq20 qq18) :); (Cash.L.botD _ qq25 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) qq26 qq33 :) :);
           (Cash.L.OrderBox.conflict _ _ _ _ _ _ qq37 qq38 (Cash.Proof.left1 _ _ _ _ _ qq30 qq39) (Cash.Proof.left0 _ _ _ _ _ qq40 qq41) _ _ 6 7 (Cash.L.refute _ _ qq17) (Cash.L.refute _ _ qq34) qq36 (Cash.L.negD _ _ _ qq44 qq45)
              (@Eq.refl Bool true) :)
         exact Classical.byContradiction qq47)) (by (set_option backward.isDefEq.respectTransparency false in
                                                     let qq2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                     have qq3 := @Cash.Proof.certify _ qq2 Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                       (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (price k.base))
                                                     have qq4 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                     have qq5 := @Cash.Proof.cLeaf ℝ qq2 (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                     have qq6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq2 (Wing.p k.base)) qq5
                                                     have qq7 := @Cash.Proof.azl ℝ qq2 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Wing.p k.base) 1 Cash.Proof.eps))
                                                     have qq8 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq2) qq6 qq7
                                                     have qq11 := fun (qq1 : ¬0 < Wing.p k.base) => have qq9 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq8 (Cash.Proof.negLT _ _ _ qq1) :); have qq10 := (Cash.L.intersect _ 1 6
                                                       (Cash.L.packD _ _ qq3) (Cash.L.negD _ _ 5 qq4 (Cash.L.packD _ _ qq9)) :); (Cash.L.botD _ qq10 :)
                                                     exact Classical.byContradiction qq11)) k.price _ _ _ k.starting_nonneg (k.lag_pos d)
    (k.seed q.seed d)
    (k.hard q c d le_rfl _ (fun _ _ => .inl ⟨cal,rfl⟩)) (k.soft q c d le_rfl cal) g h

theorem cut : Cut P ι (cutRate C s.abs) := by
  intro t n g h w big
  have small : exp (-g) ≤ 1 := by (set_option backward.isDefEq.respectTransparency false in
                                   let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                   have q4 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                   have q5 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q6 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q3) q5
                                   have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q6 (@Cash.Proof.ajs ℝ _ _ _)
                                   have q9 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q11 := Cash.Proof.both _ _ _ _ _ _ _ q9 q10 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q12 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q13 := Cash.Proof.both _ _ _ _ _ _ _ q5 q12 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q17 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)
                                   have q20 := Cash.Proof.left0 _ _ _ _ _ q9 (@Cash.Proof.azl ℝ q3 q19)
                                   have q21 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre g 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q22 := Cash.Proof.both _ _ _ _ _ _ _ q5 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q23 := Cash.Proof.both _ _ _ _ _ _ _ q9 q17 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ g _ q19 _ _ (@Cash.Proof.normAtom ℝ _ g) q6 (@Cash.Proof.ajs ℝ _ q19 _)) h
                                   have q25 := Cash.L.negD _ _ 6 q22 (Cash.L.negD _ _ 5 q23 (Cash.L.packD _ _ q24))
                                   have q27 := fun (q18 : Cash.L.D q19 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q19) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q20
                                     (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q18 q4 q25 (@Cash.L.topD ℝ _ _) rfl
                                   have q28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 g) q17
                                   have q29 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                   have q30 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp (-g)))) q29
                                   have q31 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre g 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps))
                                   have q32 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q28 q30 q31) (And.right (Cash.L.Rules.exp (-g)))
                                   have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q34 := Cash.Proof.both _ _ _ _ _ _ _ q33 q21 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                   have q35 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps))
                                   have q36 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q19) q17
                                   have q37 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps))
                                   have q38 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                   have q39 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                   have q40 := @Cash.L.topD ℝ q3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps))) 1 Cash.Proof.eps))
                                     (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps)))
                                   have q42 := fun (q1 : ¬rexp (-g) ≤ 1) => have q8 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (Cash.Proof.negLE _ _ _ q1) :); have q14 := (Cash.L.negD _ _ 2 q13 (Cash.L.negD _ _ 1 q11
                                     (Cash.L.packD _ _ q8)) :); have q16 := (fun (q2 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps)) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                     (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                     (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _) _ 1 1 _ (@Cash.L.topD ℝ _ _) q4 q14 q2 rfl :);
                                     (Cash.L.OrderBox.conflict _ _ _ _ _ _ q35 q36 (Cash.Proof.left1 _ _ _ _ _ q17 q37) (Cash.Proof.left1 _ _ _ _ _ q38 q39) _ 2 4 _ (Cash.L.refute _ _ q16) (Cash.L.negD _ _ _ q17 (Cash.L.refute _ _ q27))
                                        (Cash.L.negD _ _ 4 q34 (Cash.L.packD _ _ q32)) q40 (@Eq.refl Bool true) :)
                                   exact Classical.byContradiction q42)
  have wide : 4 * HR.rad K ≤ exp w := by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 qi2 _ _ _ _ _ _ _
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                          let q4 := Cash.Proof.pre (log (rexp (-g))) 1 Cash.Proof.eps
                                          have q5 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q7 := Cash.Proof.leaf ⟨1, 0, 0⟩ q4
                                          have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                            (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-g)))
                                          have q9 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                          have q10 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q10
                                          have q12 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                          have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q11 q12
                                          have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 small
                                          have q15 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q16 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q17 := Cash.Proof.both _ _ _ _ _ _ _ q15 q16 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q19 := fun (q6 : Cash.L.D q7 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ _ _ q7 (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _))
                                            (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q3 q7) 1 _ 6 _ (Cash.L.packD _ _ q8) q9
                                            (Cash.L.negD _ _ 5 q17 (Cash.L.packD _ _ q14)) q6 rfl
                                          have q20 := @Cash.L.unpackD ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q5 (Cash.L.refute _ _ q19))
                                          let q22 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                          let q23 := Cash.Proof.leaf ⟨4, 0, 0⟩ q22
                                          let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)
                                          let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                          let q26 := Cash.Proof.pre (rexp w)⁻¹ 1 Cash.Proof.eps
                                          let q27 := Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps)
                                          let q28 := Cash.Proof.node q24 (Cash.Proof.node q25 q27)
                                          have q29 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.normAtom ℝ q3 (log
                                            (rexp w)⁻¹))
                                          have q30 := @Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))
                                          have q31 := Cash.Proof.preL (HR.rad K) _ _ _ 1 (@Cash.Proof.epsL ℝ q3 q26)
                                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) q31 rfl
                                          have q33 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q34 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q35 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps))
                                          have q36 := Cash.Proof.both _ _ _ _ _ _ _ q33 (Cash.Proof.left0 _ _ _ _ _ q34 q35) q35
                                          have q37 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q23) q29 q30 q32 (@Cash.Proof.aj ℝ q3 q24 q25) q36
                                          let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26)
                                          let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q22
                                          have q42 := @Cash.Proof.cLeaf ℝ q3 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q43 := Cash.Proof.left0 _ _ _ _ _ q42 (@Cash.Proof.azl ℝ q3 q41)
                                          have q44 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl)
                                          have q45 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q46 := Cash.Proof.both _ _ _ _ _ _ _ q15 q45 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q47 := @Cash.Proof.cLeaf ℝ q3 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q48 := Cash.Proof.both _ _ _ _ _ _ _ q42 q47 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q49 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q41 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q3) q15)
                                            (@Cash.Proof.ajs ℝ _ q41 _)) (@HR.one_le_rad _ _ qi2)
                                          have q50 := Cash.L.negD _ _ 6 q46 (Cash.L.negD _ _ 5 q48 (Cash.L.packD _ _ q49))
                                          have q52 := fun (q40 : Cash.L.D q41 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q41) (@Cash.L.linkOne ℝ q3 Cash.L.Rules.realLaw) q43
                                            (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q40 q44 q50 (@Cash.L.topD ℝ _ _) rfl
                                          have q54 := And.right (And.right (@Cash.Rules.inv_rule ℝ q3 (rexp w)))
                                          let q60 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                          have q61 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q62 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q61
                                          have q63 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
                                          have q64 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) q62 q63
                                          have q66 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q67 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q60)
                                          have q68 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) q66 q67
                                          have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q68 (And.left (Cash.L.Rules.exp w))
                                          have q71 := fun (q59 : rexp w ≤ 0) => have q65 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q64 q59 :); have q70 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q65) (Cash.L.negD _ _ 1 q61
                                            (Cash.L.packD _ _ q69)) :); (Cash.L.botD _ q70 :)
                                          have q72 := fun (q53 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q26) 6) => have q58 := (fun (q55 : 0 < (rexp w)⁻¹) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                            (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) q55 :);
                                            have q57 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q56) q53 :); (Cash.L.botD _ q57 :) :); (Or.elim (And.left q54) q58 q71 :)
                                          have q74 := fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ q22 q26 _ _ _ _ q31 rfl) _ _ _ (Cash.L.refute _ _ q52) (Cash.L.refute _ _ q72) q38 rfl
                                          have q75 := @Cash.L.weaken ℝ _ q39 1 3 rfl (Cash.L.refute _ _ q74)
                                          have q76 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (HR.rad K) 1 q26)
                                          have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) q76 (@Eq.refl Bool true)
                                          have q78 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q77 q75
                                          have q79 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q80 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q81 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q82 := Cash.Proof.both _ _ _ _ _ _ _ q80 q81 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q83 := Cash.Proof.both _ _ _ _ _ _ _ q79 q82 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q85 := fun (q21 : Cash.L.D q28 3) => Cash.L.orClash _ _ _ _ q37 q78 (Cash.L.negD _ _ _ q83 q21)
                                          have q86 := @Cash.L.unpackD ℝ q3 q28 Cash.Proof.Kind.eq (Cash.L.refute _ _ q85)
                                          have q87 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)
                                          have q88 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q87 (@Eq.refl Bool true)
                                          have q89 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)
                                          have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q89 rfl
                                          have q91 := @Cash.Proof.epsR ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps)
                                          have q92 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q91 (@Eq.refl Bool true)
                                          have q93 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩
                                            (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps))
                                          have q94 := @Cash.Proof.aj ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log
                                            (rexp w)⁻¹) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps)))
                                          have q95 := Cash.Proof.mulL _ _ _ _ _ _ q88 (Cash.Proof.mulL _ _ _ _ _ _ q90 q92 q93) q94
                                          let q97 := Cash.Proof.node q7 q27
                                          have q98 := @Cash.Rules.div_rule ℝ q3 (4 * HR.rad K) (rexp w)
                                          have q99 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 q22) rfl
                                          have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q3 4) (@Cash.Proof.normAtom ℝ q3 (HR.rad K)) q99
                                          have q101 := Cash.Proof.normMul _ _ _ _ _ q100 (@Cash.Proof.normAtom ℝ q3 ((rexp w)⁻¹)) q32
                                          have q102 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (HR.rad K) 1 q26) (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                          have q103 := Cash.Proof.normNeg _ _ _ (Eq.trans q98 q101) q102
                                          have q104 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) q103 (@Cash.Proof.aj ℝ _ _ _)
                                          have q105 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q104 big
                                          have q106 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (HR.rad K) 1 q26) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                          have q107 := Cash.Proof.both _ _ _ _ _ _ _ q10 q106 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q108 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp (-g))) (@Cash.Proof.normAtom ℝ q3 (log (rexp (-g))))
                                          have q109 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))
                                          have q110 := @Cash.Proof.cLeaf ℝ q3 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q111 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q77 (Cash.L.refute _ _ q74)
                                          have q112 := @Cash.L.topD ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (rexp (-g)) 1 Cash.Proof.eps))
                                          have q115 := fun (q96 : Cash.L.D q97 2) => have q113 := (Cash.L.negD _ _ _ (@Cash.Proof.both ℝ _ q7 q27 _ _ _ _ _ q5 q81 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)) q96 :);
                                            (Cash.L.OrderBox.conflict _ _ _ _ _ _ q30 q108 (Cash.Proof.left0 _ _ _ _ _ q16 q109) (Cash.Proof.left0 _ _ _ _ _ q110 q35) _ _ 6 1 q111 q112 (Cash.L.negD _ _ 5 q107 (Cash.L.packD _ _ q105)) q113
                                               (@Eq.refl Bool true) :)
                                          have q116 := @Cash.L.unpackD ℝ q3 q97 Cash.Proof.Kind.ge (Cash.L.refute _ _ q115)
                                          have q117 := And.right (And.right (Cash.L.Rules.inv (rexp w)))
                                          have q118 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp w))) q118
                                          have q120 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q3 (log (rexp w)⁻¹)) q80
                                          have q121 := @Cash.Proof.ajs ℝ q3 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)⁻¹) 1 Cash.Proof.eps))
                                          have q122 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q119 q120 q121) q117
                                          have q123 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q124 := Cash.Proof.both _ _ _ _ _ _ _ q34 q123 (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                                          have q125 := @Cash.L.unpackD ℝ q3 (Cash.Proof.node q25 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q124
                                            (Cash.L.packD _ _ q122))
                                          let q127 := Cash.Proof.node q24 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps))
                                          have q128 := @Cash.Proof.cLeaf ℝ q3 q60 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q129 := Cash.Proof.left1 _ _ _ _ _ q128 (@Cash.Proof.azr ℝ q3 q23)
                                          have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q22) rfl
                                          have q131 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) q130 (@Cash.L.topD ℝ q3 q41)
                                          have q133 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q22) rfl
                                          have q134 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q3 q60) rfl
                                          have q135 := @Cash.Proof.aj ℝ q3 q41 (Cash.Proof.leaf ⟨0, 1, 3⟩ q60)
                                          have q137 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q3 q60) rfl
                                          have q138 := @Cash.Proof.aj ℝ q3 q23 (Cash.Proof.leaf ⟨0, 1, 0⟩ q60)
                                          have q145 := @Cash.Proof.cLeaf ℝ q3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (HR.rad K) 1 q26))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q146 := Cash.Proof.right1 _ _ _ _ _ q145 (@Cash.Proof.azr ℝ q3 q7)
                                          have q147 := Cash.Proof.both _ _ _ _ _ _ _ q34 q146 (@Cash.Proof.azl ℝ q3 q7)
                                          have q148 := Cash.Proof.both _ _ _ _ _ _ _ q33 q147 (@Cash.Proof.azl ℝ q3 q7)
                                          have q151 := fun (q1 : ¬4 * HR.rad K ≤ rexp w) => have q132 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q23 _ _ q100 q62 (@Cash.Proof.aj ℝ _ q23 _))
                                            (Cash.Proof.negLE _ _ _ q1) :); have q136 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q3 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q133 q134 q135) (Cash.L.packD _ _ q132) :);
                                            have q139 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q130 q137 q138) q136 :); have q141 := (fun (q126 : Cash.L.D q127 6) =>
                                            Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q3 Cash.L.Rules.realLaw q23) (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (rexp w)) (@Cash.Proof.normAtom ℝ q3 (log
                                            (rexp w)))) q129 (@Cash.Proof.left1 ℝ _ q24 _ _ _ q24 q123 (@Cash.Proof.azr ℝ _ q24)) _ 1 _ _ q131 (Cash.L.packD _ _ q69) q139 q126 rfl :);
                                            have q142 := (@Cash.L.unpackD ℝ q3 q127 Cash.Proof.Kind.gt (Cash.L.refute _ _ q141) :); have q143 := (Cash.Proof.hadd _ _ _ _ _ q125 q142 (@Cash.Proof.right1 ℝ _ q24 _ _ q25 _
                                            (@Cash.Proof.left1 ℝ _ q25 _ _ _ q25 q118 (@Cash.Proof.azr ℝ _ q25)) (@Cash.Proof.aj ℝ q3 q24 q25)) :); have q144 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q116 q143
                                            (@Cash.Proof.right1 ℝ _ q24 q25 q97 _ _ (@Cash.Proof.ajs ℝ _ q97 q25) (@Cash.Proof.aj ℝ _ q24 _)) :); have q149 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _
                                            (Cash.Proof.heqMul _ _ _ q86 q95) q144 q148 :); have q150 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q20 q149 q110 :); (Cash.Proof.hfalse q150 :)
                                          exact Classical.byContradiction q151)
  have pos : 0 < 8 * rdLog K + 16*(w+1) := by (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2 _ _ _ _ _ _ _
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
                                               let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                               have q5 := @Cash.Proof.certify _ q4 Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _)) (@rdLog_nonneg _ _ qi2)
                                               have q6 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                               have q7 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                               have q8 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q9 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                               have q10 := Cash.L.log2Upper _ _ q7 (Cash.Proof.left1 _ _ _ _ _ q8 q9)
                                               have q11 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q12 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                               have q13 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q12 rfl
                                               have q14 := Cash.Proof.mulL _ _ _ _ _ _ q11 q13 (@Cash.Proof.aj ℝ _ _ _)
                                               have q15 := Cash.L.posScaleD _ _ _ 1 q6 q14 (Cash.L.packD _ _ q10)
                                               have q16 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q15
                                               have q17 := @Cash.Proof.hpos ℝ q4 (⟨4135133075367121, 0, 12499999⟩) rfl
                                               have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4135133075367121, 0, 12499999⟩) (⟨4135133075367121, 0, 12499999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨4135133075367121, 0, 12499999⟩) (⟨0, 477258872, 0⟩) q12 rfl
                                               have q20 := Cash.Proof.mulL _ _ _ _ _ _ q18 q19 (@Cash.Proof.aj ℝ _ _ _)
                                               have q21 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                               have q22 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                               have q23 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                               have q24 := Cash.L.log2Lower _ _ q7 (Cash.Proof.left0 _ _ _ _ _ q22 q23)
                                               have q25 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q26 := Cash.Proof.both _ _ _ _ _ _ _ q22 q25 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q27 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q12 rfl
                                               have q29 := Cash.Proof.mulL _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj ℝ _ _ _)
                                               have q30 := Cash.L.posScaleD _ _ _ 2 q21 q29 (Cash.L.negD _ _ 1 q26 (Cash.L.packD _ _ q24))
                                               have q31 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q32 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                               have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q34 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q33 q30)
                                               have q35 := @Cash.Proof.hpos ℝ q4 (⟨4135133050367121, 0, 12499999⟩) rfl
                                               have q36 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4135133050367121, 0, 12499999⟩) (⟨0, 4135133050367121, 12499999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q37 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨4135133050367121, 0, 12499999⟩) (⟨477258876, 0, 0⟩) q12 rfl
                                               have q38 := Cash.Proof.mulL _ _ _ _ _ _ q36 q37 (@Cash.Proof.aj ℝ _ _ _)
                                               let q39 := Cash.Proof.pre (rdLog K) 1 Cash.Proof.eps
                                               have q40 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
                                               have q41 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q42 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                               have q43 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 15⟩) (⟨1, 0, 0⟩) q42 rfl
                                               have q44 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                               have q45 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 1⟩ q39)
                                               have q46 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q41 q43 q44) q40 q45
                                               have q47 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                               have q48 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normOne ℝ q4) q47
                                               have q49 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q50 := @Cash.Proof.epsL ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps)
                                               have q51 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) q50 rfl
                                               have q52 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨16, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                               have q53 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 16) q48 (Cash.Proof.mulR _ _ _ _ _ _ q49 q51 q52)
                                               have q54 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q39) rfl
                                               have q55 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 8) (@Cash.Proof.normAtom ℝ q4 (rdLog K)) q54
                                               have q56 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨8, 0, 0⟩ q39) (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)))
                                               have q57 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                               have q58 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                               have q59 := Cash.Proof.both _ _ _ _ _ _ _ q57 q58 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q60 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
                                               have q61 := Cash.Proof.both _ _ _ _ _ _ _ q59 q60 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q62 := Cash.Proof.normNeg _ _ _ (Cash.Proof.normAdd _ _ _ _ _ q55 q53 q56) q61
                                               have q63 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q4) q62 (@Cash.Proof.azl ℝ _ _)
                                               have q65 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                               have q66 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
                                               have q67 := Cash.Proof.both _ _ _ _ _ _ _ q65 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q68 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                               have q69 := Cash.Proof.both _ _ _ _ _ _ _ q67 q68 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q71 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre w 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q72 := Cash.Proof.both _ _ _ _ _ _ _ q31 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q73 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q74 := Cash.Proof.both _ _ _ _ _ _ _ q72 q73 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q39) rfl
                                               have q77 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q78 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q42 rfl
                                               have q79 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))
                                               have q80 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 0⟩ q39)
                                               have q81 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79) q76 q80
                                               let q84 := Cash.Proof.pre (HR.rad K) 1 Cash.Proof.eps
                                               let q85 := Cash.Proof.leaf ⟨1, 0, 0⟩ q84
                                               let q86 := Cash.Proof.pre (Cash.L.Lg q85) 1 Cash.Proof.eps
                                               let q87 := Cash.Proof.leaf ⟨4, 0, 0⟩ q84
                                               let q88 := Cash.Proof.pre (Cash.L.Lg q87) 1 Cash.Proof.eps
                                               let q89 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q86))
                                                 (Cash.Proof.leaf ⟨0, 1, 1⟩ q88)
                                               have q90 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q84) rfl
                                               have q91 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                               have q92 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q93 := Cash.L.assemble _ _ _ _ _ _ q7 q7 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q91 q92
                                               let q94 := Cash.Proof.leaf ⟨1, 0, 0⟩ q86
                                               have q95 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q94
                                               have q96 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                               have q97 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q98 := Cash.Proof.both _ _ _ _ _ _ _ q96 q97 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q99 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                               have q100 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q93 (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q85) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q87) q90 q95 (Cash.Proof.left0 _ _ _ _ _ q98 q99)
                                               have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
                                               have q103 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q104 := Cash.Proof.left0 _ _ _ _ _ q103 (@Cash.Proof.azl ℝ q4 q85)
                                               have q105 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                               have q106 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q107 := Cash.Proof.both _ _ _ _ _ _ _ q31 q106 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q108 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q109 := Cash.Proof.both _ _ _ _ _ _ _ q103 q108 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ q85 _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ q4) q31)
                                                 (@Cash.Proof.ajs ℝ _ q85 _)) (@HR.one_le_rad _ _ qi2)
                                               have q111 := Cash.L.negD _ _ 6 q107 (Cash.L.negD _ _ 5 q109 (Cash.L.packD _ _ q110))
                                               have q113 := fun (q102 : Cash.L.D q85 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q85) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q104
                                                 (@Cash.Proof.azr ℝ q4 q94) _ 1 5 _ q102 q105 q111 (@Cash.L.topD ℝ q4 q94) rfl
                                               have q114 := @Cash.L.weaken ℝ _ q85 1 3 rfl (Cash.L.refute _ _ q113)
                                               have q115 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q101 q114
                                               have q116 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q88) rfl
                                               have q117 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q12 rfl
                                               have q118 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
                                               have q119 := Cash.Proof.mulL _ _ _ _ _ _ q117 q118 (@Cash.Proof.aj ℝ _ _ _)
                                               have q120 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ q86)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q88)
                                               have q121 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                               have q122 := @Cash.Proof.cLeaf ℝ q4 q86 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                               have q123 := Cash.Proof.both _ _ _ _ _ _ _ q25 q122 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q124 := Cash.Proof.both _ _ _ _ _ _ _ q123 q121 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q126 := fun (q83 : Cash.L.D q89 3) => have q125 := (Cash.L.posScaleD _ _ _ 3 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q119 q116 q120)
                                                 (Cash.L.negD _ _ _ q124 q83) :); (Cash.L.orClash _ _ _ _ q100 q115 q125 :)
                                               have q127 := @Cash.L.unpackD ℝ q4 q89 Cash.Proof.Kind.eq (Cash.L.refute _ _ q126)
                                               have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q88) rfl
                                               have q129 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) q12 rfl
                                               have q130 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨0, 4, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
                                               have q131 := Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@Cash.Proof.aj ℝ _ _ _)
                                               have q132 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                                 ⟨0, 2, 0⟩ q86)) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88)
                                               have q133 := Cash.Proof.heqMul _ _ _ q127 (Cash.Proof.mulL _ _ _ _ _ _ q131 q128 q132)
                                               have q134 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86)
                                               have q135 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩
                                                 (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86))
                                               have q136 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86)))
                                               have q137 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q134 q135) q136
                                               have q138 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88)
                                               have q139 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86)))) (Cash.Proof.node
                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88))
                                               have q141 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 4135133050367121, 12499999⟩) (⟨0, 2, 0⟩) (⟨0, 4135133075367121, 12499999⟩) rfl
                                               have q142 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨477258876, 0, 0⟩) (⟨0, 4, 0⟩) (⟨477258872, 0, 0⟩) rfl
                                               have q143 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨477258872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                                 ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86))
                                               have q144 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 4135133075367121, 12499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨477258872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86)))
                                               have q145 := Cash.Proof.both _ _ _ _ _ _ _ q141 (Cash.Proof.right0 _ _ _ _ _ q142 q143) q144
                                               have q146 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4135133075367121, 12499999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨477258872, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86))))
                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88))
                                               have q148 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨4135133075367121, 0, 12499999⟩) (⟨0, 4135133075367121, 12499999⟩) rfl
                                               have q149 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 477258872, 0⟩) (⟨477258872, 0, 0⟩) rfl
                                               have q150 := @Cash.Proof.azl ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86))
                                               have q151 := Cash.Proof.both _ _ _ _ _ _ _ q148 (Cash.Proof.right0 _ _ _ _ _ q149 q150) q150
                                               have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ q86)) (Cash.Proof.node (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ q39) (Cash.Proof.leaf ⟨2, 0, 0⟩ q88))
                                               let q155 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                                               let q156 := Cash.Proof.pre (rexp w) 1 Cash.Proof.eps
                                               have q157 := @Cash.Proof.cLeaf ℝ q4 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q158 := Cash.Proof.left1 _ _ _ _ _ q157 (@Cash.Proof.azr ℝ q4 q87)
                                               have q159 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) q101 (Cash.L.refute _ _ q113)
                                               have q160 := @Cash.L.topD ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q156)
                                               have q161 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
                                               have q162 := @Cash.Proof.cLeaf ℝ q4 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q163 := Cash.Proof.both _ _ _ _ _ _ _ q161 q162 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q164 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 4) (@Cash.Proof.normAtom ℝ q4 (HR.rad K)) q90
                                               have q165 := @Cash.Proof.cLeaf ℝ q4 q84 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                               have q166 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q156) (Cash.Proof.leaf ⟨0, 4, 0⟩ q84)
                                               have q167 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (Cash.Proof.normNeg _ _ _ q164 q165) q166
                                               have q168 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q167 wide
                                               have q169 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q84) rfl
                                               have q170 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) (@Cash.Proof.epsR ℝ q4 q156) rfl
                                               have q171 := @Cash.Proof.aj ℝ q4 q85 (Cash.Proof.leaf ⟨0, 1, 3⟩ q156)
                                               have q172 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 3⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q169 q170 q171) (Cash.L.negD _ _ 5 q163 (Cash.L.packD _ _ q168))
                                               have q173 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 3⟩) (⟨4, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q4 q156) rfl
                                               have q174 := @Cash.Proof.aj ℝ q4 q87 (Cash.Proof.leaf ⟨0, 1, 0⟩ q156)
                                               have q175 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨4, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q101 q173 q174) q172
                                               have q176 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp w)) (@Cash.Proof.normAtom ℝ q4 (log (rexp w)))
                                               have q177 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q178 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q179 := @Cash.Proof.cLeaf ℝ q4 q88 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                               have q180 := Cash.Proof.both _ _ _ _ _ _ _ q178 q179 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                               have q182 := fun (q154 : Cash.L.D q155 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q87) q176 q158
                                                 (Cash.Proof.left0 _ _ _ _ _ q177 q99) _ _ _ 1 q159 q160 q175 (Cash.L.negD _ _ _ q180 q154) (@Eq.refl Bool true)
                                               have q183 := @Cash.L.unpackD ℝ q4 q155 Cash.Proof.Kind.ge (Cash.L.refute _ _ q182)
                                               have q184 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp w)) 1 Cash.Proof.eps)
                                               have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q184 rfl
                                               have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q4 q88) rfl
                                               have q187 := Cash.Proof.mulL _ _ _ _ _ _ q185 q186 (@Cash.Proof.aj ℝ _ _ _)
                                               have q188 := Cash.Proof.hmul _ _ _ _ _ q183 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q187
                                               have q189 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ w _ _ _ _ (@Cash.Proof.normAtom ℝ q4 w) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (log
                                                 (rexp w))) q178) (@Cash.Proof.aj ℝ _ _ _)) (And.right (Cash.L.Rules.exp w))
                                               have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q42 rfl
                                               have q191 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q184 rfl
                                               have q192 := Cash.Proof.mulL _ _ _ _ _ _ q190 q191 (@Cash.Proof.aj ℝ _ _ _)
                                               have q193 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q189)) q192
                                               have q194 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q188 q193 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                                                 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                               have q197 := fun (q195 : Cash.L.D q94 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q85) (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q104
                                                 (@Cash.Proof.azr ℝ q4 q94) _ 1 5 _ (@Cash.L.topD ℝ q4 q85) q105 q111 q195 rfl
                                               have q198 := @Cash.L.unpackD ℝ q4 q94 Cash.Proof.Kind.ge (Cash.L.refute _ _ q197)
                                               have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q86) rfl
                                               have q200 := Cash.Proof.hmul _ _ _ _ _ q198 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q199
                                               have q201 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q194 q200 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                               have q203 := @Cash.Proof.cLeaf ℝ q4 q39 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                               have q205 := fun (q1 : ¬0 < 8 * rdLog K + 16 * (w + 1)) => have q64 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q63 (@Cash.Proof.negLT ℝ _ _ _ q1) :); have q70 := (Cash.L.posScaleD _ _ _ 6
                                                 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 15⟩) rfl) q46 (Cash.L.negD _ _ 5 q69 (Cash.L.packD _ _ q64)) :); have q75 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
                                                 ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre w 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 1⟩ q39)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q74 q70) :);
                                                 have q82 := (Cash.Proof.hmul _ _ _ _ _ q75 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q81 :); have q140 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q82 q133
                                                 (Cash.Proof.both _ _ _ _ _ _ _ q137 q138 q139) :); have q147 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q34 q35 q38) q140
                                                 (Cash.Proof.right0 _ _ _ _ _ q145 q146) :); have q153 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q16 q17 q20) q147
                                                 (Cash.Proof.right0 _ _ _ _ _ q151 q152) :); have q202 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q153 q201 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                                 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q86 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z))
                                                 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q88 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) :);
                                                 have q204 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q5)) q202 q203 :); (Cash.Proof.hfalse q204 :)
                                               exact Classical.byContradiction q205)
  obtain ⟨r,p,lo,err,spread⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ t.p/10000 ∧
      4*r ≤ exp (-g) ∧ r * (8 * rdLog K + 16*(w+1)) ≤ t.p := by
    refine ⟨min (t.p/10000) (min (exp (-g)/4) (t.p / _)), ?_,min_le_left ..,?_,
      (le_div_iff₀ pos).mp (min_le_of_right_le (min_le_right ..))⟩
    · exact lt_min (by (set_option backward.isDefEq.respectTransparency false in
                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
                        let q3 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                        have q4 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q3) (@Cash.Proof.azl ℝ q3 Cash.Proof.z)
                        let q5 := Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps
                        have q6 := @Cash.Proof.azr ℝ q3 (Cash.Proof.leaf ⟨1, 0, 0⟩ q5)
                        have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p t)) q4 q6
                        have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q7 (And.left (price t))
                        have q9 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9999⟩) (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                        have q10 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨0, 1, 9999⟩) (⟨1, 0, 9999⟩) rfl
                        have q11 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q3 Cash.Proof.eps) rfl
                        have q12 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q3 10000) q11
                        have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 9999⟩) (@Cash.Proof.epsR ℝ q3 q5) rfl
                        have q14 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q3 (Wing.p t)) q12 q13
                        have q15 := Eq.trans (@Cash.Rules.div_rule ℝ q3 (Wing.p t) 10000) q14
                        have q16 := @Cash.Proof.cLeaf ℝ q3 q5 (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) rfl
                        have q17 := @Cash.Proof.azl ℝ q3 (Cash.Proof.leaf ⟨0, 1, 9999⟩ q5)
                        have q18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q3) (Cash.Proof.normNeg _ _ _ q15 q16) q17
                        have q22 := fun (q1 : ¬0 < Wing.p t / 10000) => have q19 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q18 (Cash.Proof.negLT _ _ _ q1) :); have q20 := (Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q3
                          (⟨10000, 0, 0⟩) rfl) q9 (Cash.L.negD _ _ 5 q10 (Cash.L.packD _ _ q19)) :); (Cash.L.botD _ (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q8) q20) :)
                        exact Classical.byContradiction q22)) (lt_min (by positivity) (div_pos (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                                                                    have q3 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                                                                                    let q4 := Cash.Proof.pre (Wing.p t) 1 Cash.Proof.eps
                                                                                                    have q5 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q4)
                                                                                                    have q6 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p t)) q3 q5
                                                                                                    have q7 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q6 (And.left (price t))
                                                                                                    have q8 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                    have q9 := @Cash.Proof.cLeaf ℝ q2 q4 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                    have q10 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Wing.p t)) q9
                                                                                                    have q11 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q4)
                                                                                                    have q12 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q2) q10 q11
                                                                                                    have q15 := fun (q1 : ¬0 < Wing.p t) => have q13 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q12 (Cash.Proof.negLT _ _ _ q1) :);
                                                                                                      have q14 := (Cash.L.intersect _ 1 6 (Cash.L.packD _ _ q7) (Cash.L.negD _ _ 5 q8 (Cash.L.packD _ _ q13)) :); (Cash.L.botD _ q14 :)
                                                                                                    exact Classical.byContradiction q15)) pos))
    · (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _ _ _ _ _ _ _
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9998)
       have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
       have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
       have q6 := @Cash.Rules.min_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1)))
       have q9 := @Cash.Rules.min_rule ℝ ({ f := instField, o := linearOrder, h := instIsStrictOrderedRing }) (Wing.p t / 10000) (min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1))))
       have q12 := fun (q1 : ¬4 * min (Wing.p t / 10000) (min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1)))) ≤ rexp (-g)) =>
         have q7 : ((min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1)))) : ℝ) ≤ (rexp (-g) / 4) := ((And.left q6) :);
         have q8 : ((rexp (-g)) : ℝ) < (4 * min (Wing.p t / 10000) (min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1))))) := ((not_le.mp q1) :);
         have q10 : ((min (Wing.p t / 10000) (min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1))))) : ℝ) ≤ (min (rexp (-g) / 4) (Wing.p t / (8 * rdLog K + 16 * (w + 1)))) := ((And.left (And.right q9)) :);
         (lt_irrefl _ (by linear_combination q7 + (1 / 4) * q8 + q10 : (0 : ℝ) < 0) :)
       exact Classical.byContradiction q12)
  let k : Kite := ⟨t,n.left,n.short,r,p,lo⟩
  obtain ⟨u,hu,x,f,c,e⟩ := Kite.sink (s.sharp k g h) big small
  obtain ⟨narrow,xval,d⟩ := k.fold hu f wide
  refine ⟨x,narrow,d.trans ?_,xval.trans ?_⟩
  · change _ + 4*r ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ _ _ _ _
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     have q5 := fun (q1 : ¬Wing.deficit (Kite.wing k u) w x + 4 * r ≤ 4 * rexp (-g)) => have q3 : ((4 * rexp (-g)) : ℝ) < (Wing.deficit (Kite.wing k u) w x + 4 * r) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination err + q3 + e : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q5)
  · apply (add_le_add c le_rfl).trans
    have bound : k.base.p ≤ k.base.p * log (3/k.base.p) := by (set_option backward.isDefEq.respectTransparency false in
                                                               let q2 := Wing.p k.base
                                                               have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                               let q4 := log (3 / q2)
                                                               let q6 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                               let q7 := Cash.Proof.pre q4 1 Cash.Proof.eps
                                                               let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                                                               let q9 := Cash.Proof.pre (Cash.L.Lg q8) 1 Cash.Proof.eps
                                                               let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                                               have q11 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q6 q8)
                                                               have q13 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
                                                               have q14 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
                                                               have q15 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                               have q16 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q17 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                                               have q18 := Cash.L.log2Upper _ _ q15 (Cash.Proof.left1 _ _ _ _ _ q16 q17)
                                                               have q19 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q20 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
                                                               have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q23 := Cash.L.posScaleD _ _ _ 1 q14 q22 (Cash.L.packD _ _ q18)
                                                               have q24 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg
                                                                 (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q23
                                                               have q25 := @Cash.Proof.hpos ℝ q6 (⟨1067994198368350313, 0, 156249999999⟩) rfl
                                                               have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1067994198368350313, 0, 156249999999⟩) (⟨1067994198368350313, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨1067994198368350313, 0, 156249999999⟩) (⟨0, 30815798254, 3124⟩) q20 rfl
                                                               have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj ℝ _ _ _)
                                                               let q30 := Cash.Proof.node q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                               have q31 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                                               let q32 := Cash.Proof.pre q2⁻¹ 1 Cash.Proof.eps
                                                               have q33 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 q32) rfl
                                                               have q34 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q6 3) (@Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q33
                                                               have q35 := Cash.L.linkGiven _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q6 3 q2) q34) (@Cash.Proof.normAtom ℝ q6 q4)
                                                               have q36 := Cash.L.linkGiven _ _ _ (@Cash.Proof.invOther ℝ _ q2 q2 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normAtom ℝ q6 (q2⁻¹)))
                                                                 (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹))
                                                               have q37 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                               have q38 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q39 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q40 := Cash.Proof.both _ _ _ _ _ _ _ q38 q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q41 := Cash.Proof.left1 _ _ _ _ _ q40 (@Cash.Proof.azr ℝ q6 q8)
                                                               have q42 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q31 q36 q35 q33 q37 q41
                                                               have q43 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q32) rfl
                                                               let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q32
                                                               have q46 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q2))
                                                               have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 (q2⁻¹)) q48 (@Cash.Proof.azr ℝ q6 q45)
                                                               have q54 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) q54
                                                               have q56 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps))
                                                               have q57 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q55 q56
                                                               have q59 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normNeg ℝ _ _ _ _
                                                                 (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (price k.base))
                                                               have q61 := fun (q53 : q2 ≤ 0) => have q58 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q57 q53 :); have q60 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q58)
                                                                 (Cash.L.negD _ _ 1 q54 (Cash.L.packD _ _ q59)) :); (Cash.L.botD _ q60 :)
                                                               have q62 := fun (q44 : Cash.L.D q45 6) => have q52 := (fun (q47 : 0 < q2⁻¹) => have q50 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q49 q47 :);
                                                                 have q51 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q50) q44 :); (Cash.L.botD _ q51 :) :); (Or.elim (And.left q46) q52 q61 :)
                                                               have q63 := @Cash.L.weaken ℝ _ q45 1 3 rfl (Cash.L.refute _ _ q62)
                                                               have q64 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q43 q63
                                                               have q65 := fun (q29 : Cash.L.D q30 3) => Cash.L.orClash _ _ _ _ q42 q64 q29
                                                               have q66 := @Cash.L.unpackD ℝ q6 q30 Cash.Proof.Kind.eq (Cash.L.refute _ _ q65)
                                                               have q67 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q24 q25 q28) q66 (@Cash.Proof.both ℝ _ _ _ q8 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q8)
                                                                 (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                                                               let q68 := Cash.Proof.pre (log q2) 1 Cash.Proof.eps
                                                               have q69 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ q68
                                                               have q72 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps)
                                                               have q73 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ q2 _ _ _ (@Cash.Proof.normOne ℝ _) q55 (@Cash.Proof.aj ℝ _ _ _)) (Kite.price k)
                                                               have q74 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q75 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q76 := Cash.Proof.both _ _ _ _ _ _ _ q74 q75 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q78 := fun (q70 : Cash.L.D q71 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q2 _ q71 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ _ _))
                                                                 (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ q11 (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q6 q71) 1 _ 6 _ (Cash.L.packD _ _ q59) q72
                                                                 (Cash.L.negD _ _ 5 q76 (Cash.L.packD _ _ q73)) q70 rfl
                                                               let q79 := Cash.Proof.leaf ⟨0, 1, 0⟩ q68
                                                               have q80 := @Cash.L.unpackD ℝ q6 q79 Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q69 (Cash.L.refute _ _ q78))
                                                               have q81 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q82 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                                               have q83 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q84 := Cash.L.log2Lower _ _ q15 (Cash.Proof.left0 _ _ _ _ _ q82 q83)
                                                               have q85 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q86 := Cash.Proof.both _ _ _ _ _ _ _ q82 q85 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q87 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
                                                               have q89 := Cash.Proof.mulL _ _ _ _ _ _ q87 q88 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q90 := Cash.L.posScaleD _ _ _ 2 q81 q89 (Cash.L.negD _ _ 1 q86 (Cash.L.packD _ _ q84))
                                                               have q91 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩)
                                                                 (⟨50000000, 0, 34657358⟩) rfl
                                                               have q92 := Cash.Proof.both _ _ _ _ _ _ _ q74 q91 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q93 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                                                 ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q92 q90)
                                                               have q94 := @Cash.Proof.hpos ℝ q6 (⟨1067994354618350313, 0, 156249999999⟩) rfl
                                                               have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1067994354618350313, 0, 156249999999⟩) (⟨0, 1067994354618350313, 156249999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q96 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨1067994354618350313, 0, 156249999999⟩) (⟨30815803207, 0, 3124⟩) q20 rfl
                                                               have q97 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q98 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q99 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198120, 0, 0⟩) q98 rfl
                                                               have q100 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q101 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q100 rfl
                                                               have q102 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 198120, 0⟩) (⟨198120, 0, 0⟩) rfl
                                                               have q103 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨125000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                               have q104 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q15 q31 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨3, 0, 0⟩) rfl) q99 q101
                                                                 (Cash.Proof.left0 _ _ _ _ _ q102 q103) (@Eq.refl Bool true)
                                                               have q105 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨125000, 0, 0⟩) (⟨0, 125000, 0⟩) rfl
                                                               have q106 := Cash.Proof.both _ _ _ _ _ _ _ q102 q105 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q107 := Cash.Proof.mLeaf _ _ _ (⟨198120, 0, 0⟩) (⟨1, 0, 198119⟩) (⟨1, 0, 0⟩) q20 rfl
                                                               have q108 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                                               have q109 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198119⟩) (⟨0, 3125, 4952⟩) q108 rfl
                                                               have q110 := Cash.Proof.mulL _ _ _ _ _ _ q107 q109 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q111 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 198119⟩) rfl) q110 (Cash.L.negD _ _ 1 q106 (Cash.L.packD _ _ q104))
                                                               have q112 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3125, 4952⟩) (⟨3125, 0, 4952⟩) rfl
                                                               have q113 := Cash.Proof.both _ _ _ _ _ _ _ q85 q112 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q114 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.leaf ⟨3125, 0, 4952⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q113 q111)
                                                               have q115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨4953, 0, 3124⟩) (⟨0, 4953, 3124⟩) q20 rfl
                                                               have q116 := Cash.Proof.mLeaf _ _ _ (⟨3125, 0, 4952⟩) (⟨4953, 0, 3124⟩) (⟨1, 0, 0⟩) q108 rfl
                                                               have q117 := Cash.Proof.mulL _ _ _ _ _ _ q115 q116 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q118 := Cash.Proof.hmul _ _ _ _ _ q114 (@Cash.Proof.hpos ℝ q6 (⟨4953, 0, 3124⟩) rfl) q117
                                                               have q119 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2)) q69
                                                               have q120 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q121 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (log q2⁻¹)) q120
                                                               have q122 := @Cash.Proof.aj ℝ q6 q79 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))
                                                               have q123 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q119 q121 q122) (And.right (And.right (Cash.L.Rules.inv q2)))
                                                               have q124 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ q79 _ q71 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q68 _ _ (@Eq.refl Bool true)) q39 (@Cash.Proof.azl ℝ q6 Cash.Proof.z))
                                                                 (Cash.L.packD _ _ q123)
                                                               have q125 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q71 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq q124
                                                               have q126 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q118 q125 (@Cash.Proof.right1 ℝ _ q71 _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q37 (@Cash.Proof.aj ℝ _ _ _))
                                                                 (@Cash.Proof.aj ℝ _ q71 _))
                                                               have q127 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1067994354618350313, 156249999999⟩ Cash.Proof.eps) q71
                                                               have q128 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨30815803207, 0, 3124⟩) (⟨0, 4953, 3124⟩)
                                                                 (⟨30815798254, 0, 3124⟩) rfl
                                                               have q129 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                               have q130 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1067994354618350313, 156249999999⟩ Cash.Proof.eps) q71) (Cash.Proof.node (Cash.Proof.leaf
                                                                 ⟨30815798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                 (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))))
                                                               have q131 := Cash.Proof.both _ _ _ _ _ _ _ q127 (Cash.Proof.right0 _ _ _ _ _ q128 q129) q130
                                                               have q132 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q93 q94 q97) q126 q131
                                                               have q133 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q132 (@Cash.Proof.right0 ℝ _ _ _ q79 _ _ (@Cash.Proof.right1 ℝ _ _ q71 q79 _ _ (@Cash.Proof.cLeaf ℝ _ q68 _ _
                                                                 (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q134 := @Cash.Proof.aLeaf ℝ q6 Cash.Proof.eps (⟨1067994198368350313, 0, 156249999999⟩) (⟨0, 1067994354618350313, 156249999999⟩) (⟨0, 1, 0⟩) rfl
                                                               have q135 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8
                                                               have q136 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 30815798254, 3124⟩)
                                                                 (⟨30815798254, 0, 3124⟩) rfl
                                                               have q137 := Cash.Proof.both _ _ _ _ _ _ _ q136 q40 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q138 := @Cash.Proof.azr ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q8)
                                                               have q139 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q134 q135) q137 q138
                                                               have q140 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q67 q133 q139
                                                               have q141 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q142 := Cash.Proof.both _ _ _ _ _ _ _ q11 q141 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q143 := Cash.L.negD _ _ 1 q142 (Cash.L.packD _ Cash.Proof.Kind.gt q140)
                                                               have q144 := @Cash.Proof.cLeaf ℝ q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q145 := Cash.Proof.both _ _ _ _ _ _ _ q74 q144 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q147 := fun (q5 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkOne ℝ q6 Cash.L.Rules.realLaw) q12
                                                                 (@Cash.Proof.azr ℝ q6 q10) _ 1 1 _ (@Cash.L.topD ℝ q6 q8) q13 (Cash.L.negD _ _ 2 q145 q143) q5 rfl
                                                               have q148 := @Cash.L.unpackD ℝ q6 q10 Cash.Proof.Kind.gt (Cash.L.refute _ _ q147)
                                                               let q150 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 q7)
                                                               let q151 := Cash.Proof.pre (Cash.L.Lg q150) 1 Cash.Proof.eps
                                                               let q152 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q151) q79
                                                               have q154 := @Cash.Proof.hpos ℝ q6 (⟨11898419042118350313, 0, 156249999999⟩) rfl
                                                               have q155 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11898419042118350313, 0, 156249999999⟩) (⟨11898419042118350313, 0, 156249999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q156 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨11898419042118350313, 0, 156249999999⟩) (⟨0, 343315798254, 3124⟩) q20 rfl
                                                               have q157 := Cash.Proof.mulL _ _ _ _ _ _ q155 q156 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q158 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨11898419042118350313, 0, 156249999999⟩ Cash.Proof.eps) q8
                                                               have q159 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 343315798254, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩
                                                                 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                               have q160 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨11898419042118350313, 0, 156249999999⟩ Cash.Proof.eps) q8) (Cash.Proof.node (Cash.Proof.leaf
                                                                 ⟨0, 343315798254, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                                                 (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))))
                                                               have q161 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q24 q154 q157) q66 (Cash.Proof.both _ _ _ _ _ _ _ q158 q159 q160)
                                                               have q162 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11898419042118350313, 0, 156249999999⟩) (⟨0, 11898419042118350313, 156249999999⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
                                                               have q163 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨11898419042118350313, 0, 156249999999⟩) (⟨343315803207, 0, 3124⟩) q20 rfl
                                                               have q164 := Cash.Proof.mulL _ _ _ _ _ _ q162 q163 (@Cash.Proof.aj ℝ _ _ _)
                                                               have q165 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 11898419042118350313, 156249999999⟩ Cash.Proof.eps) q71
                                                               have q166 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨343315803207, 0, 3124⟩) (⟨0, 4953, 3124⟩)
                                                                 (⟨343315798254, 0, 3124⟩) rfl
                                                               have q167 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨343315798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                                 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                 (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps)))
                                                               have q168 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 11898419042118350313, 156249999999⟩ Cash.Proof.eps) q71) (Cash.Proof.node (Cash.Proof.leaf
                                                                 ⟨343315798254, 0, 3124⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                                                 (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q2⁻¹) 1 Cash.Proof.eps))))
                                                               have q169 := Cash.Proof.both _ _ _ _ _ _ _ q165 (Cash.Proof.right0 _ _ _ _ _ q166 q167) q168
                                                               have q170 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q93 q154 q164) q126 q169
                                                               have q171 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q80 q170 (@Cash.Proof.right0 ℝ _ _ _ q79 _ _ (@Cash.Proof.right1 ℝ _ _ q71 q79 _ _ (@Cash.Proof.cLeaf ℝ _ q68 _ _
                                                                 (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                                               have q172 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q161 q171 (@Cash.Proof.both ℝ _ _ _ _ _ q8 _ q8 (@Cash.Proof.left0 ℝ _ _ q8 _ _ q8
                                                                 (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ q6 q8)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) q40
                                                                 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azr ℝ q6 q8))
                                                               have q173 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q7)
                                                               have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
                                                               have q176 := fun (q153 : Cash.L.D q150 6) => Cash.L.Product.conflict _ _ _ q174 1 1 _ (Cash.L.packD _ _ q59) (Cash.L.packD _ Cash.Proof.Kind.gt q172) q153 (@Eq.refl Bool true)
                                                               have q177 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 q4) q174
                                                               have q178 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 q7) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q179 := @Cash.Proof.ajs ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 q7))
                                                               have q180 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (Cash.Proof.normNeg _ _ _ q177 q178) q179
                                                               have q182 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre q2 1 q7) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q183 := Cash.Proof.both _ _ _ _ _ _ _ q182 q54 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               have q186 := @Cash.Proof.cLeaf ℝ q6 q151 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q187 := @Cash.Proof.cLeaf ℝ q6 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q188 := Cash.Proof.both _ _ _ _ _ _ _ q186 q187 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
                                                               let q191 := Cash.Proof.node q152 (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
                                                               have q192 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))
                                                               have q193 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                               have q194 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q151)
                                                               have q195 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q187 q194) q193 q194
                                                               have q196 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q192 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q8) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q150) q174
                                                                 (@Cash.Proof.aj ℝ q6 q71 q10) q195
                                                               have q197 := @Cash.L.weaken ℝ _ q150 1 3 rfl (Cash.L.refute _ _ q176)
                                                               have q198 := fun (q190 : Cash.L.D q191 3) => Cash.L.orClash _ _ _ _ q196 q197 q190
                                                               have q199 := @Cash.L.unpackD ℝ q6 q191 Cash.Proof.Kind.eq (Cash.L.refute _ _ q198)
                                                               have q201 := @Cash.Proof.cLeaf ℝ q6 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                               have q203 := fun (q1 : ¬q2 ≤ q2 * q4) => have q181 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q180 (Cash.Proof.negLE _ _ _ q1) :); have q185 := (fun
                                                                 (q149 : Cash.L.D q152 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q150) (@Cash.L.linkGiven ℝ _ _ q2 _ q71
                                                                 (@Cash.Proof.normAtom ℝ q6 q2) (@Cash.Proof.normAtom ℝ q6 (log q2))) (@Cash.Proof.left1 ℝ _ q150 _ _ _ q150 q75 (@Cash.Proof.azr ℝ _ q150))
                                                                 (@Cash.Proof.left1 ℝ _ _ q79 q71 _ _ (@Cash.Proof.cLeaf ℝ _ q68 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azr ℝ _ _)) _ _ 2 _ (Cash.L.refute _ _ q176) (@Cash.L.topD ℝ _ _)
                                                                 (Cash.L.negD _ _ 1 q183 (Cash.L.packD _ _ q181)) q149 rfl :); have q189 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q151) q71) Cash.Proof.Kind.gt
                                                                 (Cash.L.negD _ _ _ q188 (Cash.L.refute _ _ q185)) :); have q200 := (Cash.Proof.hadd _ _ _ _ _ q189 q199 (@Cash.Proof.right0 ℝ _ q152 _ _ _ _
                                                                 (@Cash.Proof.both ℝ _ _ q71 _ q79 _ _ _ (@Cash.Proof.cLeaf ℝ _ q151 _ _ (@Eq.refl Bool true)) q69 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (@Cash.Proof.azl ℝ _ _)) :);
                                                                 have q202 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q148 q200 q201 :); (Cash.Proof.hfalse q202 :)
                                                               exact Classical.byContradiction q203)
    have tail : 0 ≤ g^6 / k.base.L := by positivity
    unfold Kite.starting cutRate
    dsimp only [k] at bound tail ⊢
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4 _ _ _ _ _ _ _
     have q2 := @abs _ _ qi2 _ _ _ qi4 _ _ _ s
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q4 := Wing.p t * log (3 / Wing.p t) + g ^ 6 / Nat.cast t.L
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
     have q10 := fun (q1 : ¬(Wing.p t + 16 * r) * (rdLog K / 2) + 10 * Wing.p t * log (3 / Wing.p t) + stretch C q2 * q4 + 16 * r * (w + 1) ≤ Wing.p t * (rdLog K / 2) + (stretch C q2 + 11) * q4) =>
       have q8 : ((Wing.p t * (rdLog K / 2) + (stretch C q2 + 11) * q4) : ℝ) < ((Wing.p t + 16 * r) * (rdLog K / 2) + 10 * Wing.p t * log (3 / Wing.p t) + stretch C q2 * q4 + 16 * r * (w + 1)) := ((not_le.mp q1) :);
       (lt_irrefl _ (by linear_combination tail + (1 / 11) * q8 + (1 / 11) * bound + (1 / 11) * spread : (0 : ℝ) < 0) :)
     exact Classical.byContradiction q10)

end Studio
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
