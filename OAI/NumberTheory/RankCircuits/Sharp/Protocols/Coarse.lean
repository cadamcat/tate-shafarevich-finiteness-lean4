-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.CoarseShape
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Perturb
public import OAI.NumberTheory.RankCircuits.Sharp.LP.Solution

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

open Filter Analytic

/-- Protocol environment over one field. -/
structure Studio (P : Setup F S) (ι : K →+* F) (C : ℝ) : Prop where
  abs : 1 ≤ C
  gates : ∃ D : ℝ, 1 ≤ D ∧ Encoder.Gates P ι C D

namespace Studio
variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Harvest P] [Gaussian P] [Destruction P]
variable {ι : K →+* F} {C : ℝ} (s : Studio P ι C)
include s

theorem reach_coarse :
    ∃ E : ℝ, ∀ᶠ t : ℝ in atTop, ∀ k : Kite, Shape k t →
      exp (t/10) ≤ k.base.L → log k.base.L ≤ t →
      LP.Reach (k.region P ι) (E*t) (exp (-10*t)) := by
  obtain ⟨D,d,g⟩ := s.gates
  obtain ⟨A,a,b,fee⟩ : ∃ A : ℝ, 10000*C ≤ A ∧ 100*(D+rdLog K+20) ≤ A ∧
      2*Plan.premium K C D ≤ A :=
    ⟨max _ (max _ _),le_max_left ..,le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_right ..)⟩
  obtain ⟨E,_,c⟩ := LP.solution.coarse A (by (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 qi3 qi4 _ _ _ _ _ _
                                              have q5 := fun (q1 : ¬1 ≤ A) => have q2 : (A : ℝ) < 1 := ((not_le.mp q1) :); have q3 : (1 : ℝ) ≤ C := ((@abs _ _ qi2 _ _ _ qi4 _ _ _ s) :);
                                                (lt_irrefl _ (by linear_combination q2 + 10000 * q3 + a : (0 : ℝ) < 0) :)
                                              exact Classical.byContradiction q5))
  refine ⟨E,?_⟩
  filter_upwards [c] with t h k shape large small
  refine h _ large _ _ _ k.starting_nonneg
    (k.starting_bound.trans (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 _ _ _ _ _ _ _
                                 have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 28)
                                 have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                 have q9 := fun (q1 : ¬rdLog K + 30 ≤ A * t) => have q3 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q5 : (10 : ℝ) ≤ t := ((Shape.large shape) :);
                                   have q6 : (0 : ℝ) ≤ (rdLog K) := ((@rdLog_nonneg _ _ qi2) :); have q7 : ((A * t) : ℝ) < (rdLog K + 30) := ((not_le.mp q1) :);
                                   (lt_irrefl _ (by linear_combination (1 / 10) * (mul_nonneg (le_of_lt (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 2100) (by norm_num : (0 : ℝ) < 1)) (mul_nonneg
                                                      (by norm_num : (0 : ℝ) ≤ 100) (sub_nonneg.mpr q3))) (add_nonneg (sub_nonneg.mpr b) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) (sub_nonneg.mpr d)))))
                                                      (sub_nonneg.mpr q5)) + (999 / 10) * q6 + (1 / 10) * q7 + b + 100 * d : (0 : ℝ) < 0) :)
                                 exact Classical.byContradiction q9)))
    (k.lag_pos d) (shape.lag_bound d b small) (k.seed g.seed d)
    (k.hard g s.abs d a _ (fun u hu => .inr ?_))
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 _ _ _ _ _ _ _
   let q2 := Plan.premium K C D
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : ℝ := Nat.cast k.base.L
   let q5 := log q4
   let q7 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
   let q8 := Cash.Proof.pre q5 1 Cash.Proof.eps
   let q9 := Cash.Proof.pre q2 1 q8
   let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
   let q11 := Cash.Proof.pre q2 1 Cash.Proof.eps
   let q12 := Cash.Proof.pre t 1 q11
   let q13 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
   have q14 := Cash.Proof.preL t _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
   have q16 := Cash.Proof.preR q2 _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q8)
   have q17 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q16 rfl
   let q18 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
   let q19 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
   have q20 := Cash.Proof.mulL _ _ _ _ _ _ q15 q17 (@Cash.Proof.ajs ℝ q7 q18 q19)
   have q21 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q22 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q5) q21
   let q23 := Cash.Proof.pre t 1 Cash.Proof.eps
   let q24 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q25 := Cash.Proof.leaf ⟨0, 1, 0⟩ q8
   have q26 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 t) q22 (@Cash.Proof.aj ℝ q7 q24 q25)
   have q27 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q26 small
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
   have q30 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q8)
   have q31 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q30 rfl
   have q32 := Cash.Proof.preR u _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q11)
   have q33 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
   let q34 := Cash.Proof.pre u 1 q11
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ q34
   have q36 := @Cash.Proof.ajs ℝ q7 q35 (Cash.Proof.leaf ⟨1, 0, 1⟩ q9)
   let q38 := Cash.Proof.pre u 1 Cash.Proof.eps
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ q38
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   have q42 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl)
   let q44 := Cash.Proof.pre q4 1 Cash.Proof.eps
   let q45 := Cash.Proof.leaf ⟨0, 1, 0⟩ q44
   have q47 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q48 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) q47
   have q49 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q7) q48 (@Cash.Proof.azl ℝ q7 q45)
   let q52 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
   have q53 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normAtom ℝ q7 q5)
   let q55 : ℝ := Cash.Proof.pre (Nat.cast k.base.m) 1 Cash.Proof.eps
   let q56 := Cash.Proof.leaf ⟨1, 0, 0⟩ q55
   have q57 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q58 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q7 q56)
   have q59 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normOne ℝ q7) q59
   have q61 := @Cash.Proof.ajs ℝ q7 q56 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have q62 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast k.base.m)) q60 q61
   have q63 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q62 (And.left (mL k.base))
   have q64 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := Cash.Proof.both _ _ _ _ _ _ _ q57 q64 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q66 := @Cash.Proof.cLeaf ℝ q7 q55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q67 := Cash.Proof.both _ _ _ _ _ _ _ q59 q66 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q68 := Cash.L.negD _ _ 6 q67 (Cash.L.negD _ _ 5 q65 (Cash.L.packD _ _ q63))
   have q70 := fun (q54 : Cash.L.D q56 (nat_lit 6)) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q56) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q58 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q54 q42 q68
     (@Cash.L.topD ℝ _ _) rfl
   have q71 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ q52 _ _ (@Cash.Proof.normAtom ℝ q7 q4) (@Cash.Proof.normNeg ℝ _ _ q56 _ (@Cash.Proof.normAtom ℝ q7 (Nat.cast k.base.m)) q64)
     (@Cash.Proof.ajs ℝ _ q52 _)) (Lm k.base)
   have q72 := Cash.L.negD _ _ 5 (@Cash.Proof.both ℝ _ _ q52 q56 q45 _ _ _ q66 q47 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) (Cash.L.packD _ _ q71)
   have q73 := @Cash.Proof.cLeaf ℝ q7 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q74 := @Cash.Proof.left1 ℝ _ q56 q45 q52 Cash.Proof.z q56 q73 (@Cash.Proof.azr ℝ q7 q56)
   have q75 := @Cash.Proof.cLeaf ℝ q7 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q56) 1 Cash.Proof.eps)
   have q77 := Cash.Proof.left1 _ _ _ _ _ q75 (@Cash.Proof.azr ℝ q7 q76)
   have q79 := fun (q51 : Cash.L.D q52 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q56) q53 q74 q77 _ _ 6 _ (Cash.L.refute _ _ q70) q51 q72 (@Cash.L.topD ℝ q7 (Cash.Proof.node q76 q25))
     (@Eq.refl Bool true)
   have q80 := @Cash.L.weaken ℝ _ q52 1 3 rfl (Cash.L.refute _ _ q79)
   have q82 := fun (q46 : q4 = 0) => have q50 := (@Cash.Proof.certify ℝ _ Cash.Proof.Kind.eq q4 0 q45 q49 q46 :); have q81 := (Cash.L.intersect _ 4 3 (Cash.L.packD _ _ q50) (Cash.L.negD _ _ _ q47 q80) :); (Cash.L.botD _ q81 :)
   have q87 := fun (q43 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q45) 1) => have q86 := (fun (q83 : 1 ≤ q4) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ q52 _ _
     (@Cash.Proof.normAtom ℝ q7 q4) q60 (@Cash.Proof.ajs ℝ _ q52 _)) q83 :); have q85 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q84) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ _ q45 _ q52 _ _ _ q59 q73
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q43) :); (Cash.L.botD _ q85 :) :); (Or.elim (Cash.L.Rules.natGap k.base.L) q82 q86 :)
   have q88 := Cash.Proof.both _ _ _ _ _ _ _ q59 q73 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q90 := fun (q40 : Cash.L.D q41 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven ℝ _ _ q4 _ q41 (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normAtom ℝ q7 q5)) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw)
     (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ q7 q41) _ 1 5 _ (@Cash.L.topD ℝ _ _) q42 (Cash.L.negD _ _ _ q88 (Cash.L.refute _ _ q87)) q40 rfl
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
   have q92 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q94 := Cash.Proof.pre A 1 Cash.Proof.eps
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ q94
   have q96 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q97 := Cash.Proof.left1 _ _ _ _ _ q96 (@Cash.Proof.azr ℝ q7 q39)
   let q99 := Cash.Proof.pre C 1 Cash.Proof.eps
   let q100 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q99
   have q101 := Cash.Proof.left1 _ _ _ _ _ q96 (@Cash.Proof.azr ℝ q7 q100)
   have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q99) rfl
   let q104 := Cash.Proof.leaf ⟨1, 0, 0⟩ q99
   have q105 := Cash.Proof.left0 _ _ _ _ _ q57 (@Cash.Proof.azl ℝ q7 q104)
   have q106 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q107 := Cash.Proof.both _ _ _ _ _ _ _ q59 q106 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q108 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q109 := Cash.Proof.both _ _ _ _ _ _ _ q57 q108 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q110 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ C _ q104 _ _ (@Cash.Proof.normAtom ℝ _ C) q60 (@Cash.Proof.ajs ℝ _ q104 _)) (@abs _ _ qi2 _ _ _ qi4 _ _ _ s)
   have q111 := Cash.L.negD _ _ 6 q107 (Cash.L.negD _ _ 5 q109 (Cash.L.packD _ _ q110))
   have q113 := fun (q103 : Cash.L.D q104 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q104) (@Cash.L.linkOne ℝ q7 Cash.L.Rules.realLaw) q105 (@Cash.Proof.azr ℝ _ _) _ 1 5 _ q103 q42 q111
     (@Cash.L.topD ℝ _ _) rfl
   have q114 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨10000, 0, 0⟩) rfl) q102 (Cash.L.refute _ _ q113)
   have q115 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
   have q116 := @Cash.Proof.cLeaf ℝ q7 q94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q117 := Cash.Proof.both _ _ _ _ _ _ _ q115 q116 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q118 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q99) rfl
   have q119 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 10000) (@Cash.Proof.normAtom ℝ q7 C) q118
   have q120 := @Cash.Proof.cLeaf ℝ q7 q99 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q121 := @Cash.Proof.ajs ℝ q7 q95 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q99)
   have q122 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 A) (Cash.Proof.normNeg _ _ _ q119 q120) q121
   have q123 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q122 a
   have q124 := Cash.Proof.mLeaf _ _ _ (⟨10000, 0, 0⟩) (⟨1, 0, 9999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q99) rfl
   have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9999⟩) (⟨0, 1, 9999⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
   have q126 := @Cash.Proof.aj ℝ q7 q104 (Cash.Proof.leaf ⟨0, 1, 9999⟩ q94)
   have q127 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q124 q125 q126) (Cash.L.negD _ _ 5 q117 (Cash.L.packD _ _ q123))
   have q128 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9999⟩) (⟨10000, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q7 q94) rfl
   have q129 := @Cash.Proof.aj ℝ q7 q100 (Cash.Proof.leaf ⟨0, 1, 0⟩ q94)
   have q130 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q102 q128 q129) q127
   let q131 := Cash.Proof.pre (Cash.L.Lg q95) 1 Cash.Proof.eps
   have q132 := @Cash.Proof.cLeaf ℝ q7 q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q133 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q100) 1 Cash.Proof.eps)
   have q134 := Cash.Proof.left1 _ _ _ _ _ q132 (@Cash.Proof.azr ℝ q7 q133)
   have q135 := @Cash.L.topD ℝ q7 (Cash.Proof.node q133 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131))
   have q137 := fun (q98 : Cash.L.D q95 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q100) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q95) q101 q134 _ _ _ _ q114 q98 q130 q135 (@Eq.refl Bool true)
   have q138 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ u A q39 _ _ (@Cash.Proof.normAtom ℝ _ u) (@Cash.Proof.normNeg ℝ _ A q95 _ (@Cash.Proof.normAtom ℝ q7 A) q116) (@Cash.Proof.aj ℝ _ q39 _)) hu
   let q139 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
   have q140 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q139)
   have q141 := @Cash.Proof.cLeaf ℝ q7 q131 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q142 := @Cash.Proof.cLeaf ℝ q7 q139 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q139
   have q144 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q131) q143 (Cash.Proof.leaf ⟨0, 1, 0⟩ q131) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) Cash.Proof.z Cash.Proof.z Cash.Proof.z q141 q142 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q145 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q131) q143)
   have q147 := fun (q93 : Cash.L.D q39 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q95) q97 (Cash.Proof.left0 _ _ _ _ _ q132 q140) _ _ 5 7 q93
     (Cash.L.refute _ _ q137) (Cash.L.packD _ _ q138) (Cash.L.negD _ _ _ q144 q145) (@Eq.refl Bool true)
   have q148 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q91 (Cash.L.negD _ _ _ q92 (Cash.L.refute _ _ q147))
   have q149 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)
   have q150 := @Cash.Proof.cLeaf ℝ q7 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q151 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) q41 (Cash.Proof.leaf ⟨0, 2, 0⟩ q38) Cash.Proof.z q41 q150 (@Cash.Proof.azl ℝ q7 q41)
   let q152 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q38)) 1 Cash.Proof.eps
   have q153 := @Cash.Proof.cLeaf ℝ q7 q152 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q154 := Cash.Proof.pre (Cash.L.Lg q41) 1 Cash.Proof.eps
   have q155 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q154)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q38) rfl
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q8) rfl
   have q158 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) q41
   have q160 := @Cash.Proof.cLeaf ℝ q7 q152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q161 := @Cash.Proof.cLeaf ℝ q7 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q162 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q154) (Cash.Proof.leaf ⟨0, 1, 0⟩ q152) (Cash.Proof.leaf ⟨1, 0, 0⟩ q154) Cash.Proof.z Cash.Proof.z Cash.Proof.z q160 q161
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q163 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q152) (Cash.Proof.leaf ⟨0, 1, 0⟩ q154))
   have q165 := fun (q37 : Cash.L.D (Cash.Proof.node q39 (Cash.Proof.leaf ⟨1, 0, 1⟩ q8)) 6) => have q159 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q156 q157 q158) q37 :);
     (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q41) (Cash.L.linkNeg _ _ _ q149 q150) q151 (Cash.Proof.left0 _ _ _ _ _ q153 q155) _ _ _ 7 (Cash.L.refute _ _ q90) q148 q159 (Cash.L.negD _ _ _ q162 q163)
        (@Eq.refl Bool true) :)
   let q167 := Cash.Proof.leaf ⟨2, 0, 0⟩ q34
   let q168 := Cash.Proof.node q10 q167
   let q169 := Cash.Proof.pre A 1 q23
   have q170 := @Cash.Proof.cLeaf ℝ q7 q169 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q171 := Cash.Proof.pre A 1 q38
   have q172 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q173 := @Cash.Proof.left1 ℝ _ q167 (Cash.Proof.leaf ⟨0, 1, 0⟩ q171) (Cash.Proof.leaf ⟨1, 0, 0⟩ q171) Cash.Proof.z q167 q172 (@Cash.Proof.azr ℝ q7 q167)
   have q174 := Cash.Proof.both _ _ _ _ _ _ _ q170 q173 (@Cash.Proof.azl ℝ q7 q167)
   have q175 := Cash.Proof.left1 _ _ _ _ _ q174 (@Cash.Proof.aj ℝ q7 q10 q167)
   let q177 := Cash.Proof.leaf ⟨1, 0, 0⟩ q169
   let q178 := Cash.Proof.node q177 (Cash.Proof.leaf ⟨1, 0, 0⟩ q171)
   have q179 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q38)
   have q180 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q179 rfl
   have q181 := Cash.Proof.preL A _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q23)
   have q182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q181 rfl
   have q183 := Cash.Proof.mulR _ _ _ _ _ _ q180 q182 (@Cash.Proof.ajs ℝ _ _ q177)
   have q185 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q186 := Cash.Proof.left1 _ _ _ _ _ q185 (@Cash.Proof.azr ℝ q7 q39)
   have q188 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   have q189 := Cash.Proof.left0 _ _ _ _ _ q188 (@Cash.Proof.azl ℝ q7 q24)
   have q190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q191 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨10, 0, 0⟩) rfl) q190 q42
   have q192 := @Cash.Proof.cLeaf ℝ q7 q23 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ q59 q192 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q194 := Cash.Proof.both _ _ _ _ _ _ _ q188 q185 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q195 := @Cash.Proof.cLeaf ℝ q7 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have q196 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q7 10) q195
   have q197 := @Cash.Proof.ajs ℝ q7 q24 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
   have q198 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 t) q196 q197
   have q199 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q198 (Shape.large shape)
   have q200 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q201 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
   have q202 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q23)
   have q203 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q200 q201 q202) (Cash.L.negD _ _ 5 q194 (Cash.L.packD _ _ q199))
   have q204 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q205 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q23) rfl
   have q206 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q24
   have q207 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q7 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q204 q205 q206) (Cash.L.negD _ _ _ q193 q203)
   have q208 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q210 := Cash.Proof.pre (Cash.L.Lg q24) 1 Cash.Proof.eps
   have q211 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q212 := Cash.Proof.both _ _ _ _ _ _ _ q209 q211 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q213 := Cash.Proof.both _ _ _ _ _ _ _ q212 q208 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q214 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q210)) (Cash.Proof.leaf
     ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
   have q215 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q216 := @Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
   have q217 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 Cash.Proof.eps) rfl
   have q218 := Cash.L.assemble _ _ _ _ _ _ q215 q216 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q7 (⟨5, 0, 0⟩) rfl) q217 (@Cash.Proof.ajs ℝ _ _ _)
   have q219 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.cLeaf ℝ q7 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q221 := Cash.Proof.leaf ⟨1, 0, 0⟩ q210
   have q222 := Cash.Proof.left0 _ _ _ _ _ q220 (@Cash.Proof.azl ℝ q7 q221)
   have q223 := Cash.Proof.both _ _ _ _ _ _ _ q222 q219 (@Cash.Proof.azr ℝ q7 q221)
   have q225 := fun (q187 : Cash.L.D q24 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q24) q218 q189 q223 _ _ _ 7 q187 q191 q207 (Cash.L.negD _ _ _ q213 q214) (@Eq.refl Bool true)
   have q226 := Cash.L.linkNeg _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q24) q185
   have q227 := @Cash.Proof.cLeaf ℝ q7 q210 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q228 := @Cash.Proof.both ℝ _ q221 q143 (Cash.Proof.leaf ⟨0, 1, 0⟩ q210) (Cash.Proof.leaf ⟨1, 0, 0⟩ q139) Cash.Proof.z Cash.Proof.z Cash.Proof.z q227 q142 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q229 := Cash.L.negD _ _ _ q228 (@Cash.L.topD ℝ q7 (Cash.Proof.node q221 q143))
   have q231 := fun (q184 : Cash.L.D (Cash.Proof.node q39 q24) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q39) q226 q186 (Cash.Proof.left0 _ _ _ _ _ q211 q140) _ 2 _ 7 (Cash.L.refute _ _ q147)
     (Cash.L.negD _ _ _ q185 (Cash.L.refute _ _ q225)) q184 q229 (@Eq.refl Bool true)
   have q233 := fun (q176 : Cash.L.D q178 6) => Cash.L.Product.conflict _ _ _ q183 _ _ _ (Cash.L.refute _ _ q137) (Cash.L.refute _ _ q231) q176 rfl
   have q234 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q32 rfl
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q30 rfl
   have q236 := Cash.Proof.mulR _ _ _ _ _ _ q234 q235 (@Cash.Proof.ajs ℝ q7 q167 q10)
   have q237 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q38) rfl
   have q238 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 u) q237
   have q239 := Cash.Proof.normAdd _ _ _ _ _ q238 (@Cash.Proof.normAtom ℝ q7 q5) q158
   have q240 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 q2) q239 q236
   have q241 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 A) (@Cash.Proof.normAdd ℝ _ t u q24 q39 _ (@Cash.Proof.normAtom ℝ q7 t) (@Cash.Proof.normAtom ℝ q7 u) (@Cash.Proof.ajs ℝ _ q24 q39)) q183
   have q242 := @Cash.Proof.cLeaf ℝ q7 q169 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q243 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q244 := Cash.Proof.both _ _ _ _ _ _ _ q242 q243 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q245 := Cash.Proof.normSub _ _ _ _ _ q240 (Cash.Proof.normNeg _ _ _ q241 q244) (@Cash.Proof.left1 ℝ _ q10 q167 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q167 _ _ (@Cash.Proof.aj ℝ _ q167 _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q10 _))
   let q247 := Cash.Proof.pre (Cash.L.Lg q178) 1 Cash.Proof.eps
   have q248 := @Cash.Proof.cLeaf ℝ q7 q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q249 := Cash.Proof.pre (Cash.L.Lg q168) 1 Cash.Proof.eps
   have q250 := @Cash.Proof.azl ℝ q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q249)
   have q251 := @Cash.Proof.cLeaf ℝ q7 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q252 := @Cash.Proof.cLeaf ℝ q7 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q253 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ q249) (Cash.Proof.leaf ⟨0, 1, 0⟩ q247) (Cash.Proof.leaf ⟨1, 0, 0⟩ q249) Cash.Proof.z Cash.Proof.z Cash.Proof.z q251 q252
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q254 := @Cash.L.topD ℝ q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ q249))
   have q257 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q7 q9) rfl
   have q258 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q34) rfl
   have q259 := Cash.Proof.mulL _ _ _ _ _ _ q257 q258 (@Cash.Proof.aj ℝ _ _ q35)
   have q265 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q267 := @Cash.Proof.both ℝ _ q10 q13 q19 q18 Cash.Proof.z Cash.Proof.z Cash.Proof.z q265 q266 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   let q270 := Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 10, 0⟩ q11)
   have q271 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q7 q12) (@Eq.refl Bool true)
   have q272 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
   let q273 := Cash.Proof.leaf ⟨0, 1, 9⟩ q12
   have q274 := Cash.Proof.mulL _ _ _ _ _ _ q271 q272 (@Cash.Proof.aj ℝ q7 q273 q29)
   have q275 := @Cash.Proof.cLeaf ℝ q7 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q276 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
   let q277 := Cash.Proof.leaf ⟨10, 0, 0⟩ q11
   have q278 := @Cash.Proof.both ℝ _ q18 (Cash.Proof.leaf ⟨0, 10, 0⟩ q11) q13 q277 Cash.Proof.z Cash.Proof.z Cash.Proof.z q275 q276 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q280 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q11) rfl
   have q281 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨1, 0, 0⟩) (⟨0, 1, 9⟩) q14 rfl
   have q282 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q23) q29 q29 q273 (Cash.Proof.node q273 q29) q280 q281 (@Cash.Proof.ajs ℝ q7 q29 q273)
   have q287 := Cash.Proof.preR A _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q38)
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q287 rfl
   have q289 := Cash.Proof.preL u _ _ _ 1 (@Cash.Proof.epsL ℝ q7 q11)
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q289 rfl
   have q291 := Cash.Proof.mulR _ _ _ _ _ _ q288 q290 (@Cash.Proof.ajs ℝ _ _ _)
   have q292 := Cash.Proof.preR A _ _ _ 1 (@Cash.Proof.epsR ℝ q7 q23)
   have q293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 rfl
   have q294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) q14 rfl
   let q295 := Cash.Proof.leaf ⟨0, 2, 0⟩ q12
   have q296 := Cash.Proof.mulR _ _ _ _ _ _ q293 q294 (@Cash.Proof.ajs ℝ q7 q177 q295)
   let q297 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q34) (Cash.Proof.leaf ⟨1, 0, 0⟩ q171)
   let q298 := Cash.Proof.node q295 q177
   have q299 := Cash.Proof.mulL _ _ _ _ _ _ q291 q296 (@Cash.Proof.ajs ℝ q7 q297 q298)
   have q300 := @Cash.Proof.cLeaf ℝ q7 q11 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q301 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q7 q11) rfl
   have q302 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q7 2) (@Cash.Proof.normAtom ℝ q7 q2) q301
   have q303 := @Cash.Proof.aj ℝ q7 q95 (Cash.Proof.leaf ⟨0, 2, 0⟩ q11)
   have q304 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q7 A) (Cash.Proof.normNeg _ _ _ q302 q300) q303
   have q305 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q304 fee
   have q306 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q12) rfl
   have q307 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q169) rfl
   have q308 := @Cash.Proof.mulL ℝ _ q13 (Cash.Proof.leaf ⟨1, 0, 1⟩ q169) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) q295 q177 q298 q306 q307 (@Cash.Proof.aj ℝ q7 q295 q177)
   have q309 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q7 q34) rfl
   have q310 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q171) rfl
   have q311 := Cash.Proof.mulL _ _ _ _ _ _ q309 q310 (@Cash.Proof.aj ℝ _ _ _)
   have q312 := Cash.Proof.mulL _ _ _ _ _ _ q308 q311 (@Cash.Proof.aj ℝ q7 q298 q297)
   have q313 := @Cash.Proof.cLeaf ℝ q7 q169 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q314 := Cash.Proof.both _ _ _ _ _ _ _ q275 q313 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q315 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q316 := @Cash.Proof.cLeaf ℝ q7 q171 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
   have q317 := Cash.Proof.both _ _ _ _ _ _ _ q315 q316 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q318 := Cash.Proof.both _ _ _ _ _ _ _ q314 q317 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q321 := fun (q286 : Cash.L.D (Cash.Proof.node (Cash.Proof.node q18 (Cash.Proof.leaf ⟨0, 1, 1⟩ q169)) (Cash.Proof.node q35 (Cash.Proof.leaf ⟨0, 1, 1⟩ q171))) 1) => have q319 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q7
     (⟨2, 0, 0⟩) rfl) q312 (Cash.L.negD _ _ _ q318 q286) :); (Cash.L.Product.conflict _ _ _ q299 _ 5 _ (Cash.L.refute _ _ q231) (Cash.L.packD _ _ q305) q319 rfl :)
   have q322 := @Cash.L.unpackD ℝ q7 (Cash.Proof.node (Cash.Proof.node q13 (Cash.Proof.leaf ⟨1, 0, 1⟩ q169)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q34) (Cash.Proof.leaf ⟨1, 0, 1⟩ q171))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q318
     (Cash.L.refute _ _ q321))
   have q323 := Cash.Proof.hmul _ _ _ _ _ q322 (@Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl) q312
   have q325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ q7 q11) rfl
   let q327 := Cash.Proof.node q167 (Cash.Proof.leaf ⟨0, 1, 0⟩ q171)
   let q328 := Cash.Proof.node q327 q277
   have q329 := @Cash.Proof.aj ℝ q7 (Cash.Proof.leaf ⟨0, 1, 0⟩ q169) q328
   have q330 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q7 q327 q277) q329
   have q331 := @Cash.Proof.aj ℝ q7 q10 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q169) q328)
   have q333 := @Cash.Proof.cLeaf ℝ q7 q34 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q334 := Cash.Proof.both _ _ _ _ _ _ _ q333 q243 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q335 := Cash.Proof.right0 _ _ _ _ _ q334 (@Cash.Proof.azl ℝ q7 q277)
   have q336 := @Cash.Proof.left1 ℝ _ q295 q177 (Cash.Proof.leaf ⟨0, 1, 0⟩ q169) Cash.Proof.z q295 q242 (@Cash.Proof.azr ℝ q7 q295)
   have q337 := Cash.Proof.both _ _ _ _ _ _ _ q336 q335 (@Cash.Proof.aj ℝ q7 q295 q277)
   have q338 := Cash.Proof.right1 _ _ _ _ _ q337 (@Cash.Proof.aj ℝ _ q10 _)
   have q341 := @Cash.Proof.cLeaf ℝ q7 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q342 := Cash.Proof.both _ _ _ _ _ _ _ q341 q275 (@Cash.Proof.azl ℝ q7 Cash.Proof.z)
   have q344 := fun (q1 : ¬q2 * (2 * u + q5) ≤ A * (t + u)) => have q246 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q245 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q256 := (fun (q166 : Cash.L.D q168 6) =>
     Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q168) (@Cash.L.linkAtom ℝ q7 Cash.L.Rules.realLaw q178) q175 (Cash.Proof.left0 _ _ _ _ _ q248 q250) _ _ 1 7 q166 (Cash.L.refute _ _ q233)
     (Cash.L.packD _ _ q246) (Cash.L.negD _ _ _ q253 q254) (@Eq.refl Bool true) :); have q260 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 1⟩) rfl) q259 (Cash.L.refute _ _ q256) :); have q262 := (fun (q28 : Cash.L.D q29 6) =>
     Cash.L.Product.conflict _ _ _ (Cash.Proof.mulR _ _ _ _ _ _ q33 q31 q36) _ _ _ q28 (Cash.L.refute _ _ q165) q260 rfl :); have q264 := (fun (q6 : Cash.L.D (Cash.Proof.node q10 q13) 1) => Cash.L.Product.conflict _ _ _ q20 5 _ 2
     (Cash.L.packD _ _ q27) (Cash.L.refute _ _ q262) (@Cash.L.negD ℝ _ _ _ 1 (@Cash.Proof.both ℝ _ q10 q13 q19 q18 _ _ _ (@Cash.Proof.cLeaf ℝ _ q9 _ _ (@Eq.refl Bool true)) (@Cash.Proof.cLeaf ℝ _ q12 _ _ (@Eq.refl Bool true))
     (@Cash.Proof.azl ℝ q7 Cash.Proof.z)) q6) rfl :); have q268 := (@Cash.L.unpackD ℝ q7 (Cash.Proof.node q19 q18) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q267 (Cash.L.refute _ _ q264)) :); have q284 := (fun (q269 : Cash.L.D q270 2) =>
     have q279 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q7 (⟨1, 0, 9⟩) rfl) q274 (Cash.L.negD _ _ _ q278 q269) :); (Cash.L.Product.conflict _ _ _ q282 _ _ _ q203 (Cash.L.refute _ _ q262) q279 (@Eq.refl Bool true) :) :);
     have q285 := (@Cash.L.unpackD ℝ q7 q270 Cash.Proof.Kind.ge (Cash.L.refute _ _ q284) :); have q324 := (@Cash.L.unpackD ℝ q7 q29 Cash.Proof.Kind.gt (Cash.L.refute _ _ q262) :);
     have q326 := (@Cash.Proof.hmul ℝ _ Cash.Proof.Kind.gt Cash.Proof.Kind.gt q29 (Cash.Proof.leaf ⟨10, 0, 0⟩ Cash.Proof.eps) q277 q324 (@Cash.Proof.hpos ℝ q7 (⟨10, 0, 0⟩) rfl) q325 :);
     have q332 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q246)) q326 (Cash.Proof.left1 _ _ _ _ _ q330 q331) :);
     have q339 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q323 q332 q338 :); have q340 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q285 q339 (@Cash.Proof.right1 ℝ _ q10 _ q270 q13 _
     (@Cash.Proof.both ℝ _ q18 _ q295 q277 q13 _ q13 (@Cash.Proof.aLeaf ℝ _ q12 _ _ _ (@Eq.refl Bool true)) q276 (@Cash.Proof.azr ℝ _ q13)) (@Cash.Proof.aj ℝ _ q10 q13)) :);
     have q343 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q268 q340 q342 :); (Cash.Proof.hfalse q343 :)
   exact Classical.byContradiction q344)

theorem coarse : Coarse P ι := by
  obtain ⟨E,r⟩ := s.reach_coarse
  refine ⟨E,?_⟩
  filter_upwards [r,eventually_ge_atTop 10,eventually_ge_atTop (log (dimℚ K))]
    with t h ht deg m dy lo hi
  obtain ⟨k,f,eq,l⟩ := shape ht (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                     let q3 : ℝ := Cash.Proof.pre (Nat.cast m) 1 Cash.Proof.eps
                                     have q4 := @Cash.L.linkAtom ℝ q2 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                     have q5 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q2) (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q6 := @Cash.Proof.azr ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                     have q7 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q5 q6
                                     have q8 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q7 (@Cash.Rules.natNonneg ℝ q2 m)
                                     have q9 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q10 := @Cash.Proof.cLeaf ℝ q2 q3 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q10
                                     have q12 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨0, 1, 0⟩ q3)
                                     have q13 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normNatZero ℝ q2) q11 q12
                                     have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ q2)
                                       (@Cash.Proof.azl ℝ q2 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (0.4 * t)))
                                     have q18 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q19 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (0.4 * t))) q18
                                     have q20 := @Cash.Proof.ajs ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps))
                                     have q21 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q2 (Nat.cast m)) q19 q20
                                     have q22 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q21 lo
                                     have q23 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q24 := Cash.Proof.both _ _ _ _ _ _ _ q23 q10 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q25 := Cash.Proof.both _ _ _ _ _ _ _ q18 q9 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q26 := Cash.L.negD _ _ 6 q25 (Cash.L.negD _ _ 5 q24 (Cash.L.packD _ _ q22))
                                     have q27 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q2 (rexp (0.4 * t))) (@Cash.Proof.normAtom ℝ _ _)
                                     have q28 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)
                                     have q29 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp (0.4 * t))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q30 := @Cash.Proof.azl ℝ q2 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 Cash.Proof.eps))
                                     have q31 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (log (rexp (0.4 * t))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q32 := @Cash.Proof.cLeaf ℝ q2 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ q3)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q33 := Cash.Proof.both _ _ _ _ _ _ _ q31 q32 (@Cash.Proof.azl ℝ q2 Cash.Proof.z)
                                     have q34 := @Cash.L.topD ℝ q2 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (0.4 * t))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                       ⟨1, 0, 0⟩ q3)) 1 Cash.Proof.eps)))
                                     have q36 := fun (q1 : ¬0 < m) => have q14 := (@Cash.Proof.sendCmp ℝ q2 ℕ (Cash.embeddingNat ℝ) Cash.Proof.Kind.ge m 0 (Cash.Proof.negLT _ _ _ q1) :); have q15 := (Cash.L.packD _ _
                                       (Cash.Proof.certify _ _ _ _ q13 q14) :); have q16 := (Cash.L.intersect _ 5 6 (Cash.L.packD _ _ q8) (Cash.L.negD _ _ 5 q9 q15) :);
                                       (Cash.L.OrderBox.conflict _ _ _ _ _ _ q4 q27 (Cash.Proof.left0 _ _ _ _ _ q23 q28) (Cash.Proof.left0 _ _ _ _ _ q29 q30) _ 1 5 7 q16 (Cash.L.packD _ _ q17) q26 (Cash.L.negD _ _ _ q33 q34)
                                          (@Eq.refl Bool true) :)
                                     exact Classical.byContradiction q36)) dy
  subst m
  rw [←l] at lo hi
  have small : log k.base.L ≤ t := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := log (Nat.cast k.base.L)
                                       let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                       let q5 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)
                                       let q6 := Cash.Proof.pre (rexp (t / 2)) 1 Cash.Proof.eps
                                       let q7 := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)) 1 Cash.Proof.eps
                                       let q8 := Cash.Proof.leaf ⟨0, 1, 0⟩ q7
                                       let q11 := Cash.Proof.pre t 1 Cash.Proof.eps
                                       let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                       have q13 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q14 := Cash.Proof.left1 _ _ _ _ _ q13 (@Cash.Proof.azr ℝ q4 q5)
                                       have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q17 := Cash.Proof.left0 _ _ _ _ _ q16 (@Cash.Proof.azl ℝ q4 q12)
                                       have q18 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q19 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                       have q20 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q18 q19
                                       have q21 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q22 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                       have q23 := Cash.Proof.both _ _ _ _ _ _ _ q21 q22 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q24 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q25 := Cash.Proof.both _ _ _ _ _ _ _ q16 q24 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q26 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                       have q27 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q26
                                       have q28 := @Cash.Proof.ajs ℝ q4 q12 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                       have q29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q27 q28
                                       have q30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q29 ht
                                       have q31 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q32 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                       have q33 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q11)
                                       have q34 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q31 q32 q33) (Cash.L.negD _ _ 5 q25 (Cash.L.packD _ _ q30))
                                       have q35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q36 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                       have q37 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q12
                                       have q38 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q35 q36 q37) (Cash.L.negD _ _ _ q23 q34)
                                       have q39 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q40 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q41 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q42 := Cash.Proof.both _ _ _ _ _ _ _ q40 q41 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q43 := Cash.Proof.both _ _ _ _ _ _ _ q42 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q44 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                         ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                       have q46 := fun (q15 : Cash.L.D q12 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q12) (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _)
                                         (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.ajs ℝ _ _ _)) q17
                                         (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                         (@Cash.Proof.azr ℝ _ _)) _ _ _ 7 q15 q20 q38 (Cash.L.negD _ _ _ q43 q44) rfl
                                       have q48 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps))
                                       have q49 := @Cash.L.topD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q5) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                                         (Cash.L.Lg q12) 1 Cash.Proof.eps)))
                                       have q55 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (@Cash.Rules.natNonneg ℝ q4 k.base.L)
                                       have q57 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 q6) rfl
                                       have q58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q4 2) (@Cash.Proof.normAtom ℝ q4 (rexp (t / 2))) q57
                                       have q59 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q60 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k.base.L)) q59
                                       have q61 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps))
                                       have q62 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q58 q60 q61) hi
                                       have q63 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q64 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                       have q65 := Cash.Proof.both _ _ _ _ _ _ _ q63 q64 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q66 := @Cash.Proof.cLeaf ℝ q4 q6 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q67 := Cash.Proof.both _ _ _ _ _ _ _ q59 q66 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q68 := Cash.L.negD _ _ 6 q67 (Cash.L.negD _ _ 5 q65 (Cash.L.packD _ _ q62))
                                       have q69 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                       have q70 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 (Nat.cast k.base.L)) (@Cash.Proof.normAtom ℝ q4 q2)
                                       have q71 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨2, 0, 0⟩ q6)
                                       have q72 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q73 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)
                                       have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q6) rfl
                                       have q75 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q74 (@Cash.L.topD ℝ _ _)
                                       have q76 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre q2 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q77 := @Cash.Proof.cLeaf ℝ q4 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q78 := Cash.Proof.both _ _ _ _ _ _ _ q76 q77 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q82 := @Cash.Proof.hpos ℝ q4 (⟨100000000, 0, 69314718⟩) rfl
                                       have q83 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                       have q84 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q85 := @Cash.Proof.azr ℝ q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                       have q86 := Cash.L.log2Upper _ _ q83 (Cash.Proof.left1 _ _ _ _ _ q84 q85)
                                       have q87 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q88 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                       have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q88 rfl
                                       have q90 := Cash.Proof.mulL _ _ _ _ _ _ q87 q89 (@Cash.Proof.aj ℝ _ _ _)
                                       have q91 := Cash.L.posScaleD _ _ _ 1 q82 q90 (Cash.L.packD _ _ q86)
                                       have q92 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q91
                                       have q93 := @Cash.Proof.hpos ℝ q4 (⟨14926414649632879, 0, 49999999⟩) rfl
                                       have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨14926414649632879, 0, 49999999⟩) (⟨14926414649632879, 0, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q95 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨14926414649632879, 0, 49999999⟩) (⟨0, 430685282, 0⟩) q88 rfl
                                       have q96 := Cash.Proof.mulL _ _ _ _ _ _ q94 q95 (@Cash.Proof.aj ℝ _ _ _)
                                       have q97 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q98 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q4 2) q97
                                       have q99 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                       have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q98 q99
                                       have q101 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q4 (log (rexp (t / 2)))) q101
                                       have q103 := @Cash.Proof.ajs ℝ q4 (Cash.Proof.leaf ⟨1, 0, 1⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps))
                                       have q104 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q4 t 2) q100) q102 q103
                                       have q105 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q104 (And.right (Cash.L.Rules.exp (t / 2)))
                                       have q106 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q107 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q108 := Cash.Proof.both _ _ _ _ _ _ _ q107 q106 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       let q109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps)
                                       have q110 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node q109 (Cash.Proof.leaf ⟨0, 1, 1⟩ q11)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q108 (Cash.L.packD _ _ q105))
                                       have q111 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                       have q112 := @Cash.Proof.epsR ℝ q4 (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps)
                                       have q113 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q112 (@Eq.refl Bool true)
                                       have q114 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
                                       have q115 := Cash.Proof.heqMul _ _ _ q110 (Cash.Proof.mulL _ _ _ _ _ _ q113 q111 q114)
                                       have q116 := @Cash.Proof.aLeaf ℝ q4 q11 (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) rfl
                                       have q117 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps)) q5
                                       have q118 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log (rexp (t / 2))) 1 Cash.Proof.eps)) q5) (Cash.Proof.leaf ⟨0, 1, 1⟩ q11)
                                       let q122 := Cash.Proof.node q109 (Cash.Proof.node q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                       have q123 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q83 (@Cash.L.linkGiven ℝ _ _ _ _ q109 (@Cash.Proof.normAtom ℝ q4 (rexp (t / 2))) (@Cash.Proof.normAtom ℝ q4 (log (rexp (t / 2))))) q69 q57
                                         (@Cash.Proof.ajs ℝ _ _ q109) (@Cash.Proof.both ℝ _ _ _ q109 _ _ _ _ q107 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q84 (@Cash.Proof.azr ℝ _ _)) q73)
                                       have q124 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 (rexp (t / 2))) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (t / 2)))
                                       have q125 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) q74 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q124))
                                       have q127 := fun (q121 : Cash.L.D q122 3) => Cash.L.orClash _ _ _ _ q123 q125 (@Cash.L.negD ℝ _ q122 _ 3 (@Cash.Proof.both ℝ _ q109 _ _ _ _ _ _ q101 (@Cash.Proof.both ℝ _ q8 _ _ _ _ _ _ q77 q39
                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) q121)
                                       have q128 := @Cash.L.unpackD ℝ q4 q122 Cash.Proof.Kind.eq (Cash.L.refute _ _ q127)
                                       have q129 := @Cash.Proof.hpos ℝ q4 (⟨50000000, 0, 34657358⟩) rfl
                                       have q130 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                       have q131 := @Cash.Proof.azl ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                       have q132 := Cash.L.log2Lower _ _ q83 (Cash.Proof.left0 _ _ _ _ _ q130 q131)
                                       have q133 := Cash.Proof.both _ _ _ _ _ _ _ q130 q39 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q134 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q88 rfl
                                       have q136 := Cash.Proof.mulL _ _ _ _ _ _ q134 q135 (@Cash.Proof.aj ℝ _ _ _)
                                       have q137 := Cash.L.posScaleD _ _ _ 2 q129 q136 (Cash.L.negD _ _ 1 q133 (Cash.L.packD _ _ q132))
                                       have q138 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                       have q139 := Cash.Proof.both _ _ _ _ _ _ _ q21 q138 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q140 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q139 q137)
                                       have q141 := @Cash.Proof.hpos ℝ q4 (⟨14926414399632879, 0, 49999999⟩) rfl
                                       have q142 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨14926414399632879, 0, 49999999⟩) (⟨0, 14926414399632879, 49999999⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q143 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨14926414399632879, 0, 49999999⟩) (⟨430685281, 0, 0⟩) q88 rfl
                                       have q144 := Cash.Proof.mulL _ _ _ _ _ _ q142 q143 (@Cash.Proof.aj ℝ _ _ _)
                                       have q145 := @Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q11)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q23 q34)
                                       have q146 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                       have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨5, 0, 0⟩) (⟨1, 0, 1⟩) (@Cash.Proof.epsR ℝ q4 q11) rfl
                                       have q148 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 5, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
                                       have q149 := Cash.Proof.hmul _ _ _ _ _ q145 (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q146 q147 q148)
                                       have q150 := @Cash.Proof.aLeaf ℝ q4 Cash.Proof.eps (⟨0, 14926414399632879, 49999999⟩) (⟨0, 5, 0⟩) (⟨0, 14926414649632879, 49999999⟩) rfl
                                       have q151 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨430685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
                                       have q152 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 14926414649632879, 49999999⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨430685281, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11))
                                       have q153 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ (Cash.Proof.hmul _ _ _ _ _ q140 q141 q144) q149 (Cash.Proof.both _ _ _ _ _ _ _ q150 q151 q152)
                                       have q154 := @Cash.Proof.ajs ℝ q4 q109 (Cash.Proof.leaf ⟨0, 14926414649632879, 49999999⟩ Cash.Proof.eps)
                                       have q155 := @Cash.Proof.aLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨430685281, 0, 0⟩) (⟨430685282, 0, 0⟩) rfl
                                       have q156 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨430685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)
                                       have q157 := @Cash.Proof.aj ℝ q4 q8 (Cash.Proof.node (Cash.Proof.leaf ⟨430685282, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                         ⟨1, 0, 1⟩ q11))
                                       have q158 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q155 q156) q157
                                       have q159 := @Cash.Proof.aj ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 14926414649632879, 49999999⟩ Cash.Proof.eps) q109) (Cash.Proof.node q8 (Cash.Proof.node (Cash.Proof.leaf ⟨430685282, 0, 0⟩
                                         (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ q11)))
                                       have q160 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q128 q153 (Cash.Proof.both _ _ _ _ _ _ _ q154 q158 q159)
                                       have q161 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨14926414649632879, 0, 49999999⟩) (⟨0, 14926414649632879, 49999999⟩) rfl
                                       have q162 := Cash.Proof.both _ _ _ _ _ _ _ q161 (@Cash.Proof.left0 ℝ _ _ q5 q109 _ q5 q107 (@Cash.Proof.azl ℝ _ q5)) (@Cash.Proof.azl ℝ q4 q5)
                                       have q163 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 430685282, 0⟩) (⟨430685282, 0, 0⟩) rfl
                                       have q164 := @Cash.Proof.cLeaf ℝ q4 q11 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q165 := Cash.Proof.both _ _ _ _ _ _ _ q163 q164 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                       have q166 := Cash.Proof.right1 _ _ _ _ _ q165 (@Cash.Proof.azr ℝ q4 q8)
                                       have q167 := Cash.Proof.both _ _ _ _ _ _ _ q162 q166 (@Cash.Proof.aj ℝ q4 q5 q8)
                                       have q170 := fun (q1 : ¬q2 ≤ t) => have q47 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q2 t q5 _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ t q12 _
                                         (@Cash.Proof.normAtom ℝ q4 t) q24) (@Cash.Proof.aj ℝ _ q5 _)) (Cash.Proof.negLE _ _ _ q1) :); have q51 := (fun (q10 : Cash.L.D q5 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
                                         (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q5) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q12) q14 (Cash.Proof.left1 _ _ _ _ _ q41 q48) _ _ 1 _ q10 (Cash.L.refute _ _ q46)
                                         (Cash.L.packD _ _ q47) q49 (@Eq.refl Bool true) :); have q52 := (@Cash.L.weaken ℝ _ q5 1 3 rfl (Cash.L.refute _ _ q51) :); have q54 := (fun (q9 : Cash.L.D (K := ℝ)
                                         (Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } (Cash.Proof.pre (Nat.cast k.base.L) (nat_lit 1) Cash.Proof.eps)) (nat_lit 4)) => Cash.L.atZero _ _ (@Cash.L.linkGiven ℝ _ _ _ _ q5
                                         (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ q2)) q9 q52 :); have q56 := (Cash.L.intersect _ _ 5 (Cash.L.refute _ _ q54) (Cash.L.packD _ _ q55) :); have q80 := (fun (q3 : Cash.L.D
                                         (Cash.Proof.node q5 q8) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q69 q70 (Cash.Proof.left0 _ _ _ _ _ q63 q71) (Cash.Proof.left0 _ _ _ _ _ q72 q73) _ _ 5 2 q75 q56 q68 (Cash.L.negD _ _ _ q78 q3)
                                         (@Eq.refl Bool true) :); have q81 := (@Cash.L.unpackD ℝ q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q2 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) Cash.Proof.Kind.ge
                                         (Cash.L.negD _ _ _ q78 (Cash.L.refute _ _ q80)) :); have q119 := (Cash.Proof.hadd _ _ _ _ _ q115 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q47)) (Cash.Proof.both _ _ _ _ _ _ _ q117 q116 q118) :);
                                         have q120 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q92 q93 q96) q119 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
                                         (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) :); have q168 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q120 q160 q167 :);
                                         have q169 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q81 q168 (@Cash.Proof.both ℝ _ _ _ q5 q8 _ _ _ q72 (@Cash.Proof.cLeaf ℝ _ q7 _ _ (@Eq.refl Bool true))
                                         (@Cash.Proof.azl ℝ q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q169 :)
                                       exact Classical.byContradiction q170)
  have reach := h k f (by (set_option backward.isDefEq.respectTransparency false in
                           have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                           let q3 := rexp (t / 10)
                           let q5 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                           let q6 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps)
                           let q7 := Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps
                           let q8 := Cash.Proof.leaf ⟨1, 0, 0⟩ q7
                           have q10 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                             (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (0.4 * t)))
                           have q11 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q12 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (0.4 * t))) q11
                           have q13 := @Cash.Proof.ajs ℝ q5 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps))
                           have q14 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (Nat.cast k.base.L)) q12 q13
                           have q15 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q14 lo
                           have q16 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q17 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (rexp (0.4 * t)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q18 := Cash.Proof.both _ _ _ _ _ _ _ q17 q16 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q19 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Nat.cast k.base.L) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q20 := Cash.Proof.both _ _ _ _ _ _ _ q11 q19 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q21 := Cash.L.negD _ _ 6 q20 (Cash.L.negD _ _ 5 q18 (Cash.L.packD _ _ q15))
                           have q22 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q5 (rexp (0.4 * t))) (@Cash.Proof.normAtom ℝ _ _)
                           have q23 := Cash.Proof.left0 _ _ _ _ _ q17 (@Cash.Proof.azl ℝ q5 q6)
                           let q24 := Cash.Proof.pre (log (rexp (0.4 * t))) 1 Cash.Proof.eps
                           have q25 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q26 := Cash.Proof.left1 _ _ _ _ _ q25 (@Cash.Proof.azr ℝ q5 q8)
                           let q27 := Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                           have q29 := fun (q9 : Cash.L.D q6 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q6) q22 q23 q26 _ 1 5 _ q9 (Cash.L.packD _ _ q10) q21 (@Cash.L.topD ℝ q5 q27)
                             (@Eq.refl Bool true)
                           have q31 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q32 := Cash.Proof.both _ _ _ _ _ _ _ q31 q19 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q35 := @Cash.Proof.cLeaf ℝ q5 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q36 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           let q38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                           have q40 := @Cash.Proof.hpos ℝ q5 (⟨100000000, 0, 69314718⟩) rfl
                           have q41 := @Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                           have q42 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q43 := @Cash.Proof.azr ℝ q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                           have q44 := Cash.L.log2Upper _ _ q41 (Cash.Proof.left1 _ _ _ _ _ q42 q43)
                           have q45 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q46 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                           have q47 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q46 rfl
                           have q48 := Cash.Proof.mulL _ _ _ _ _ _ q45 q47 (@Cash.Proof.aj ℝ _ _ _)
                           have q49 := Cash.L.posScaleD _ _ _ 1 q40 q48 (Cash.L.packD _ _ q44)
                           have q50 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q49
                           have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨207944157, 0, 0⟩) (⟨207944157, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q52 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨207944157, 0, 0⟩) (⟨0, 300000000, 0⟩) q46 rfl
                           have q53 := Cash.Proof.mulL _ _ _ _ _ _ q51 q52 (@Cash.Proof.aj ℝ _ _ _)
                           have q54 := Cash.Proof.hmul _ _ _ _ _ q50 (@Cash.Proof.hpos ℝ q5 (⟨207944157, 0, 0⟩) rfl) q53
                           have q57 := fun (q55 : Cash.L.D q27 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q6) q22 q23 q26 _ 1 5 _ (@Cash.L.topD ℝ q5 q6) (Cash.L.packD _ _ q10) q21 q55 rfl
                           have q58 := @Cash.L.unpackD ℝ q5 q27 Cash.Proof.Kind.ge (Cash.L.refute _ _ q57)
                           have q59 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q60 := Cash.Proof.invConst _ _ _ (@Cash.Proof.normNat ℝ q5 10) q59
                           let q61 := Cash.Proof.pre t 1 Cash.Proof.eps
                           have q62 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
                           have q63 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q60 q62
                           have q64 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q65 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 (log q3)) q64
                           have q66 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 9⟩ q61) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps))
                           have q67 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans (@Cash.Rules.div_rule ℝ q5 t 10) q63) q65 q66
                           have q68 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q67 (And.right (Cash.L.Rules.exp (t / 10)))
                           have q69 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                           have q70 := Cash.Proof.both _ _ _ _ _ _ _ q36 q69 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q71 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 1, 9⟩ q61)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q70 (Cash.L.packD _ _ q68))
                           have q72 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 9⟩) (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
                           have q73 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)
                           have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q73 (@Eq.refl Bool true)
                           have q75 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (log q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 9⟩ q61)
                           have q76 := Cash.Proof.heqMul _ _ _ q71 (Cash.Proof.mulL _ _ _ _ _ _ q74 q72 q75)
                           have q77 := Cash.Proof.hadd _ _ _ _ _ q58 q76 (@Cash.Proof.both ℝ _ q8 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q8 _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have q78 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q54 q77 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
                           have q79 := @Cash.Proof.hpos ℝ q5 (⟨50000000, 0, 34657358⟩) rfl
                           have q80 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                           have q81 := @Cash.Proof.azl ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                           have q82 := Cash.L.log2Lower _ _ q41 (Cash.Proof.left0 _ _ _ _ _ q80 q81)
                           have q83 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q84 := Cash.Proof.both _ _ _ _ _ _ _ q80 q83 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q85 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q86 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q46 rfl
                           have q87 := Cash.Proof.mulL _ _ _ _ _ _ q85 q86 (@Cash.Proof.aj ℝ _ _ _)
                           have q88 := Cash.L.posScaleD _ _ _ 2 q79 q87 (Cash.L.negD _ _ 1 q84 (Cash.L.packD _ _ q82))
                           have q89 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q90 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                           have q91 := Cash.Proof.both _ _ _ _ _ _ _ q89 q90 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q92 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q91 q88)
                           have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨207944154, 0, 0⟩) (⟨0, 207944154, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q94 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨207944154, 0, 0⟩) (⟨300000000, 0, 0⟩) q46 rfl
                           have q95 := Cash.Proof.mulL _ _ _ _ _ _ q93 q94 (@Cash.Proof.aj ℝ _ _ _)
                           have q96 := Cash.Proof.hmul _ _ _ _ _ q92 (@Cash.Proof.hpos ℝ q5 (⟨207944154, 0, 0⟩) rfl) q95
                           have q97 := @Cash.Rules.div_rule ℝ q5 (Nat.cast 4) ((10 ^ 1 : ℝ) :)
                           have q98 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normNat ℝ q5 10)
                           have q99 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨1, 0, 9⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 4) (Cash.Proof.invConst _ _ _ q98 q59) q99
                           have q101 := Eq.trans (@Cash.Rules.decimalNeg ℝ q5 4 1) (Eq.trans q97 q100)
                           have q102 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 4⟩) (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsL ℝ q5 q61) rfl
                           have q103 := Cash.Proof.normMul _ _ _ _ _ q101 (@Cash.Proof.normAtom ℝ q5 t) q102
                           have q104 := @Cash.Proof.cLeaf ℝ q5 q24 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q105 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q104
                           have q106 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨2, 0, 4⟩ q61) (Cash.Proof.leaf ⟨0, 1, 0⟩ q24)
                           have q107 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q103 q105 q106) (And.right (Cash.L.Rules.exp (0.4 * t)))
                           have q108 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                           have q109 := Cash.Proof.both _ _ _ _ _ _ _ q25 q108 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q110 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 2, 4⟩ q61)) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q109 (Cash.L.packD _ _ q107))
                           have q111 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                           have q112 := Cash.Proof.both _ _ _ _ _ _ _ q89 q111 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q113 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                           have q114 := @Cash.Proof.cLeaf ℝ q5 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q115 := Cash.Proof.both _ _ _ _ _ _ _ q113 q114 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)
                           have q116 := @Cash.Proof.cLeaf ℝ q5 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                           have q117 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q5 10) q116
                           have q118 := @Cash.Proof.ajs ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q61) (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                           have q119 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 t) q117 q118
                           have q120 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q119 ht
                           have q121 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
                           have q122 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q61)
                           have q123 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q5 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q59 q121 q122) (Cash.L.negD _ _ 5 q115 (Cash.L.packD _ _ q120))
                           have q124 := @Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q61)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q112 q123)
                           have q125 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps) rfl
                           have q126 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨3, 0, 0⟩) (⟨3, 0, 9⟩) (@Cash.Proof.epsR ℝ q5 q61) rfl
                           have q127 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨3, 0, 9⟩ q61)
                           have q128 := Cash.Proof.hmul _ _ _ _ _ q124 (@Cash.Proof.hpos ℝ q5 (⟨3, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q125 q126 q127)
                           have q129 := @Cash.Proof.aLeaf ℝ q5 q61 (⟨0, 2, 4⟩) (⟨3, 0, 9⟩) (⟨0, 1, 9⟩) rfl
                           have q130 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 9⟩ q61)
                           have q131 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 3, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 9⟩ q61))
                           have q132 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q129 q130) q131
                           have q133 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q110 q128 q132
                           have q134 := @Cash.Proof.aLeaf ℝ q5 Cash.Proof.eps (⟨0, 207944154, 0⟩) (⟨0, 3, 0⟩) (⟨0, 207944157, 0⟩) rfl
                           have q135 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨300000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24)
                             (Cash.Proof.leaf ⟨0, 1, 9⟩ q61))
                           have q136 := @Cash.Proof.aj ℝ q5 (Cash.Proof.leaf ⟨0, 207944157, 0⟩ Cash.Proof.eps) (Cash.Proof.node (Cash.Proof.leaf ⟨300000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                             ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q24) (Cash.Proof.leaf ⟨0, 1, 9⟩ q61)))
                           have q137 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q96 q133 (Cash.Proof.both _ _ _ _ _ _ _ q134 q135 q136)
                           have q138 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q78 q137 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
                             (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ q25 q69 (@Cash.Proof.azl ℝ q5 Cash.Proof.z))
                             (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _))
                           have q140 := fun (q1 : ¬q3 ≤ Nat.cast k.base.L) => have q30 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normNeg ℝ _ _ q6 _
                             (@Cash.Proof.normAtom ℝ q5 (Nat.cast k.base.L)) q16) (@Cash.Proof.aj ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q34 := (fun (q4 : Cash.L.D (Cash.Proof.node q8 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
                             (log q3) 1 Cash.Proof.eps))) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q5 Cash.L.Rules.realLaw q6) (@Cash.L.linkGiven ℝ _ _ q3 _ _ (@Cash.Proof.normAtom ℝ _ q3) (@Cash.Proof.normAtom ℝ _ _))
                             (@Cash.Proof.left0 ℝ _ _ q6 _ _ q6 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ q6)) (@Cash.Proof.left1 ℝ _ q8 _ _ _ q8 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q8)) _ _ 2 _
                             (Cash.L.refute _ _ q29) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 1 q32 (Cash.L.packD _ _ q30)) q4 rfl :); have q39 := (@Cash.L.unpackD ℝ q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) q38) Cash.Proof.Kind.gt
                             (Cash.L.negD _ _ _ q37 (Cash.L.refute _ _ q34)) :); have q139 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q39 q138 (@Cash.Proof.both ℝ _ _ q38 q8 _ _ _ _ (@Cash.Proof.cLeaf ℝ _ q7 _ _
                             (@Eq.refl Bool true)) q64 (@Cash.Proof.azl ℝ q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q139 :)
                           exact Classical.byContradiction q140)) small
  filter_upwards [debit K (exp_pos (-10*t))] with w big
  obtain ⟨u,hu,x,fly,c,e⟩ := Kite.sink reach big (by (set_option backward.isDefEq.respectTransparency false in
                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                      let q3 := rexp (-10 * t)
                                                      let q4 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                                      let q5 := Cash.Proof.pre t 1 Cash.Proof.eps
                                                      let q6 := Cash.Proof.leaf ⟨0, 10, 0⟩ q5
                                                      have q7 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                      have q8 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      let q10 := Cash.Proof.leaf ⟨1, 0, 0⟩ q5
                                                      have q11 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                      have q12 := Cash.Proof.left0 _ _ _ _ _ q11 (@Cash.Proof.azl ℝ q4 q10)
                                                      have q13 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                      have q14 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 0⟩) rfl)
                                                      have q15 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q13 q14
                                                      have q16 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q17 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                                      have q18 := Cash.Proof.both _ _ _ _ _ _ _ q16 q17 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q19 := Cash.Proof.both _ _ _ _ _ _ _ q11 q8 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q20 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                      have q21 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q4 10) q20
                                                      have q22 := @Cash.Proof.ajs ℝ q4 q10 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps)
                                                      have q23 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q4 t) q21 q22
                                                      have q24 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q23 ht
                                                      have q25 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                      have q26 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                      have q27 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q5)
                                                      have q28 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q4 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q25 q26 q27) (Cash.L.negD _ _ 5 q19 (Cash.L.packD _ _ q24))
                                                      have q29 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                      have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q4 q5) rfl
                                                      have q31 := @Cash.Proof.aj ℝ q4 (Cash.Proof.leaf ⟨0, 10, 0⟩ Cash.Proof.eps) q10
                                                      have q32 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q29 q30 q31) (Cash.L.negD _ _ _ q18 q28)
                                                      have q33 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                                      have q34 := @Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)
                                                      have q35 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ q4 Cash.Proof.eps) rfl
                                                      have q36 := Cash.L.assemble _ _ _ _ _ _ q33 q34 (@Cash.Proof.hpos ℝ q4 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q4 (⟨5, 0, 0⟩) rfl) q35 (@Cash.Proof.aj ℝ _ _ _)
                                                      have q37 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q38 := @Cash.Proof.cLeaf ℝ q4 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q39 := Cash.Proof.both _ _ _ _ _ _ _ q37 q38 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      let q40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q10) 1 Cash.Proof.eps)
                                                      have q41 := Cash.Proof.left1 _ _ _ _ _ q39 (@Cash.Proof.azr ℝ q4 q40)
                                                      have q42 := @Cash.L.topD ℝ q4 (Cash.Proof.node q40 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                                        (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨5, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))))
                                                      have q44 := fun (q9 : Cash.L.D q10 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q10) q36 q12 q41 _ _ _ _ q9 q15 q32 q42 (@Eq.refl Bool true)
                                                      have q45 := Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q4 (⟨10, 0, 0⟩) rfl) q7 (Cash.L.negD _ _ _ q8 (Cash.L.refute _ _ q44))
                                                      let q47 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                                      let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                      have q50 := @Cash.Proof.cLeaf ℝ q4 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q51 := Cash.Proof.pre q3 1 Cash.Proof.eps
                                                      have q52 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q53 := Cash.Proof.both _ _ _ _ _ _ _ q50 q52 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q54 := @Cash.Proof.cLeaf ℝ q4 q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ q51
                                                      have q56 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q51) (Cash.Proof.leaf
                                                        ⟨0, 1, 0⟩ Cash.Proof.eps) q55 Cash.Proof.z Cash.Proof.z Cash.Proof.z q16 q54 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q58 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q4 q3) (@Cash.Proof.normAtom ℝ q4 (log q3))
                                                      have q59 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q55 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q55 q50 (@Cash.Proof.azl ℝ q4 q55)
                                                      have q62 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q4 q5) rfl
                                                      have q63 := Cash.Proof.normMul _ _ _ _ _ q21 (@Cash.Proof.normAtom ℝ q4 t) q62
                                                      have q64 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                      have q65 := @Cash.Proof.normNeg ℝ _ (log q3) q48 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) (@Cash.Proof.normAtom ℝ q4 (log q3)) q64
                                                      have q66 := @Cash.Proof.ajs ℝ q4 q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q47)
                                                      have q67 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q63 q65 q66) (And.right (Cash.L.Rules.exp (-10 * t)))
                                                      have q68 := @Cash.Proof.cLeaf ℝ q4 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      have q69 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                                      have q70 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q47) q6 q48 (Cash.Proof.leaf ⟨10, 0, 0⟩ q5) Cash.Proof.z Cash.Proof.z Cash.Proof.z q68 q69 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q71 := @Cash.Proof.cLeaf ℝ q4 q5 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                                      have q72 := Cash.Proof.both _ _ _ _ _ _ _ q64 q71 (@Cash.Proof.azl ℝ q4 Cash.Proof.z)
                                                      have q73 := Cash.L.negD _ _ 4 q72 (Cash.L.negD _ _ 4 q70 (Cash.L.packD _ _ q67))
                                                      have q74 := Cash.Proof.left0 _ _ _ _ _ q68 (@Cash.Proof.azl ℝ q4 q6)
                                                      let q75 := Cash.Proof.pre (Cash.L.Lg q48) 1 Cash.Proof.eps
                                                      have q76 := @Cash.Proof.cLeaf ℝ q4 q75 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                      let q77 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg q6) 1 Cash.Proof.eps)
                                                      have q78 := Cash.Proof.left1 _ _ _ _ _ q76 (@Cash.Proof.azr ℝ q4 q77)
                                                      have q79 := @Cash.L.topD ℝ q4 (Cash.Proof.node q77 (Cash.Proof.leaf ⟨0, 1, 0⟩ q75))
                                                      have q81 := fun (q1 : ¬q3 ≤ 1) => have q49 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q3 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q3)
                                                        (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normOne ℝ _) q16) (@Cash.Proof.ajs ℝ _ _ _)) (Cash.Proof.negLE _ _ _ q1) :); have q57 := (Cash.L.negD _ _ 2 q56 (Cash.L.negD _ _ 1 q53
                                                        (Cash.L.packD _ _ q49)) :); have q61 := (fun (q46 : Cash.L.D q48 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ q58 (@Cash.L.linkOne ℝ q4 Cash.L.Rules.realLaw) q59
                                                        (@Cash.Proof.azr ℝ q4 q48) _ 1 1 _ (@Cash.L.topD ℝ q4 q55) q14 q57 q46 (@Eq.refl Bool true) :);
                                                        (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q6) (@Cash.L.linkAtom ℝ q4 Cash.L.Rules.realLaw q48) q74 q78 _ _ 4 _ q45
                                                           (Cash.L.refute _ _ q61) q73 q79 (@Eq.refl Bool true) :)
                                                      exact Classical.byContradiction q81))
  refine ⟨(k.wing u).high,x,(f.ends hu).1,(f.ends hu).2,fly.cube,fly.tagged,?_,?_⟩
  · have b : (k.wing u).deficit w x ≤ 3 * exp (-10*t) := by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 qi2 qi3 qi4 _ _ _ _ _ _
                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                             have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                             have q6 := fun (q1 : ¬Wing.deficit (Kite.wing k u) w x ≤ 3 * rexp (-10 * t)) => have q4 : ((3 * rexp (-10 * t)) : ℝ) < (Wing.deficit (Kite.wing k u) w x) := ((not_le.mp q1) :);
                                                               (lt_irrefl _ (by linear_combination e + q4 : (0 : ℝ) < 0) :)
                                                             exact Classical.byContradiction q6)
    apply le_trans _ ((k.wing u).recover_e b)
    rw [k.m,k.L]
    exact sub_le_sub le_rfl (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 qi2 _ _ _ _ _ _
                                 have q2 := @NumberField.to_charZero _ _ qi2
                                 let q3 : ℝ := Nat.cast (finrank ℚ K)
                                 let q4 : ℝ := Nat.cast k.base.L
                                 have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                 have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                 let q7 := rexp (-10 * t)
                                 let q8 : (Cash.Proof.Setup ℝ) := { f := instField, o := linearOrder, h := instIsStrictOrderedRing }
                                 let q9 := Cash.Proof.pre (log q3) 1 Cash.Proof.eps
                                 have q10 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q3)) q10
                                 let q12 := Cash.Proof.pre t 1 Cash.Proof.eps
                                 let q13 := Cash.Proof.leaf ⟨1, 0, 0⟩ q12
                                 let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q9
                                 have q15 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 t) q11 (@Cash.Proof.aj ℝ q8 q13 q14)
                                 have q16 := @Cash.Proof.certify _ q8 Cash.Proof.Kind.ge _ _ _ q15 deg
                                 have q17 := @Cash.Proof.hpos ℝ q8 (⟨100000000, 0, 69314718⟩) rfl
                                 have q18 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                 have q19 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q20 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                 have q21 := Cash.L.log2Upper _ _ q18 (Cash.Proof.left1 _ _ _ _ _ q19 q20)
                                 have q22 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q23 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q23 rfl
                                 have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj ℝ _ _ _)
                                 have q26 := Cash.L.posScaleD _ _ _ 1 q17 q25 (Cash.L.packD _ _ q21)
                                 have q27 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q26
                                 have q28 := @Cash.Proof.hpos ℝ q8 (⟨29849250398550165620359, 0, 6249999999999⟩) rfl
                                 have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨29849250398550165620359, 0, 6249999999999⟩) (⟨29849250398550165620359, 0, 6249999999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨29849250398550165620359, 0, 6249999999999⟩) (⟨0, 430633649377561, 62499⟩) q23 rfl
                                 have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj ℝ _ _ _)
                                 let q33 := Cash.Proof.pre q7 1 Cash.Proof.eps
                                 let q34 := Cash.Proof.leaf ⟨3, 0, 0⟩ q33
                                 let q35 := Cash.Proof.pre (Cash.L.Lg q34) 1 Cash.Proof.eps
                                 let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
                                 let q37 := Cash.Proof.pre (log q7) 1 Cash.Proof.eps
                                 let q38 := Cash.Proof.leaf ⟨0, 1, 0⟩ q37
                                 let q39 := Cash.Proof.node (Cash.Proof.node q36 q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q40 := @Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)
                                 have q41 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 q33) (@Eq.refl Bool true)
                                 have q42 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normAtom ℝ q8 (log q7))
                                 let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ q37
                                 have q44 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q43
                                 have q45 := @Cash.Proof.cLeaf ℝ q8 q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q46 := Cash.Proof.left1 _ _ _ _ _ q45 (@Cash.Proof.azr ℝ q8 q36)
                                 have q47 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q48 := @Cash.Proof.both ℝ _ (Cash.Proof.node q36 q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q43 (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q36 Cash.Proof.z q36 q46 q47 (@Cash.Proof.azr ℝ q8 q36)
                                 have q49 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q40 q42 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q34) q41 q44 q48
                                 have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q33) (@Eq.refl Bool true)
                                 have q51 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q7 _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q7) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                                   (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-10 * t)))
                                 have q52 := @Cash.L.posScaleD ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ q33) q34 (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps) 3 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q50 (Cash.L.weaken _ 1 3 rfl (Cash.L.packD _ _ q51))
                                 have q53 := fun (q32 : Cash.L.D q39 3) => Cash.L.orClash _ _ _ _ q49 q52 q32
                                 have q54 := @Cash.L.unpackD ℝ q8 q39 Cash.Proof.Kind.eq (Cash.L.refute _ _ q53)
                                 have q55 := @Cash.Proof.epsR ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q56 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                 have q57 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q35) (@Eq.refl Bool true)
                                 have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q37) rfl
                                 let q59 := Cash.Proof.leaf ⟨0, 1, 0⟩ q35
                                 have q60 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj ℝ q8 q59 q43)
                                 have q61 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q59 q43) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q62 := Cash.Proof.heqMul _ _ _ q54 (Cash.Proof.mulL _ _ _ _ _ _ q60 q56 q61)
                                 have q63 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q28 q31) q62 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q59 q43 _ _ _ (@Cash.Proof.aj ℝ _ _ q59)
                                   (@Cash.Proof.ajs ℝ _ _ q43) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                 have q64 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                 have q65 := Cash.Proof.both _ _ _ _ _ _ _ q45 q64 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q66 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
                                 have q67 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q8 10) q66
                                 have q68 := Cash.Proof.mLeaf _ _ _ (⟨0, 10, 0⟩) (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsL ℝ q8 q12) rfl
                                 have q69 := Cash.Proof.normMul _ _ _ _ _ q67 (@Cash.Proof.normAtom ℝ q8 t) q68
                                 have q70 := @Cash.Proof.cLeaf ℝ q8 q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q71 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q7)) q70
                                 have q72 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12) q38
                                 have q73 := @Cash.Proof.normSub ℝ _ (-10 * t) (log q7) (Cash.Proof.leaf ⟨0, 10, 0⟩ q12) q38 (Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12)) q69 q71 q72
                                 have q74 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q73 (And.right (Cash.L.Rules.exp (-10 * t)))
                                 have q75 := @Cash.L.negD ℝ _ (Cash.Proof.node q38 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12)) (Cash.Proof.node q43 (Cash.Proof.leaf ⟨10, 0, 0⟩ q12)) 4 q65 (Cash.L.packD _ _ q74)
                                 have q76 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q43 (Cash.Proof.leaf ⟨10, 0, 0⟩ q12)) Cash.Proof.Kind.eq q75
                                 have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q37) rfl
                                 have q78 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 10, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                 have q79 := @Cash.Proof.aj ℝ q8 q38 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12)
                                 have q80 := Cash.Proof.heqMul _ _ _ q76 (Cash.Proof.mulL _ _ _ _ _ _ q77 q78 q79)
                                 have q81 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q82 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 9⟩) (⟨1, 0, 9⟩) rfl
                                 have q83 := Cash.Proof.both _ _ _ _ _ _ _ q81 q82 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q84 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 10, 0⟩) (⟨10, 0, 0⟩) rfl
                                 have q85 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q86 := Cash.Proof.both _ _ _ _ _ _ _ q84 q85 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q87 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ t _ q13 _ _ (@Cash.Proof.normAtom ℝ q8 t) q67 (@Cash.Proof.ajs ℝ _ q13 _)) ht
                                 have q88 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q89 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 9⟩) (⟨0, 1, 9⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                 have q90 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 9⟩ q12)
                                 have q91 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 9⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q88 q89 q90) (Cash.L.negD _ _ 5 q86 (Cash.L.packD _ _ q87))
                                 have q92 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 9⟩ q12)) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q83 q91)
                                 have q93 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨70, 0, 0⟩) (⟨0, 70, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 9⟩) (⟨70, 0, 0⟩) (⟨7, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q12) rfl
                                 have q95 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 70, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨7, 0, 0⟩ q12)
                                 have q96 := Cash.Proof.hmul _ _ _ _ _ q92 (@Cash.Proof.hpos ℝ q8 (⟨70, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q93 q94 q95)
                                 have q97 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 10, 0⟩) (⟨7, 0, 0⟩) (⟨0, 3, 0⟩) rfl
                                 let q98 := Cash.Proof.leaf ⟨0, 3, 0⟩ q12
                                 have q99 := @Cash.Proof.left1 ℝ _ q38 (Cash.Proof.leaf ⟨0, 10, 0⟩ q12) (Cash.Proof.leaf ⟨7, 0, 0⟩ q12) q98 (Cash.Proof.node q38 q98) q97 (@Cash.Proof.aj ℝ q8 q38 q98)
                                 have q100 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 70, 0⟩ Cash.Proof.eps) (Cash.Proof.node q38 q98)
                                 have q101 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q80 q96 (Cash.Proof.right1 _ _ _ _ _ q99 q100)
                                 let q103 := Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 q33)
                                 let q104 := Cash.Proof.leaf ⟨3, 0, 0⟩ q103
                                 let q105 := Cash.Proof.pre (Cash.L.Lg q104) 1 Cash.Proof.eps
                                 let q106 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 (Cash.Proof.pre q4 1 Cash.Proof.eps))
                                 let q107 := Cash.Proof.pre (Cash.L.Lg q106) 1 Cash.Proof.eps
                                 let q108 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
                                 let q109 := Cash.Proof.node q36 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q108)
                                 have q110 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.preL ℝ _ q3 _ q33 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q33 q33 1 (@Cash.Proof.epsL ℝ q8 q33))) rfl
                                 have q111 := @Cash.Proof.cLeaf ℝ q8 q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q112 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q113 := Cash.Proof.leaf ⟨1, 0, 0⟩ q105
                                 have q114 := Cash.Proof.left1 _ _ _ _ _ q112 (@Cash.Proof.azr ℝ q8 q113)
                                 have q115 := Cash.Proof.both _ _ _ _ _ _ _ q111 q114 (@Cash.Proof.azl ℝ q8 q113)
                                 have q116 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q106) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q34) (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q104) q110
                                   (@Cash.Proof.ajs ℝ q8 q108 q36) q115
                                 have q117 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q103) rfl
                                 let q119 := Cash.Proof.leaf ⟨1, 0, 0⟩ q103
                                 have q121 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                   (@Cash.Proof.azl ℝ q8 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) (And.left (Cash.L.Rules.exp (-t)))
                                 have q122 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre q4 1 Cash.Proof.eps)
                                 have q123 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q3 _ _ _ 1 q122) rfl
                                 have q124 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 q4) q123
                                 have q125 := Cash.Proof.normMul _ _ _ _ _ q124 (@Cash.Proof.normMul ℝ _ _ q7 _ _ q34 (@Cash.Proof.normNat ℝ _ 3) (@Cash.Proof.normAtom ℝ q8 q7) q41) q110
                                 let q126 := Cash.Proof.pre (rexp (-t)) 1 Cash.Proof.eps
                                 have q127 := @Cash.Proof.cLeaf ℝ q8 q126 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q128 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp (-t))) q127
                                 have q129 := @Cash.Proof.aj ℝ q8 q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ q126)
                                 have q131 := Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 2⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q103) rfl
                                 have q132 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 2⟩) (⟨0, 1, 2⟩) (@Cash.Proof.epsR ℝ q8 q126) rfl
                                 have q133 := Cash.Proof.mulL _ _ _ _ _ _ q131 q132 (@Cash.Proof.aj ℝ _ q119 _)
                                 have q135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 2⟩) (⟨3, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q126) rfl
                                 have q137 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 (rexp (-t))) (@Cash.Proof.normAtom ℝ q8 (log (rexp (-t))))
                                 have q138 := @Cash.Proof.cLeaf ℝ q8 q126 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q139 := @Cash.Proof.left1 ℝ _ q104 (Cash.Proof.leaf ⟨0, 1, 0⟩ q126) (Cash.Proof.leaf ⟨1, 0, 0⟩ q126) Cash.Proof.z q104 q138 (@Cash.Proof.azr ℝ q8 q104)
                                 let q140 := Cash.Proof.pre (log (rexp (-t))) 1 Cash.Proof.eps
                                 have q141 := @Cash.Proof.cLeaf ℝ q8 q140 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q142 := Cash.Proof.left1 _ _ _ _ _ q141 (@Cash.Proof.azr ℝ q8 q113)
                                 let q143 := Cash.Proof.leaf ⟨0, 1, 0⟩ q140
                                 let q144 := Cash.Proof.node q113 q143
                                 have q149 := @Cash.Proof.cLeaf ℝ q8 q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q150 := @Cash.Proof.cLeaf ℝ q8 q105 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q151 := @Cash.Proof.cLeaf ℝ q8 q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q152 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
                                 have q153 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q105) q108 q113 q152 Cash.Proof.z Cash.Proof.z Cash.Proof.z q150 q151 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q154 := Cash.Proof.both _ _ _ _ _ _ _ q149 q153 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q159 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q117 (@Cash.L.topD ℝ q8 q119)
                                 have q163 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q164 := Cash.Proof.mLeaf _ _ _ (⟨125000, 0, 0⟩) (⟨1, 0, 0⟩) (⟨125000, 0, 0⟩) q163 rfl
                                 have q165 := @Cash.Proof.epsL ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                 have q166 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 0⟩) (⟨198121, 0, 0⟩) q165 rfl
                                 have q167 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 125000, 0⟩) (⟨125000, 0, 0⟩) rfl
                                 have q168 := @Cash.Proof.azr ℝ q8 (Cash.Proof.leaf ⟨198121, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q169 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q40 q18 (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q8 (⟨2, 0, 0⟩) rfl) q164 q166 (Cash.Proof.left1 _ _ _ _ _ q167 q168) (@Eq.refl Bool true)
                                 have q170 := Cash.Proof.mLeaf _ _ _ (⟨198121, 0, 0⟩) (⟨1, 0, 198120⟩) (⟨1, 0, 0⟩) q23 rfl
                                 have q171 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 0⟩) (⟨1, 0, 198120⟩) (⟨0, 125000, 198120⟩) q55 rfl
                                 have q172 := Cash.Proof.mulL _ _ _ _ _ _ q170 q171 (@Cash.Proof.aj ℝ _ _ _)
                                 have q173 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 198120⟩) rfl) q172 (Cash.L.packD _ _ q169)
                                 have q174 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 125000, 198120⟩
                                   (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q173
                                 have q175 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨198121, 0, 124999⟩) (⟨198121, 0, 124999⟩) q23 rfl
                                 have q176 := Cash.Proof.mLeaf _ _ _ (⟨0, 125000, 198120⟩) (⟨198121, 0, 124999⟩) (⟨0, 1, 0⟩) q55 rfl
                                 have q177 := Cash.Proof.mulL _ _ _ _ _ _ q175 q176 (@Cash.Proof.aj ℝ _ _ _)
                                 have q178 := Cash.Proof.hmul _ _ _ _ _ q174 (@Cash.Proof.hpos ℝ q8 (⟨198121, 0, 124999⟩) rfl) q177
                                 have q180 := @Cash.Proof.aj ℝ q8 q108 (Cash.Proof.leaf ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 let q181 := Cash.Proof.node q108 (Cash.Proof.leaf ⟨198121, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q182 := Cash.Proof.both _ _ _ _ _ _ _ q150 q180 (@Cash.Proof.azl ℝ q8 q181)
                                 have q183 := Cash.Proof.left1 _ _ _ _ _ q182 (@Cash.Proof.aj ℝ q8 q36 q181)
                                 have q184 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node q36 q181) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143)
                                 have q187 := @Cash.Proof.aLeaf ℝ q8 Cash.Proof.eps (⟨29849250398550165620359, 0, 6249999999999⟩) (⟨0, 70, 0⟩) (⟨29849249961050165620359, 0, 6249999999999⟩) rfl
                                 have q188 := Cash.Proof.both _ _ _ _ _ _ _ q187 q111 (@Cash.Proof.azr ℝ _ _)
                                 have q189 := Cash.Proof.right0 _ _ _ _ _ q70 (@Cash.Proof.azl ℝ q8 q98)
                                 have q190 := @Cash.Proof.aLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 430633649377561, 62499⟩) (⟨198121, 0, 124999⟩)
                                   (⟨0, 861267298557001, 124999⟩) rfl
                                 have q191 := Cash.Proof.right1 _ _ _ _ _ q190 (@Cash.Proof.aj ℝ _ q108 _)
                                 let q192 := Cash.Proof.node q108 (Cash.Proof.leaf ⟨0, 861267298557001, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q193 := Cash.Proof.both _ _ _ _ _ _ _ q189 q191 (@Cash.Proof.aj ℝ q8 q98 q192)
                                 let q194 := Cash.Proof.node q98 q192
                                 have q195 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨29849249961050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q194
                                 have q196 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q197 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q143 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
                                   (Cash.L.Lg (Cash.Proof.leaf ⟨3, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z q143 q196 (@Cash.Proof.azl ℝ q8 q143)
                                 have q198 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨29849249961050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q194) q143
                                 have q199 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q188 q193 q195) q197 q198
                                 have q201 := @Cash.Proof.hpos ℝ q8 (⟨50000000, 0, 34657358⟩) rfl
                                 have q202 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                 have q203 := @Cash.Proof.azl ℝ q8 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q204 := Cash.L.log2Lower _ _ q18 (Cash.Proof.left0 _ _ _ _ _ q202 q203)
                                 have q205 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q206 := Cash.Proof.both _ _ _ _ _ _ _ q202 q205 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q207 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q208 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q23 rfl
                                 have q209 := Cash.Proof.mulL _ _ _ _ _ _ q207 q208 (@Cash.Proof.aj ℝ _ _ _)
                                 have q210 := Cash.L.posScaleD _ _ _ 2 q201 q209 (Cash.L.negD _ _ 1 q206 (Cash.L.packD _ _ q204))
                                 have q211 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                 have q212 := Cash.Proof.both _ _ _ _ _ _ _ q81 q211 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q213 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q212 q210)
                                 have q214 := @Cash.Proof.hpos ℝ q8 (⟨29849249961050165620359, 0, 6249999999999⟩) rfl
                                 have q215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨29849249961050165620359, 0, 6249999999999⟩) (⟨0, 29849249961050165620359, 6249999999999⟩) (@Cash.Proof.epsL ℝ q8 Cash.Proof.eps) rfl
                                 have q216 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨29849249961050165620359, 0, 6249999999999⟩) (⟨861267298557001, 0, 124999⟩) q23 rfl
                                 have q217 := Cash.Proof.mulL _ _ _ _ _ _ q215 q216 (@Cash.Proof.aj ℝ _ _ _)
                                 have q218 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 t) q85
                                 let q219 := Cash.Proof.leaf ⟨0, 1, 0⟩ q12
                                 have q220 := @Cash.Proof.cLeaf ℝ q8 q140 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q221 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log (rexp (-t)))) q220
                                 have q222 := Cash.Proof.normSub _ _ _ _ _ q218 q221 (@Cash.Proof.aj ℝ q8 q219 q143)
                                 have q223 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q222 (And.right (Cash.L.Rules.exp (-t)))
                                 have q224 := @Cash.Proof.cLeaf ℝ q8 q12 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q225 := Cash.Proof.both _ _ _ _ _ _ _ q224 q141 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 let q226 := Cash.Proof.leaf ⟨1, 0, 0⟩ q140
                                 have q227 := @Cash.L.unpackD ℝ q8 (Cash.Proof.node q13 q226) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q225 (Cash.L.packD _ _ q223))
                                 have q228 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q213 q214 q217) q227 (@Cash.Proof.right0 ℝ _ q13 q226 _ _ _ (@Cash.Proof.left1 ℝ _ _ _ q13 _ _ (@Cash.Proof.ajs ℝ _ _ q13)
                                   (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q226))
                                 let q230 := Cash.Proof.pre (log q4) 1 Cash.Proof.eps
                                 let q231 := Cash.Proof.leaf ⟨0, 1, 0⟩ q230
                                 let q232 := Cash.Proof.node q108 (Cash.Proof.node q231 q14)
                                 have q233 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q3) (@Cash.Proof.normAtom ℝ q8 (log q3))
                                 have q234 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q8 q4) (@Cash.Proof.normAtom ℝ q8 (log q4))
                                 let q235 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
                                 let q236 := Cash.Proof.leaf ⟨1, 0, 0⟩ q230
                                 have q237 := @Cash.Proof.cLeaf ℝ q8 q230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q238 := @Cash.Proof.cLeaf ℝ q8 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q239 := @Cash.Proof.both ℝ _ q231 q14 q236 q235 Cash.Proof.z Cash.Proof.z Cash.Proof.z q237 q238 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q240 := @Cash.Proof.left1 ℝ _ q108 (Cash.Proof.node q231 q14) (Cash.Proof.node q236 q235) Cash.Proof.z q108 q239 (@Cash.Proof.azr ℝ q8 q108)
                                 have q241 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q233 q234 (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q106) q123 (@Cash.Proof.ajs ℝ q8 q235 q236) q240
                                 have q243 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.preL ℝ _ q3 _ q33 _ 1 (@Cash.Proof.preL ℝ _ q4 _ q33 q33 1 (@Cash.Proof.epsL ℝ q8 q33))) rfl
                                 have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q8 q107) (@Eq.refl Bool true)
                                 have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q230) rfl
                                 have q251 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q8 q9) (@Eq.refl Bool true)
                                 have q252 := @Cash.Proof.mulL ℝ _ q231 q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q236 q235 (Cash.Proof.node q236 q235) q250 q251 (@Cash.Proof.aj ℝ q8 q236 q235)
                                 have q253 := @Cash.Proof.aj ℝ q8 q152 (Cash.Proof.node q236 q235)
                                 have q255 := @Cash.Proof.cLeaf ℝ q8 q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q256 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q8 (log q4)) q255
                                 have q257 := @Cash.Proof.normSub ℝ _ t (log q4) q13 q231 (Cash.Proof.node q13 q231) (@Cash.Proof.normAtom ℝ q8 t) q256 (@Cash.Proof.aj ℝ q8 q13 q231)
                                 have q258 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q257 small
                                 have q260 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q261 := @Cash.Proof.ajs ℝ q8 (Cash.Proof.leaf ⟨861267298557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q152
                                 let q262 := Cash.Proof.node q152 (Cash.Proof.leaf ⟨861267298557001, 0, 124999⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                 have q263 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨2, 0, 0⟩ q12) q262
                                 let q264 := Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q12) q262
                                 have q265 := @Cash.Proof.aj ℝ q8 (Cash.Proof.leaf ⟨0, 29849249961050165620359, 6249999999999⟩ Cash.Proof.eps) q264
                                 have q266 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q260 q261 q263) q265
                                 have q267 := @Cash.Proof.aj ℝ q8 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 29849249961050165620359, 6249999999999⟩ Cash.Proof.eps) q264) (Cash.Proof.node q226 q235)
                                 have q268 := Cash.Proof.both _ _ _ _ _ _ _ q266 (@Cash.Proof.aj ℝ q8 q226 q235) q267
                                 have q270 := @Cash.Proof.cLeaf ℝ q8 Cash.Proof.eps (⟨29849249961050165620359, 0, 6249999999999⟩) (⟨0, 29849249961050165620359, 6249999999999⟩) rfl
                                 have q271 := @Cash.Proof.aLeaf ℝ q8 q12 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q272 := @Cash.Proof.cLeaf ℝ q8 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 861267298557001, 124999⟩) (⟨861267298557001, 0, 124999⟩) rfl
                                 have q273 := Cash.Proof.both _ _ _ _ _ _ _ q151 q272 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q274 := Cash.Proof.both _ _ _ _ _ _ _ q271 q273 (@Cash.Proof.azr ℝ q8 q219)
                                 have q275 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨29849249961050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q194 (Cash.Proof.leaf
                                   ⟨0, 29849249961050165620359, 6249999999999⟩ Cash.Proof.eps) q264 Cash.Proof.z q219 q219 q270 q274 (@Cash.Proof.azl ℝ q8 q219)
                                 have q276 := @Cash.Proof.right0 ℝ _ q226 q235 q143 Cash.Proof.z q235 q141 (@Cash.Proof.azl ℝ q8 q235)
                                 have q277 := @Cash.Proof.both ℝ _ (Cash.Proof.node (Cash.Proof.leaf ⟨29849249961050165620359, 0, 6249999999999⟩ Cash.Proof.eps) q194) q143 (Cash.Proof.node (Cash.Proof.leaf
                                   ⟨0, 29849249961050165620359, 6249999999999⟩ Cash.Proof.eps) q264) (Cash.Proof.node q226 q235) q219 q235 (Cash.Proof.node q219 q235) q275 q276 (@Cash.Proof.aj ℝ q8 q219 q235)
                                 have q279 := Cash.Proof.both _ _ _ _ _ _ _ q85 q238 (@Cash.Proof.azl ℝ q8 Cash.Proof.z)
                                 have q281 := fun (q1 : ¬q3 * q4 * (3 * q7) ≤ rexp (-t)) => have q130 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q125 q128 q129) (@Cash.Proof.negLE ℝ _ _ _ q1) :);
                                   have q134 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q8 (⟨1, 0, 2⟩) rfl) q133 (Cash.L.packD _ _ q130) :); have q136 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl)
                                   (Cash.Proof.mulL _ _ _ _ _ _ q117 q135 q129) q134 :); have q146 := (fun (q118 : Cash.L.D q119 6) => have q120 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q117 q118 :);
                                   (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q104) q137 q139 q142 _ 1 _ _ q120 (Cash.L.packD _ _ q121) q136 (@Cash.L.topD ℝ q8 q144) (@Eq.refl Bool true) :) :);
                                   have q147 := (@Cash.L.weaken ℝ _ q119 1 3 rfl (Cash.L.refute _ _ q146) :); have q148 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q8 (⟨3, 0, 0⟩) rfl) q117 q147 :); have q156 := (fun
                                   (q102 : Cash.L.D q109 3) => Cash.L.orClash _ _ _ _ q116 q148 (Cash.L.negD _ _ _ q154 q102) :); have q157 := (@Cash.L.unpackD ℝ q8 q109 Cash.Proof.Kind.eq (Cash.L.refute _ _ q156) :); have q161 := (fun
                                   (q158 : Cash.L.D q144 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q8 Cash.L.Rules.realLaw q104) q137 q139 q142 _ 1 _ _ q159 (Cash.L.packD _ _ q121) q136 q158 rfl :);
                                   have q162 := (@Cash.L.unpackD ℝ q8 q144 Cash.Proof.Kind.gt (Cash.L.refute _ _ q161) :); have q179 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q162 q178 (@Cash.Proof.both ℝ _ q113 q143 _ _ _ _ _
                                   (@Cash.Proof.aj ℝ _ q113 _) (@Cash.Proof.ajs ℝ _ q143 _) (@Cash.Proof.aj ℝ _ _ _)) :); have q185 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q157 q179 (Cash.Proof.right0 _ _ _ _ _ q183 q184) :);
                                   have q186 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q101 q185 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ q36 q181 _ _ _ (@Cash.Proof.aj ℝ _ _ q36)
                                   (@Cash.Proof.aj ℝ _ _ q181) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q200 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q63 q186 q199 :); have q245 := (fun
                                   (q242 : Cash.L.D q106 6) => Cash.L.Product.conflict _ _ _ q243 _ 1 _ q242 (Cash.L.packD _ _ q51) (Cash.L.refute _ _ q146) (@Eq.refl Bool true) :); have q246 := (@Cash.L.weaken ℝ _ q106 1 3 rfl
                                   (Cash.L.refute _ _ q245) :); have q247 := (fun (q229 : Cash.L.D q232 3) => Cash.L.orClash _ _ _ _ q241 q246 q229 :); have q248 := (@Cash.L.unpackD ℝ q8 q232 Cash.Proof.Kind.eq (Cash.L.refute _ _ q247) :);
                                   have q254 := (Cash.Proof.heqMul _ _ _ q248 (Cash.Proof.mulL _ _ _ _ _ _ q249 q252 q253) :); have q259 := (Cash.Proof.hadd _ _ _ _ _ q254 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q258))
                                   (@Cash.Proof.both ℝ _ q152 _ q13 q231 _ q235 _ (@Cash.Proof.ajs ℝ _ q152 q13) (@Cash.Proof.left0 ℝ _ q236 q235 q231 _ q235 q255 (@Cash.Proof.azl ℝ _ q235)) (@Cash.Proof.aj ℝ _ _ q235)) :);
                                   have q269 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q228 q259 q268 :); have q278 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q200 q269 q277 :);
                                   have q280 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q16)) q278 q279 :); (Cash.Proof.hfalse q280 :)
                                 exact Classical.byContradiction q281))
  · simpa only [l] using f.excess x c

theorem calibrate [NumberField.IsTotallyComplex K] :
    Calibrated P ι ∧ PNT.Effective :=
  Destruction.eliminate ι s.coarse

end Studio
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
