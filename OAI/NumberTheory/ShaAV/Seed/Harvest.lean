-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Stages
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.Metric.Height

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits Real Module

/-- Fee budget after rounding. -/
def limit (u : ParamV) (R : ℝ) := 2 * u.X * R * ell u

variable [NNData] {X : AV} {F K : Amb} {d : X.Defined F} [NumberField K]
variable {u : ParamV} {R C : ℝ} {f : Fin X.g → X → ℂ} {x : X}

abbrev Report (d : X.Defined F) (K : Amb) [NumberField K] (u : ParamV) (C R : ℝ)
    (f : Fin X.g → X → ℂ) :=
  Volume.Report X C (X.auto d).toAction K (ell u) (ell u) (limit u R) f

/-- All but a tiny fraction of the roots are in the orbit of x over K. -/
def Majority (d : X.Defined F) (K : Amb) (u : ParamV)
    (f : Fin X.g → X → ℂ) (x : X) : Prop :=
  (1 - loss u) * (zeros f).ncard ≤ ((X.auto d).orbit K x).ncard

lemma majority_of_degree [NumberField F]
    (hFK : F ≤ K) (hd : u.dim = X.g)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    {c : ℕ} (hc : c ≤ u.Y)
    (hdeg : ∀ (L : Amb) [NumberField L], K ≤ L → X.Rat L x →
      X.e * (ell u - c)^X.g * finrank ℚ K ≤ finrank ℚ L) :
    Majority d K u f x := by
  let L := (X.auto d).field K x
  have : NumberField L := (rep.smooth hx).numberField_field _
  have hle : K ≤ L := (X.auto d).le_field _ _
  have hr : X.Rat L x := (X.auto_defined_of_le d (hFK.trans hle)).mp
    ((rep.smooth hx).defined_field _)
  have hn : X.e * (ell u - c)^X.g ≤ ((X.auto d).orbit K x).ncard :=
    Nat.le_of_mul_le_mul_right
      ((hdeg L hle hr).trans_eq ((rep.smooth hx).finrank_field hFK)) finrank_pos
  unfold Majority
  refine le_trans ?_ (Nat.cast_le.mpr hn)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    mul_left_comm, ← hd]
  exact mul_le_mul_of_nonneg_left (major_fraction u hc) (by positivity)

set_option maxHeartbeats 4000000 in
lemma Majority.height [X.Standard] [X.Algebraic] [MetricKit]
    (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) :
    X.height x ≤ u.X^2 * R := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   have q1 := @IsStrictOrderedRing.toPosMulStrictMono _ _ _ instIsStrictOrderedRing
   let q2 : ℝ := Nat.cast (ell u)
   let q3 := log q2
   have q4 := @mul_assoc ℝ instSemigroup (Nat.cast (Set.ncard (zeros f))) (1 - loss u) (q2 * AV.height X x)
   have q5 := @congrArg _ Prop _ _ (fun _a => _a ≤ Nat.cast (Set.ncard (zeros f)) * (C * (limit u R + q2 + q3))) (Eq.symm q4)
   have q6 := @mul_comm ℝ CommRing.toNonUnitalCommRing.toNonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.toCommMagma (Nat.cast (Set.ncard (zeros f))) (1 - loss u)
   have q7 := @congrArg _ Prop _ _ (fun _a => _a * (q2 * AV.height X x) ≤ Nat.cast (Set.ncard (zeros f)) * (C * (limit u R + q2 + q3))) q6
   have q8 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
   have q9 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q10 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
   have q11 := @Nat.cast_nonneg' _ _ _ q10 Real.instZeroLEOneClass (ell u)
   have q12 := @Volume.Report.rat _ _ _ _ _ _ qi2 _ _ _ _ rep _ hx
   have q13 := @mul_nonneg _ _ _ _ _ q9 q11 (@AV.height_nonneg qi5 _ qi3 qi4 _ q12)
   have q14 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q8 maj q13
   have q15 := @Volume.Report.finite _ _ _ _ _ _ qi2 _ _ _ _ rep
   have q16 := @Volume.Report.orbit _ _ _ _ _ _ qi2 _ _ _ _ rep _ hx
   have q17 := Set.ncard_eq_toFinset_card _ (Set.Finite.subset q15 q16)
   have q18 := Set.Finite.subset q15 q16
   let q19 := Set.Finite.toFinset q18
   have q20 := @congrArg _ Prop _ _ (fun _a => Nat.cast _a * (q2 * AV.height X x) = ∑ y ∈ q19, q2 * AV.height X y) q17
   have q21 := @nsmul_eq_mul ℝ semiring.toNonAssocSemiring (Finset.card q19) (q2 * AV.height X x)
   have q22 := @congrArg _ Prop _ _ (fun _a => _a = ∑ y ∈ q19, q2 * AV.height X y) (Eq.symm q21)
   have q23 := @Finset.sum_const X.pts ℝ q19 instAddCommMonoid (q2 * AV.height X x)
   have q24 := @congrArg _ Prop _ _ (fun _a => _a = ∑ y ∈ q19, q2 * AV.height X y) (Eq.symm q23)
   have q42 := fun (q25 : X.pts) (q26 : q25 ∈ q19) => have q39 := (fun (q27 : ↥(fixer F)) => let q29 := ((AV.auto X d).act q27 x :); fun (q28 : Fixes q27.val K ∧ q29 = q25) => have q33 := (@Subtype.property AutC (fun x =>
     x ∈ fixer F) q27 :); have q34 := (@AV.Stable.height_act qi5 _ qi3 qi4 _ _ (@d _ q33) q12 :); have q35 := (@congrArg _ ℝ _ (AV.height X q29) (fun x => q2 * x) (Eq.symm q34) :); have q37 := (fun (q30 : Fixes q27.val K)
     (q31 : q29 = q25) => @Eq.ndrec X.pts q29 (fun y => y ∈ q19 → q2 * AV.height X x = q2 * AV.height X y) (fun (q32 : q29 ∈ q19) => q35) q25 q31 q26 :); (@And.casesOn _ _ (fun x_1 =>
     q2 * AV.height X x = q2 * AV.height X q25) q28 q37 :) :); have q40 := (Iff.mp (@Set.Finite.mem_toFinset _ _ q25 q18) q26 :);
     (@Exists.casesOn.{1} (↥(fixer F)) (fun g => Fixes g.val K ∧ (AV.auto X d).act g x = q25) (fun x_1 => q2 * AV.height X x = q2 * AV.height X q25) q40 q39 :)
   have q43 := Eq.mpr (id q24) (Finset.sum_congr (@rfl (Finset X.pts) q19) q42)
   have q48 := fun (q44 : X.pts) (q45 : q44 ∈ q19) => have q46 := (@Volume.Report.orbit _ _ _ _ _ _ qi2 _ _ _ _ rep _ hx _ (@Iff.mp _ _ (@Set.Finite.mem_toFinset _ _ q44 q18) q45) :); (Iff.mpr (@Set.Finite.mem_toFinset _ _ q44 q15) q46 :)
   have q55 := fun (q49 : X.pts) (q50 : q49 ∈ Set.Finite.toFinset q15) (q51 : q49 ∉ q19) => have q52 := (Iff.mp (@Set.Finite.mem_toFinset _ _ q49 q15) q50 :); have q53 := (@Volume.Report.rat _ _ _ _ _ _ qi2 _ _ _ _ rep _ q52 :);
     (@mul_nonneg _ _ _ _ _ q9 q11 (@AV.height_nonneg qi5 _ qi3 qi4 _ q53) :)
   have q56 := @Finset.sum_le_sum_of_subset_of_nonneg _ _ _ _ _ _ _ q10 q48 q55
   have q57 := @Trans.trans _ _ _ _ _ LE.le (instTransEq LE.le) _ _ _ (Eq.mpr (id q20) (Eq.mpr (id q22) q43)) q56
   have q58 := @Volume.Report.height _ _ _ _ _ _ qi2 _ _ _ _ rep
   have q59 := Eq.mpr (id q7) (LE.le.trans q14 (le_trans q57 q58))
   have q60 := @Nat.cast_pos _ _ _ instIsOrderedRing instNontrivial (Set.ncard (zeros f))
   have q61 := @Volume.Report.nonempty _ _ _ _ _ _ qi2 _ _ _ _ rep
   have q62 := @le_of_mul_le_mul_left _ _ _ _ _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q1) (Eq.mpr (id q5) q59) (Iff.mpr q60 (Iff.mpr (Set.ncard_pos q15) q61))
   have q63 := @mul_assoc ℝ instSemigroup (1 - loss u) q2 (AV.height X x)
   have q64 := @congrArg _ Prop _ _ (fun _a => _a ≤ C * (limit u R + q2 + q3)) (Eq.symm q63)
   have q66 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q67 := 4 * ParamV.X u * R * q2
   have q68 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q69 := @Nat.instAtLeastTwoHAddOfNat _ (@instNeZeroNatHAdd_1 0 _ (@Nat.instNeZeroSucc 0))
   have q70 := (by linarith : (q67 - (2 * ParamV.X u * R * q2 + q2 + q3) + (q3 - q2) + 2 * (q2 - ParamV.X u * R * q2) = 0))
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3750 q2
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12609308 1) _ q73
   let q75 := log q3
   let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q75
   let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 18190000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q76
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q3 + q77) _ q74
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 3750 q3
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q79
   let q81 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12609308 1 + q81) _ q80
   let q84 := OAI.NumberTheory.HeckeWeil.Money.scale 8750 1 + q81
   let q85 := OAI.NumberTheory.HeckeWeil.Money.scale 8750 q3
   let q86 := q85 + q77
   let q87 := q84 + q86
   have q88 := OAI.NumberTheory.HeckeWeil.Money.payScale 1818 6931 q87 (OAI.NumberTheory.HeckeWeil.Money.scale 12609308 1 + q81 + q86) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12600558 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12600558 _ _ q81 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8750 12600558 _)))
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 18180000 q77 _ q85 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 18180000 _ _ q76 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 18190000 18180000 _)))
   let q90 := q84 + (q85 + (OAI.NumberTheory.HeckeWeil.Money.scale 36370000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q76))
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payScale 1818 10000 q87 q90 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q89
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q88 q91 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 18180000 18190000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q93
   have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ q95
   let q97 := q85 + (OAI.NumberTheory.HeckeWeil.Money.scale 18180000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q76)
   let q98 := q84 + q97
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payScale 1819 10000 q98 q90 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q96
   let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 12618058 1 + q81
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payScale 1819 6932 q98 (q100 + q97) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12609308 q84 _ q97 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12609308 _ _ q81 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8750 12609308 _)))
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q99 q101 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q103 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q92 q102
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q75
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 18180000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q105
   let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 3750 q3
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q106
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q100 _ q108
   have q118 := fun (q110 : 0 < q3) (q111 : 0 ≤ q2) => have q116 := (fun (q112 : q2 ≤ 0) => have q113 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q111 q112 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q113 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q110 q114 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q116 :)
   have q119 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q124 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12614308 3750 1
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q81 _ q126
   have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 18180000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75)) _ q127
   have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12614308 1) _ q73
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 18180000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75)) _ q129
   let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 12609308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3750 q2
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q77 _ q107 q75 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q76 _ _ q75 q105))
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12609308 5000 1
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3750 q2) _ q134
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 18190000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75)) _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q133 q136
   let q138 := OAI.NumberTheory.HeckeWeil.Money.scale 12614308 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3750 q2
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 18180000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75) _ q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q141
   let q143 := q138 + (q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 18180000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75))
   have q144 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 q143 (q138 + (q107 + (OAI.NumberTheory.HeckeWeil.Money.scale 18190000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q75))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q142
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q144
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q137 q145
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payScale 1250 4 (q132 + (q107 + q77)) q143 (q75 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q146
   have q153 := fun (q71 : ¬q3 ≤ q2) => have q72 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q71 :); have q83 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q78 q82 q72 :);
     have q104 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q83 q103 :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q119 q72 :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q118 q120 q119 :);
     have q122 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q121 q72 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q97 q100 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q85 _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3750 5000 q3))) q109 q122 :); have q125 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q124 q121 :);
     have q131 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q130 q125 :); have q148 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) 2 q120 :);
     have q149 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q147 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1250 _ _ q132 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1250 q107 _ q77 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3750 1250 q3))) q148 :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q131 q149 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q123 q150 :);
     have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q104 q151 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q152 :)
   have q154 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ (Classical.byContradiction q153)
   let q157 : ℝ := Nat.cast (Param.r u.base)
   let q158 := log (R * (q157 * q2))
   let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q158
   let q160 : ℝ := Nat.cast u.base.t
   let q161 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q160)
   let q162 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q161
   let q163 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + q159 + q162
   let q164 := log q157
   let q165 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q160
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
   let q167 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (q157 * q2))
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q167 _ q166
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q164 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q165) _ q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q169
   have q171 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q170 q171
   let q173 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + q167
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q165
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q164) _ q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q175
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q176
   let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q165
   let q179 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q164 + q178
   let q180 := q179 + q173
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q161
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R)) _ q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3 + q159) _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q180 _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q160 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q186 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q187 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q185 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q186)
   have q188 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q177 q184 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q187)
   have q189 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q172 q188
   let q190 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q161
   let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + q159 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + q190)
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q179 q173 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q178 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q164)))
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q159 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q3)
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + q190) _ q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q180 _ q194
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q192 q195
   let q197 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q164
   let q198 := q197 + q178
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (q157 * q2))
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q198 _ q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q160 q186
   have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q157
   have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q205 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q160 q160 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q160)))
   have q207 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q204 q206
   have q208 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q207 (Param.r_eq u.base)
   have q209 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q203 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q208)
   have q210 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (ParamV.X u * R * q2) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q157 R) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass R q157 q2))
   let q217 := q198 + q173
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log R)
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q218
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + q159) _ q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q221 q202
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q158
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q3) _ q223
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log R) + q190) _ q224
   have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q225
   let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q158
   have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q164
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q232
   let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1) + q167
   have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q233
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q231 + q162) _ q235
   have q237 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q203 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q208)
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q162 _ _ q161 q182)) q236 q237
   have q239 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q217 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q173 q198 _ q168))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q219)) (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ R OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr)) q238
   let q240 := q179 + q234
   have q241 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q231 q162 q158 q224)
   have q242 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q162 q3 q193)
   have q254 := fun (q245 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q246 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q248 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q245 :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q246 :); have q252 := (fun (q247 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q250 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q249 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q247) :);
     have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q248 q250 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q251 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q252 :)
   have q255 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q254 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q256 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q258 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q259 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q260 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q259 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q257 q260
   have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q261 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q256 q262
   have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q160
   have q266 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q264 q265
   have q267 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q266 (Param.t_big u.base)
   have q268 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q267
   have q269 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q255 q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q240 _ q163 q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q179 _ q234 q165 q175)) q269
   have q274 := fun (q156 : ¬q2 ≤ ParamV.X u * R * q2) => have q211 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q210 q156 :); have q212 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q211 :);
     have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulNN R _ (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ R
     (@OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos) hr) (@OAI.NumberTheory.HeckeWeil.Money.DB.mulNN q157 q2 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ q157 q204) q119)) q212 :);
     have q214 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q209 q213 :); have q215 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q214 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q202
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q215) :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP R _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulPP R _
     (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ R OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr) q214)) :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q222 q226 q227 :);
     have q229 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q216 q228 :); have q230 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q189 q229 :); have q243 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.mulPP R _ (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ R OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr) q214) q212 :);
     have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q241 q242 q243 :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q244 q270 :); have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q239 q271 :);
     have q273 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q230 q272 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q273 :)
   have q275 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ (Classical.byContradiction q274)
   have q276 := @Mathlib.Tactic.Linarith.mul_nonpos _ _ _ instIsOrderedRing _ _ q275 (by positivity : (@LT.lt ℝ _ 0 2))
   have q279 := fun (q65 : q67 < 2 * ParamV.X u * R * q2 + q2 + q3) => have q155 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _
     (@Mathlib.Tactic.Linarith.sub_neg_of_lt ℝ _ _ instIsOrderedRing q67 _ q65) q154 :); have q277 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _ q155 q276 :); have q278 := (Eq.mp (@congrArg _ Prop _ _
     (fun _a => _a < 0) q70) q277 :); (Mathlib.Tactic.Linarith.lt_irrefl q278 :)
   have q280 := @id (limit u R + q2 + q3 ≤ q67) (le_of_not_gt q279)
   have q282 := @congrArg _ Prop _ _ (fun _a => _a < 0) (by norm_num : (-1 + (C - 0) + (1 - C) = 0))
   have q283 := @Mathlib.Tactic.Linarith.zero_lt_one _ _ _ instIsStrictOrderedRing
   have q284 := @neg_neg_of_pos _ _ _ instIsOrderedAddMonoid _ q283
   have q287 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ hc
   have q290 := fun (q281 : C < 0) => have q285 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ instIsOrderedRing _ _ q281 :); have q286 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ instIsStrictOrderedRing _ _ q284 q285 :);
     have q288 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _ q286 q287 :); (Mathlib.Tactic.Linarith.lt_irrefl (Eq.mp q282 q288) :)
   have q291 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q9 q280 (le_of_not_gt q290)
   let q293 := C * q67
   let q294 := (1 - loss u) * q2
   let q295 := (ParamV.P u ^ 210)⁻¹
   let q296 := -q295
   let q297 := 1 + q296
   let q298 := OAI.NumberTheory.HeckeWeil.Money.scale 13862 q297
   let q299 := q298 + (OAI.NumberTheory.HeckeWeil.Money.scale 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 q296
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 q295) _ q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q301
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q299 _ q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 q295
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q296) _ q304
   have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1) _ q305
   have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q299 _ q306
   have q308 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q307
   have q309 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q296
   have q310 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q309
   have q311 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q308 q310
   let q312 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q297
   let q313 := q312 + (OAI.NumberTheory.HeckeWeil.Money.scale 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 13862 1
   have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q296) _ q314
   have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q315
   have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q295) _ q300
   have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 1) _ q317
   have q319 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q313 _ q318
   have q320 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q316 q319
   have q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q297
   have q322 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q321
   have q323 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13862 _ q299 _ q297 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ q298 _ q297
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 q297))) q320 q322
   let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 q296
   let q325 := OAI.NumberTheory.HeckeWeil.Money.scale 20793 1 + q324
   let q326 := q325 + q313
   have q327 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 1 q326 (OAI.NumberTheory.HeckeWeil.Money.scale 27724 1 + q324 + q313) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q313 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20793 6931 _)))
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
   have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q328
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q312 _ q329
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 q326 (q325 + (q312 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 0 1)
   have q334 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q327 q332 q333
   have q335 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q323 q334
   have q336 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q311 q335
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13862 q297
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q337
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q325 _ q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 2
   have q341 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q342 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
   have q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q342 q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q344
   have q346 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
   have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q345 q346
   have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q340 q347
   have q349 := OAI.NumberTheory.HeckeWeil.Money.Translate.rsub 1 (loss u)
   have q350 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 210
   have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 209
   have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q351 q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 209
   have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q353 q354
   have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q350 q355
   have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q356
   have q358 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Neg.neg _ _ q357
   have q359 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q358
   have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (1 + -(ParamV.P u ^ 210)⁻¹ :) _ q349 q359
   have q361 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q348 q360
   let q363 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q165
   let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363
   let q365 := log (ParamV.P u ^ 210)
   let q366 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q365
   let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 (log 1) + q366
   let q368 := q364 + q367
   let q369 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q164 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q370 := log (ParamV.P u)
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811822080 q370
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q369 _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ q373
   let q375 := log q295
   let q376 := log (q157 ^ 100)
   let q377 := OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q376
   let q378 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q375 + q377
   let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q164)
   let q380 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q370) + q379
   let q381 := q378 + q380
   let q382 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q161
   let q383 := q382 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q384 := log q165
   let q385 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q384
   let q386 := log q160
   let q387 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q386
   let q388 := q387 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q389 := q385 + q388
   let q390 := q383 + q389
   let q391 := q381 + q390
   have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q374
   let q393 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q370
   let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q393
   let q395 := q394 + q369
   let q396 := q395 + q368
   let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811822080 q370 + q369
   let q398 := q397 + q368
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 210 (q396 + q391)
     (q398 + q391) q370 q392
   have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q367 _ q364 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q366 _ _ q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q365)))
   have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ q400
   have q402 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 210
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q399 q401 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q402)
   have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q378 q380 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q377 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q375)))
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q395 + (q364 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q365))) _ q404
   have q406 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_inv (ParamV.P u ^ 210 :))
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q405
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q396 _ _ q365 q400)) q406
   have q408 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q403 q407
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 _ q369 q394 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q197 _ _ q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q164)))
   let q410 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q375
   let q411 := q410 + q377 + q380
   let q412 := q411 + q390
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q412 _ q409
   let q414 := q197 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q415 := q394 + q414 + q368
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payScale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 100 (q415 + q412)
     (q396 + q412) q164 q413
   have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q390 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 _ _ q380 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q377 _ q410 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q376)))
   have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q415 _ q417
   have q419 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q157 100
   have q420 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q418 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q419)
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q394 q414 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q393 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q422 := q410 + OAI.NumberTheory.HeckeWeil.Money.scale 3572964852669853866365433378033566220287999999999999999999999999999999999999999999999999999999999969645233960469775904596514958907792133623640694 q376 + q380
   let q423 := q422 + q390
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ q421
   let q425 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q393
   let q426 := q425 + q414
   let q427 := q426 + q368
   let q428 := q427 + q423
   have q429 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q428 (q415 + q423) 1 q424
   have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q414 _ q425 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q197 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ q430
   have q432 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q428 (q425 + (q197 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q368 + q423)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q431
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q432 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
     (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q434 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q420 q433
   have q435 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q408 q434
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q383 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q388 _ q385 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q387 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q436
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q427 _ q437
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q438 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 q367 _ q364 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _ _ q366 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _)))
   let q441 := q422 + (q383 + (q385 + (q387 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q440
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 _) q442 q171
   have q444 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q439 q443
   let q445 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992 (log 1) + q366
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q165
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q445 _ q447
   have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q448
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q449
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q161
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q451
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q385 + (q387 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q452
   have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q453
   let q455 := q426 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178 + q445)
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q454
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q450 q456 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q187)
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q459 := OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999996964523396046977590459651495890779213362364069400 q161
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q459 _ q458
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q385 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q386 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q460
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q461
   have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q462
   have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q386
   have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q464
   have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q385 _ q465
   have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q459 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q466
   have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q467
   have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q468
   have q470 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q463 q469
   let q471 := q459 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q384
   have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q386 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q472
   have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q471 _ q473
   have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q474
   have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q475
   have q477 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q470 q476 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q384 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q160 q269))
   have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q478
   have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q445 _ q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q480
   let q482 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q384
   let q483 := q422 + (q471 + (q482 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q386 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have q484 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ q481
   let q485 := OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178 + q445
   let q486 := q426 + q485 + q483
   have q487 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q486 (q455 + q483) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q484
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q425 _ q414 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q393 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ q488
   let q490 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q393
   let q491 := q490 + q414 + q485
   have q492 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q486 (q491 + q483) 1 q489
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q487 q492 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q494 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q477 q493
   have q495 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q457 q494
   have q496 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q444 q495
   have q497 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q435 q496
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q386) _ q498
   have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q499
   have q501 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q471 _ q500
   have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q501
   have q503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q491 _ q502
   have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q471 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q388 q482 q386 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q387 _ q386 q464)))
   have q505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q491 _ q504
   have q506 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q503 q505 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q160 (@exp_pos _) q267)
   have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q451
   have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q482 + q388) _ q507
   have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q422 _ q508
   have q510 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q491 _ q509
   have q511 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 q164
   have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q511
   have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q490 _ q512
   have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _ q513
   let q515 := q382 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q516 := q515 + (q482 + q388)
   have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q422 + q516) _ q514
   have q518 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q510 q517 q237
   have q519 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q506 q518
   have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 _ _ q380 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q377 _ q410 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q376)))
   have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q490 + q369 + q485) _ q520
   have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q485 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q490 _ q369 q370
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q393 _ _ q370
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q370)))
   let q523 := q411 + q516
   have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ q522
   have q525 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q209
   have q526 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
   have q527 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q157 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q526 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q157 q157 _ _ q204 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q157 99))
   have q528 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q527 q351
   have q529 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q528 (@And.left _ _ (@ParamV.P_bounds u))
   have q530 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q525 q529
   have q531 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q521 q524 q530
   let q532 := OAI.NumberTheory.HeckeWeil.Money.scale 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 q370
   let q533 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q532 + q369
   have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q446
   have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q445 _ q534
   have q536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q533 _ q535
   have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ q536
   have q538 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999998482261698023488795229825747945389606681182034700 _) q537 q269
   have q539 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q531 q538
   have q540 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q519 q539
   have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
     (log 1)
   have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q541
   have q543 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363) _ q542
   have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q533 _ q543
   have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ q544
   let q546 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 (log 1) + q366
   have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q547
   have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q546 _ q548
   have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q533 _ q549
   have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q523 _ q550
   let q552 := q533 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363 + q546)
   have q553 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1
     (q533 + (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363 + q546) + q523) (q552 + q523) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q551
   have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q378 q380 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q410 _ q377 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q375)))
   have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q554
   have q556 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q555
   have q557 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q295
   have q558 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q557 1
   let q564 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q295
   have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q295
   let q566 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q297
   let q567 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q296 + q566
   have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q567 _ q565
   have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _ q568
   have q570 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q569
   have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q296
   have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q566 _ q571
   let q573 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q295
   have q574 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q572
   have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _ q574
   have q577 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _))) q575
   have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q567 _ q573 q297 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q566 _ _ q297 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q297)))
   let q581 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q296 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q297
   let q582 := q573 + q581
   let q583 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q582
   have q584 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q583 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q582)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _)))
   have q585 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q583 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + q582) 1
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q582 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)))
   have q588 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q297
   have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q296) _ q588
   have q590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q589
   have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _ q590
   have q593 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + (q564 + q567))
     (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + (q573 + q567)) q295 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q295 q568)
   have q594 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
   have q595 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q564 + q567) _ q594
   have q602 := fun (q559 : q296 = q296) (q560 : q297 = q297) (q561 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) = OAI.NumberTheory.HeckeWeil.Money.scale 1 1)
     (q562 : q297 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) => have q576 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q570 q575 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q559) :);
     have q579 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q578 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q560) :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q576 q579 :);
     have q586 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q561 :); have q587 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q584 q585 q586 :); have q592 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q591
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _))) q562 :); have q600 := (fun (q563 : q564 ≤ 1) =>
     have q596 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q593 q595 q563 :); have q597 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q592 q596 :); have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q587 q597 :);
     have q599 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q580 q598 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q599 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q600 :)
   have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q516 q381 q384
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q389 _ q515 q384 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q385 q482 q388 q384 q472)))
   let q608 := q515 + q389
   have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q380 _ q378 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q379 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q609
   have q611 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q165
   have q612 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q164
   have q620 := fun (q613 : q161 = q165) (q614 : q161 ≤ q164) => have q618 := (fun (q615 : q164 < q165) => have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q161 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q190 q178 q161 q181)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q164)) q614) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q164 q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q164))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q178 _ _ q165 q174)) q615) :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q165 q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q178 _ _ q165 q174))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q190 q178 q161 q181)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q161 q165 q613)) q616 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q617 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q618 :)
   have q621 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q620 q187 q237
   have q622 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q611 _ _ _ q612 q269 q621
   have q623 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q607 q610 q622
   have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q625
   have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q546 _ q626
   have q628 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q533 _ q627
   let q629 := q381 + q608
   have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q628
   let q631 := q533 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363 + q546)
   have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q631 + q629) (q552 + q629) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q630
   have q633 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q632 q610
   have q634 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q380 _ q378 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q379 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q634
   have q636 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q370
   let q638 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q164
   have q640 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q164
   have q645 := fun (q637 : 0 < q638) => have q643 := (fun (q639 : q164 ≤ 0) => have q641 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q640 q639 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q641 q637 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q643 :)
   let q647 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q638
   let q648 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q164
   let q653 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q165 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q161
   let q654 := q197 + q647 + q653
   have q655 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q654 (q648 + q647 + q653) q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q197 q648 q647 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q164)))
   have q656 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q654 (q197 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q638 + q653) q638 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q653 q638
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q647 _ q197 q638 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q638)))
   have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q165
   have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q161) _ q658
   have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q197 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q638) _ q659
   have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q197 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q638) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q178 q161 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q161))
   have q671 := fun (q646 : q647 = q648) (q649 : q161 = q165) (q650 : q161 ≤ q164) (q651 : 0 < q165) => have q657 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q655 q656 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q646) :);
     have q662 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q660 q661 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q649) :); have q663 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q657 q662 :);
     have q664 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q661 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q197 q648 _ q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q164))) q650 :); have q669 := (fun (q652 : q638 ≤ 0) => have q665 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q653 q638
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q647 _ q648 q638 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q638))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q652 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q653 _ q165 q659) q651) q665 :);
     have q667 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q664 q666 :); have q668 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q663 q667 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q668 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q669 :)
   have q672 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q164
   have q673 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q671 q672 q187 q237 q269
   have q674 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q645 q673
   let q681 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q370
   let q682 := q681 + q197
   let q683 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q376
   let q684 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q165 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q161)
   let q685 := q681 + q648
   let q686 := q685 + q684
   have q687 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q682 + q684) q686 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q197 q648 _ q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q164)))
   have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q376
   have q689 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q161) _ q688
   have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q165) _ q689
   have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q682 _ q690
   have q693 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q161
   have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q376) _ q693
   have q695 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q694
   have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q682 _ q695
   let q701 := q681 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q164
   have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q701 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q178 q376 q689)
   have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q370
   have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q164) _ q703
   have q705 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q178 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q161)) _ q704
   have q707 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q370 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q164 + (q178 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q161)))
   have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q165
   have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q161) _ q708
   have q710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q370 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q164) _ q709
   have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q164
   have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q681 _ q712
   have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q684 _ q713
   have q715 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q701 + q684) q686 q164 q714
   have q722 := fun (q675 : q376 = q648) (q676 : q161 = q165) (q677 : q161 ≤ q164) (q678 : q376 ≤ q370) (q679 : 0 < q165) => have q692 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q687 q691
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q675) :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q682 q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q178 _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q165))) q696 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q676) :);
     have q698 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q696 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q682 _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q197 _ q681 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q164))) q677 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q697 q698 :); have q700 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q692 q699 :);
     have q706 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q702 q705 q678 :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q707 q710 q679 :); have q720 := (fun
     (q680 : q370 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q164) => have q716 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q701 _ q684 q370 q704) q715 q680 :);
     have q717 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q711 q716 :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q706 q717 :); have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q700 q718 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q719 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q720 :)
   have q723 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q722 q419 q187 q237 q530 q269
   have q724 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q164) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q164 _ q612 6) _ _ _ q636 q674 q723
   have q725 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q633 q635 q724
   let q726 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q363
   let q727 := q726 + q546
   have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q532 _ q728
   have q730 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q369 _ q729
   have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q730
   let q732 := q378 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q370) + q379) + q608
   have q733 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q732 _ q731
   have q734 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q629 _ _ _ q634) q733
   have q735 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q533 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ q726 q546 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q363 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744 _)))
   have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q732 _ q735
   let q737 := q631 + q732
   have q738 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q737 (q533 + q727 + q732) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q736
   have q739 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q738
   have q740 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q734 q739
   have q741 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q532 + q369 + q727 + q629) q737
     (log q370 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q740
   have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1786482426334926933182716689016783110143999999999999999999999999999999999999999999999999999999999984822616980234887952298257479453896066811820347 1733 q370
   have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q742
   have q744 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q369 _ q743
   have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q727 _ q744
   have q746 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q745
   let q753 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q165 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q161)
   let q754 := q685 + q753
   have q755 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q682 + q753) q754 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q682 q685 _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q197 q648 q681 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q164)))
   have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q161
   have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q376) _ q757
   have q759 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q758
   have q760 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q682 _ q759
   let q765 := q681 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q164
   have q766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q161) _ q688
   have q767 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q766
   have q768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q765 _ q767
   have q769 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q164) _ q703
   have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q178 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q161)) _ q769
   have q772 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q370 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q164 + (q178 + (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q161)))
   have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q165
   have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q683 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q161) _ q773
   have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q370 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q164) _ q774
   have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q164
   have q778 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q681 _ q777
   have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q753 _ q778
   have q780 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q765 + q753) q754 q164 q779
   have q787 := fun (q747 : q376 = q648) (q748 : q161 = q165) (q749 : q161 ≤ q164) (q750 : q376 ≤ q370) (q751 : 0 < q165) => have q756 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q755
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q753 _ q682 q376 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q376 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q683 _ _ q376 q688)))
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q747) :); have q761 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q682 q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q178 _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q165))) q760 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q748) :);
     have q762 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q760 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q682 _ _ q164 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q197 _ q681 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q164))) q749 :); have q763 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q761 q762 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q756 q763 :);
     have q771 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q768 q770 q750 :); have q776 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q772 q775 q751 :); have q785 := (fun
     (q752 : q370 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q164) => have q781 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q765 _ q753 q370 q769) q780 q752 :);
     have q782 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q776 q781 :); have q783 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q771 q782 :); have q784 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q764 q783 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q784 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q785 :)
   have q788 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q787 q419 q187 q237 q530 q269
   have q789 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q164) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q164 _ q612 5) _ _ _ q636 q674 q788
   have q790 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q636 128 q789
   have q791 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q741 q746 q790
   have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 589709341873986357182028194679254310453248
     (log 1)
   have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q792
   have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q726 _ q793
   have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q794
   have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q795
   have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q798 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q797
   have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q367 _ q798
   have q800 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q799
   have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q800
   have q802 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q397 + (q726 + q367) + q629) (q398 + q629) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q801
   have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q389 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q382 _ q458)
   have q804 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q381 _ q803
   have q805 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ q804
   have q806 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q802 q805
   have q807 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q808 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q807 2
   let q810 := OAI.NumberTheory.HeckeWeil.Money.scale 210 q370
   let q812 := -q365
   let q821 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
   let q823 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q365
   let q824 := OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q376
   let q825 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q161
   let q826 := q824 + q825
   let q827 := q823 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q375 + q826)
   have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3722040 q370
   have q829 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q828
   let q830 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q164
   let q831 := OAI.NumberTheory.HeckeWeil.Money.scale 372204000 q165
   let q832 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q831
   let q833 := q830 + q832
   have q834 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q833 _ q829
   have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q827 _ q834
   let q836 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q393
   let q837 := q836 + q833
   let q838 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q370 + q833
   have q839 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 210 (q837 + q827) (q838 + q827) q370 q835
   have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q365
   have q841 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1)) _ q840
   have q842 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q375 + q826) _ q841
   have q843 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q842
   have q845 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q365) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q410 _ q826 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q375))
   have q846 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q845
   let q850 := q410 + q826
   let q851 := q823 + q850
   have q852 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q851 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ q833 q836 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q197 q830 q832 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q164)))
   let q853 := q836 + (q197 + q832)
   have q854 := OAI.NumberTheory.HeckeWeil.Money.payScale 3722040 100 (q853 + q851) (q837 + q851) q164 q852
   have q855 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q826 _ q410 q376 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q824 _ q825 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3722040 q376)))
   have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q853 _ q855
   have q858 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 (log 1)
   have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q365) _ q858
   let q860 := OAI.NumberTheory.HeckeWeil.Money.scale 7444080 q376
   have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q410 + (q860 + q825)) _ q859
   have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q853 _ q861
   have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q836 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ q832 q197 q165 (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q178 q831 _ q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q165)))
   let q865 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q365
   let q866 := q865 + (q410 + (q860 + q825))
   have q867 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q864
   have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q410 q161 (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q825 _ q860 q161
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 372204000 372204000 q161)))
   let q869 := q197 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178)
   let q870 := q836 + q869
   have q871 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q870 _ q868
   let q876 := OAI.NumberTheory.HeckeWeil.Money.scale 744408000 q161
   let q877 := q865 + (q410 + (q860 + q876))
   have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q877 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q836 q869 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q393 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   let q879 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q393
   let q880 := q879 + q869
   let q881 := q880 + q877
   have q882 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q881 (q870 + q877) 1 q878
   have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q883
   have q885 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q884
   have q886 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q879 _ q885
   have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q877 _ q886
   let q888 := OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178
   have q889 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q881 (q879 + (q197 + q888) + q877) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q887
   have q891 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q879 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q197 q830 q888 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q164)))
   have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q826 _ q410 q376 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q824 q860 q825 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3722040 q376)))
   let q894 := q879 + (q830 + q888)
   have q895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ q893
   let q899 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3722040 q370
   have q900 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q888 _ q830 q165 (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q178 q831 _ q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q165)))
   let q901 := q865 + q850
   have q902 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q901 _ q900
   have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q831 _ q904
   have q906 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q830 _ q905
   have q907 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ q906
   have q908 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q851 _ q907
   let q909 := q899 + (q830 + (OAI.NumberTheory.HeckeWeil.Money.scale 37724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q831))
   let q910 := q899 + (q830 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q831))
   have q911 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q909 + q851) (q910 + q851) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q908
   have q912 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q850 _ q823 q375 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q410 _ q826 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q375)))
   have q913 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q911 q912
   have q915 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q899 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27724 q832 _ q830 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q831 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
   have q916 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q827 _ q915
   have q917 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q899 + q833 + q827) (q910 + q827) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q916
   have q918 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q827 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q899 _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
   have q926 := fun (q809 : q365 = q810) (q811 : q375 = q812) (q813 : q376 = q648) (q814 : log 1 = 0) (q815 : q161 = q165) (q816 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q817 : q161 ≤ q164) (q818 : q376 ≤ q370) (q819 : 0 < q165) (q820 : log 1 < q821) => have q844 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q839 q843
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q809) :); have q847 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q811 :); have q848 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q846
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 17724 _ _ q365 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q837 q365 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 _ _ q365 q841))) q847 :);
     have q849 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q844 q848 :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q854 q856 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q813) :);
     have q863 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) q862 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q814) :);
     have q872 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q871 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q815) :); have q873 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q863 q872 :);
     have q874 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q857 q873 :); have q875 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q849 q874 :); have q890 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q882 q889 q816 :);
     have q892 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 q866 q877 _ q161 q868) q891 q817 :); have q896 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q895
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q894 _ _ q370 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q879 _ _ q370 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q393 _ _ q370 q828))) q818 :);
     have q897 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q892 q896 :); have q898 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q890 q897 :); have q903 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 372204000 _) q902 q819 :); have q914 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q851 q901 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 q865 q850 _ q859)) q913 q820 :); have q924 := (fun (q822 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q919 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q917 q918 q822 :); have q920 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q914 q919 :); have q921 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q903 q920 :);
     have q922 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q898 q921 :); have q923 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q875 q922 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q923 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q924 :)
   have q935 := fun (q362 : ¬1 / 2 ≤ 1 - loss u) => have q603 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q361 q362) :);
     have q604 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q602 q309 q321 (OAI.NumberTheory.HeckeWeil.Money.DB.qVal 0 1) q603 :); have q605 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q564 _ q558 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q604 :); have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q545 q556 q605 :);
     have q624 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q606 q623 :); have q927 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q926 q402 (log_inv
     (ParamV.P u ^ 210 :)) q419 log_one q187 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q237 q530 q269 q605 :); have q928 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
     (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q808 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q927 :);
     have q929 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q796 q806 q928 :); have q930 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q791 q929 :); have q931 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q725 q930 :);
     have q932 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q624 q931 :); have q933 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q540 q932 :); have q934 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q497 q933 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q934 :)
   have q936 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q361 (Classical.byContradiction q935)
   have q937 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q331 q339 q936
   let q938 := OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + q324
   let q939 := q938 + q299
   have q940 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q939 (q325 + q299) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q325 q299 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q324 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 6931 _)))
   have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q942 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)) _ q941
   have q943 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q298 _ q942
   have q944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q938 _ q943
   let q945 := q298 + (OAI.NumberTheory.HeckeWeil.Money.scale 13862 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q946 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q939 (q938 + q945) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q944
   have q947 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q940 q946 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
   have q948 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q937 q947
   have q949 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u ^ 210 :)
   have q950 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q525 q529
   have q951 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 210 q950
   have q952 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q949 q951
   have q953 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 13862 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 q938 _ q945 q295
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 13862 q324 _ _ q295 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ _ q295 q304))) q952
   have q961 := fun (q954 : q165 ≤ 0) (q955 : 0 < q160) => have q959 := (fun (q956 : 0 < log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q957 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q956 q955 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q957 q954 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q959 :)
   let q963 := q384 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q964 := q160 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
   let q965 := log q964
   let q966 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q965
   let q972 := q297 * (q2 * R)
   let q973 := log (q157 ^ 2 * q972)
   let q974 := q157 * C
   let q975 := q2 * (R * q974)
   let q976 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0 * q975
   let q977 := log q976
   let q979 := log (q157 ^ 2)
   let q980 := log q972
   let q982 := log q297
   let q983 := log (q2 * R)
   let q986 := log q975
   let q987 := log (R * q974)
   let q991 := log q974
   let q1011 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q165
   let q1012 := OAI.NumberTheory.HeckeWeil.Money.scale 438964253328010617867753243586980992778270000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1011
   let q1013 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1012
   have q1014 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20000 q164
   let q1015 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999799999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841326472 q295
   have q1016 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1014
   have q1017 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999900000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000 1) _ q1016
   have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1013 _ q1017
   let q1019 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q979 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q983
   let q1020 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log R)
   let q1021 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q980
   let q1022 := q1021 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q982
   let q1023 := q1020 + q1022
   let q1024 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114570000 (log 1) + q1019 + q1023
   have q1025 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1024 _ q1018
   let q1026 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q973
   let q1027 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q991
   let q1028 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q987
   let q1029 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q986
   let q1030 := q1029 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q977
   let q1031 := q1028 + q1030
   let q1032 := q1026 + (q1027 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)) + q1031
   let q1033 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q161
   let q1034 := q1033 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1035 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q1034
   let q1036 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q384
   let q1037 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q386
   let q1038 := q1036 + q1037
   let q1039 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000000 q965
   let q1040 := q1032 + (q1035 + (q1038 + (q1039 + OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have q1041 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1025
   let q1042 := q1015 + q197
   let q1043 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999900000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000 1 + q1042 + q1013
   let q1044 := q1015 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q164
   let q1045 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999900000000000000000000000000000000000000000000000000000000000003402823669209384634633746074317682114560000 1 + q1044 + q1013 + q1024 + q1040
   have q1046 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 2 (q1043 + q1024 + q1040) q1045 q164 q1041
   have q1047 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q979
   have q1048 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q983) _ q1047
   have q1049 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114570000 (log 1)) _ q1048
   have q1050 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1023 _ q1049
   have q1051 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1043 _ q1050
   have q1052 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1051
   let q1055 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q979 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q983
   let q1056 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114570000 (log 1) + q1055 + q1023
   have q1057 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114559999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q1058 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1042 _ q1057
   have q1059 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1013 _ q1058
   have q1060 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1056 _ q1059
   have q1061 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1060
   let q1062 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + q1042
   let q1063 := q1062 + q1013
   let q1064 := q1063 + q1056
   let q1065 := q1064 + q1040
   have q1066 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999990000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1065
     (q1043 + q1056 + q1040) 1 q1061
   have q1067 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1056 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999990000 q1013 _ q1062 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 340282366920938463463374607431768211455999999990000 _ _ q1012 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999990000 340282366920938463463374607431768211455999999990000 _)))
   have q1068 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1067
   have q1069 := OAI.NumberTheory.HeckeWeil.Money.payScale 340282366920938463463374607431768211455999999990000 1 q1065 (q1062 + (OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999980000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1012) + q1056 + q1040)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1068
   have q1071 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999990000 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1072 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ q1071
   have q1073 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1038 _ q1072
   have q1074 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1035 _ q1073
   have q1075 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1074
   have q1076 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1064 _ q1075
   have q1080 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114570000 3402823669209384634633746074317682114560000 (log 1)
   have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1055 _ q1080
   have q1082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1023 _ q1081
   have q1083 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1063 _ q1082
   let q1084 := q1038 + (q1039 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999980000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q1085 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1032 + (q1035 + q1084)) _ q1083
   have q1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1035 q1084 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1034 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 _)))
   let q1089 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229130000 (log 1) + q1055 + q1023
   let q1090 := q1063 + q1089
   have q1091 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1090 _ q1088
   have q1092 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 438964253328010617867753243586980992778270000 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1093 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1011 _ q1092
   have q1094 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1093
   have q1095 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ q1094
   have q1096 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1089 _ q1095
   let q1097 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q1034
   let q1098 := q1032 + (q1097 + q1084)
   have q1099 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1098 _ q1096
   let q1100 := q1062 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 438964253328010617867753243586980992778290000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1011))
   have q1101 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 2 (q1090 + q1098) (q1100 + q1089 + q1098) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1099
   have q1102 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229130000 10000 (log 1)
   have q1103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1055 _ q1102
   have q1104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1023 _ q1103
   have q1105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1100 _ q1104
   have q1106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1098 _ q1105
   have q1107 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1101 q1106
   have q1109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211456000000000000 q965
   have q1110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999980000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1109
   have q1111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1038 _ q1110
   have q1112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1097 _ q1111
   have q1113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1112
   let q1114 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229140000 (log 1) + q1055
   let q1115 := q1114 + q1023
   let q1116 := q1100 + q1115
   have q1117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1116 _ q1113
   let q1118 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q965
   let q1119 := q1118 + OAI.NumberTheory.HeckeWeil.Money.scale 680564733841876926926749214863536422911999999980000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1120 := q1038 + q1119
   let q1121 := q1116 + (q1032 + (q1097 + q1120))
   have q1122 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 100000000 q1121 (q1116 + q1098) q965 q1117
   have q1123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1097 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q1038 _ q1119 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q1037 _ q1036 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q386)))
   have q1124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1123
   have q1125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1116 _ q1124
   let q1126 := q1036 + OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 q386 + q1119
   let q1127 := q1032 + (q1097 + q1126)
   have q1128 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 1 q1121 (q1116 + q1127) q386 q1125
   have q1134 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q165
   have q1135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 438964253328010617867753243586980992778290000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1134
   have q1136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1135
   have q1137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1062 _ q1136
   have q1138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1115 _ q1137
   have q1139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1127 _ q1138
   have q1140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q161
   have q1141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1140
   have q1142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q1141
   have q1143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1126 _ q1142
   have q1144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1143
   let q1145 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 438964253328010617867753243586980992778290000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178)
   let q1146 := q1062 + q1145 + q1115
   have q1147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1146 _ q1144
   have q1149 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q991
   have q1150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)) _ q1149
   have q1151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1026 _ q1150
   have q1152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1031 _ q1151
   let q1153 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q161
   let q1154 := q1153 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1155 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q1154 + q1126
   have q1156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1152
   have q1157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1146 _ q1156
   have q1158 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q164
   have q1159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1158
   have q1160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1) _ q1159
   have q1161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1145 _ q1160
   have q1162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1115 _ q1161
   let q1163 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q991
   have q1164 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1026 + (q1163 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)) + q1031 + q1155) _ q1162
   have q1165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log C)
   have q1166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1163 _ q1165
   have q1167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1026 _ q1166
   have q1168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1031 _ q1167
   have q1169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1168
   let q1170 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + (q1015 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q164) + q1145
   let q1171 := q1170 + q1115
   have q1172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1171 _ q1169
   have q1173 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1164 q1172
   have q1175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1026 + (q1163 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log C))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1028 q1030 q987
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q987))
   have q1176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1175
   have q1177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1171 _ q1176
   have q1178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1114 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1020 _ q1022 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q1179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1178
   let q1180 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q987
   let q1181 := q1180 + q1030
   have q1182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1026 + (q1163 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log C)) + q1181 + q1155) _ q1179
   have q1183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log C)) _ q1149
   have q1184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1026 _ q1183
   have q1185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1181 _ q1184
   have q1186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1185
   let q1187 := q1170 + (q1114 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log R) + q1022))
   have q1188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1187 _ q1186
   have q1189 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1182 q1188
   let q1193 := q1027 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log C)
   let q1194 := q1026 + q1193
   have q1195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1194 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1030 q1180 q977 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1029 q977
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q977)))
   have q1196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1155 _ q1195
   have q1197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1187 _ q1196
   let q1198 := q1029 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q977
   let q1199 := q1194 + (q1180 + q1198)
   have q1200 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q1201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1154 _ q1200
   have q1202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1126 _ q1201
   have q1203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1199 _ q1202
   have q1204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1187 _ q1203
   have q1205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1194 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1198 _ q1180 q986 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1029 _ _ q986
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q986)))
   let q1206 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + q1154
   let q1207 := q1206 + q1126
   have q1208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1207 _ q1205
   have q1209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1187 _ q1208
   have q1210 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1204 q1209
   have q1212 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q3
   have q1213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log R)) _ q1212
   have q1214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1022 _ q1213
   have q1215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1114 _ q1214
   have q1216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1215
   have q1217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1199 + q1207) _ q1216
   have q1218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1207 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1194 q987 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1180 q1028 q1198 q987
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q987)))
   have q1219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1170 + (q1114 + (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q3 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log R) + q1022))) _ q1218
   have q1220 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1217 q1219
   have q1222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1023 _ q1114 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1020 _ q1022 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q3 q1212)))
   let q1223 := q1028 + q1198
   let q1224 := q1194 + q1223 + q1207
   have q1225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1222
   have q1226 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log R)
   have q1227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q3) _ q1226
   have q1228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1022 _ q1227
   have q1229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1114 _ q1228
   have q1230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1229
   have q1231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1230
   have q1232 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1225 q1231
   have q1233 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q983
   have q1234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q979) _ q1233
   have q1235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229140000 (log 1)) _ q1234
   have q1236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1023 _ q1235
   have q1237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1236
   have q1238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1237
   have q1244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1114 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1022 q1020 q982 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1021 q982
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q982)))
   have q1245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1244
   have q1246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1245
   have q1247 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1246 q1238
   have q1248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q980
   have q1249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q982) _ q1248
   have q1250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1020 _ q1249
   have q1251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1114 _ q1250
   have q1252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1251
   have q1253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1252
   let q1255 := q1020 + (q1021 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q982)
   have q1256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229140000 (log 1)) _ q1048
   have q1257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1255 _ q1256
   have q1258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1170 _ q1257
   have q1259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1224 _ q1258
   have q1260 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1259 q1253
   have q1261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1207 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1194 _ q1223 q973 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1026 _ q1193 q973
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q973)))
   let q1262 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229140000 (log 1) + q1019 + q1255
   let q1263 := q1170 + q1262
   have q1264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1263 _ q1261
   have q1266 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1153 _ q1266
   have q1268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q1267
   have q1269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1120 _ q1268
   let q1270 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q973 + q1193 + q1223
   have q1271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1270 _ q1269
   have q1272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1263 _ q1271
   have q1273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1206 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q1038 _ q1119 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q1037 _ q1036 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q386)))
   have q1274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1270 _ q1273
   have q1275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1263 _ q1274
   have q1276 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1272 q1275
   have q1277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + (q1153 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q1038 _ q1119 q384
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q1036 _ q1037 q384
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q384)))
   have q1278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1270 _ q1277
   have q1279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1263 _ q1278
   let q1283 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229120000 q384 + q1037
   let q1284 := q1283 + q1119
   have q1285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1140
   have q1286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q1285
   have q1287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1284 _ q1286
   have q1288 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1270 _ q1287
   have q1289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1263 _ q1288
   have q1290 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q164
   have q1291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1015 _ q1290
   have q1292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1) _ q1291
   have q1293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1145 _ q1292
   have q1294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1293
   let q1295 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) + (q1033 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
   let q1296 := q1295 + q1284
   let q1297 := q1270 + q1296
   have q1298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1297 _ q1294
   have q1300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999799999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841326472 6805647338418769269267492148635364229119999999799999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841326472 q295
   have q1301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 q164) _ q1300
   have q1302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1) _ q1301
   have q1303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1145 _ q1302
   have q1304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1303
   have q1305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1297 _ q1304
   have q1307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1296 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1194 _ q1223 q973 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q1026 _ q1193 q973
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q973)))
   let q1308 := OAI.NumberTheory.HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999599999999999999999999999999999999999999999999999999999999998796451213048929697314828790479289831682652944 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 q164
   let q1309 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 1 + q1308
   let q1310 := q1309 + q1145 + q1262
   have q1311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1307
   have q1312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1028 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1029 q977 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q977))
   have q1313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1194 _ q1312
   have q1314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1296 _ q1313
   have q1315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1314
   let q1320 := q1194 + q1031
   have q1321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1320 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999990000 _ q1284 q1295 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999990000 _ q1119 q1283 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 340282366920938463463374607431768211455999999990000 _ _ q1118 _ q1071)))
   have q1322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1321
   have q1323 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211455999999990000 q965
   have q1324 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1323
   have q1325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1283 _ q1324
   have q1326 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1295 _ q1325
   have q1327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1320 _ q1326
   have q1328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1310 _ q1327
   let q1330 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 q965 + OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1330 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 q1036 _ q1037 q384
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000 3402823669209384634633746074317682114560000 q384))
   have q1332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1295 _ q1331
   have q1333 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1320 _ q1332
   let q1334 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1308
   let q1335 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 874525682986811851100872741099644303441970000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178)
   let q1336 := q1334 + q1335 + q1262
   have q1337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1336 _ q1333
   have q1338 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114560000 1
   have q1339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1308 _ q1338
   have q1340 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1335 _ q1339
   have q1341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1340
   let q1342 := q1320 + (q1295 + (q1283 + q1330))
   have q1343 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1342 _ q1341
   have q1344 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1337 q1343
   have q1345 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 438964253328010617867753243586980992778290000 435561429658801233233119497512663310663680000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q178 _ q1345
   have q1347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1346
   have q1348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1309 _ q1347
   have q1349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1348
   have q1350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1342 _ q1349
   let q1351 := q1310 + q1342
   have q1352 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 128 q1351 (q1309 + q1335 + q1262 + q1342) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1350
   have q1353 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1352
   have q1354 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1344 q1353
   let q1355 := q1038 + q1330
   let q1356 := q1320 + (q1295 + q1355)
   have q1357 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 340282366920938463463374607431768211456 (q1336 + q1356) q1351 q963 q1354
   have q1358 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1335 _ q1334 q165 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ q165
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q178 q1011 _ q165 q1134)))
   have q1359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1358
   have q1361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q1301
   let q1362 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 874525682986811851100872741099644303441970000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1011)
   have q1363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1362 _ q1361
   have q1364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1363
   have q1365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1364
   have q1366 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114559999999899999999999999999999999999999999999999999999999999999999999699112803262232424328707197619822457920663236 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1044 + q1362 + q1262 + q1356) (q1334 + q1362 + q1262 + q1356) q295 q1365
   have q1367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114559999999899999999999999999999999999999999999999999999999999999999999699112803262232424328707197619822457920663236 1
   have q1368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1044 _ q1367
   have q1369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1362 _ q1368
   have q1370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1262 _ q1369
   have q1371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1370
   have q1379 := fun (q1372 : q821 < log 1) (q1373 : @LT.lt ℝ _ 0 1) => have q1377 := (fun (q1374 : 1 ≤ q564) => have q1375 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q564 _ q558 q1373 q1374 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1375 q1372 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1377 :)
   let q1386 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999899999999999999999999999999999999999999999999999999999999999699112803262232424328707197619822457920663236 1 + q1044
   let q1387 := q1386 + q1362
   have q1388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1387 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1255 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ q1019 _ q1102))
   have q1389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1388
   have q1390 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 874525682986811851100872741099644303441970000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1011 _ q1390
   have q1392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1391
   have q1393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1392
   let q1394 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229130000 (log 1) + q1019
   let q1395 := q1394 + q1255
   have q1396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1395 _ q1393
   have q1397 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1396
   let q1398 := q1386 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 874525682986811851100872741099644303441980000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1011))
   have q1399 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 (q1387 + q1395 + q1356) (q1398 + q1395 + q1356) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1397
   have q1400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1394 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1022 q1020 q982 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1021 q982
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q982)))
   have q1401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1398 _ q1400
   have q1402 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1401
   have q1403 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1399 q1402
   have q1406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 q1024 _ q1398 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ q1394 q1023 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3402823669209384634633746074317682114560000 _ _ q1019 _ q1080)))
   have q1407 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 874525682986811851100872741099644303441980000 3402823669209384634633746074317682114560000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1011 _ q1407
   have q1409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1408
   have q1410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1409
   have q1411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1024 _ q1410
   have q1412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1356 _ q1411
   let q1413 := q1386 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 877928506656021235735506487173961985556540000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1011)) + q1024
   have q1414 := OAI.NumberTheory.HeckeWeil.Money.payScale 3402823669209384634633746074317682114560000 1 (q1398 + q1024 + q1356) (q1413 + q1356) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1412
   have q1415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 3402823669209384634633746074317682114560000 _ _ q1033 _ q1266)
   have q1416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1355 _ q1415
   have q1417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1320 _ q1416
   have q1418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1413 _ q1417
   have q1419 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1414 q1418
   have q1420 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q807 1
   have q1424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1035 + q1355) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1194 q1031 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q1193 q1026 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q1027 _ q1165)))
   have q1425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1413 _ q1424
   have q1426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1035 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1330 _ q1038 q965 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q1039 _ q965
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 340282366920938463463374607431768211455999999990000 10000 q965)))
   have q1427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1032 _ q1426
   have q1428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1413 _ q1427
   have q1430 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 438964253328010617867753243586980992778270000 438964253328010617867753243586980992778270000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1011 _ q1430
   have q1432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1431
   have q1433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1386 _ q1432
   have q1434 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1024 _ q1433
   have q1435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1434
   let q1436 := q1386 + q1013 + q1024 + q1040
   have q1437 := OAI.NumberTheory.HeckeWeil.Money.payScale 43896425332801061786775324358698099277827 10000 q1436 (q1413 + q1040) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1435
   have q1438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1024 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 304290020406976960305926548454495224193896764 q1386 _ q1013 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 304290020406976960305926548454495224193896764 _ _ q1044 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999899999999999999999999999999999999999999999999999999999999999699112803262232424328707197619822457920663236 304290020406976960305926548454495224193896764 _)))
   have q1439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1040 _ q1438
   have q1440 := OAI.NumberTheory.HeckeWeil.Money.payScale 43896425332801061786775324358698099277827 6932 q1436 q1045 1 q1439
   have q1449 := fun (q962 : (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q963 ≤ q165) → (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q965) → (q384 = log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q386) → (0 < q165) → (q376 ≤ q370) → (q161 ≤ q164) → (q161 = q165) → (q966 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q386) → (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) → (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) → (log 1 = 0) → (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (q376 = q648) → (q375 = q812) → (q365 = q810) → (@LT.lt ℝ _ 0 1) → q821 < log 1)
     (q967 : q296 = q296 → q297 = q297 → q564 < 1 → 1 < q566) (q968 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 < q295 → q564 < 1 → 1 < OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q969 : log C ≤ q965) (q970 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q965) (q971 : q973 < q977) (q978 : q973 = q979 + q980)
     (q981 : q980 = q982 + q983) (q984 : q983 = q3 + log R) (q985 : q986 = q3 + q987) (q988 : 0 < q295) (q989 : q977 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) + q986) (q990 : q987 = log R + q991) (q992 : q376 ≤ q370)
     (q993 : q991 = q164 + log C) (q994 : q161 ≤ q164) (q995 : q161 = q165) (q996 : q966 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q386) (q997 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q998 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q999 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1000 : log 1 = 0) (q1001 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q1002 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q1003 : q376 = q648) (q1004 : q297 = q297) (q1005 : q296 = q296) (q1006 : q375 = q812) (q1007 : q365 = q810) (q1008 : q979 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q164) (q1009 : @LT.lt ℝ _ 0 1) =>
     have q1053 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1008 :); have q1054 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1046 q1052 q1053 :); have q1070 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1066 q1069
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1002) :); have q1077 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1068 q1076 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1001) :);
     have q1078 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1070 q1077 :); have q1079 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1054 q1078 :); have q1086 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1000 :);
     have q1087 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 3402823669209384634633746074317682114560000 _) q1085 q1086 :);
     have q1108 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1091 q1107 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q997) :); have q1129 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q996 :);
     have q1130 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1122 q1128 q1129 :); have q1131 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1108 q1130 :);
     have q1132 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1087 q1131 :); have q1133 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1079 q1132 :); have q1148 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1139 q1147
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q995) :); have q1174 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1157 q1173 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q991 _ q993) :);
     have q1190 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1177 q1189 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q987 _ q990) :); have q1191 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1174 q1190 :);
     have q1192 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1148 q1191 :); have q1211 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1197 q1210 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q977 _ q989) :);
     have q1221 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1209 q1220 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q986 _ q985) :); have q1239 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1232 q1238
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q984) :); have q1240 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1221 q1239 :); have q1241 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1211 q1240 :);
     have q1242 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1192 q1241 :); have q1243 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1133 q1242 :); have q1254 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1247 q1253
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q980 _ q981) :); have q1265 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1260 q1264 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q973 _ q978) :);
     have q1299 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1289 q1298 q994 :); have q1306 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 6805647338418769269267492148635364229119999999799999999999999999999999999999999999999999999999999999999999398225606524464848657414395239644915841326472 _) q1305 q988 :);
     have q1316 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1311 q1315 q971 :); have q1317 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1306 q1316 :);
     have q1318 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1299 q1317 :); have q1329 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1322 q1328 q970 :);
     have q1429 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1425 q1428 q969 :); have q1441 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1437 q1440 q998 :);
     have q1442 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1429 q1441 :); have q1447 := (fun (q1010 : 0 < q165) => have q1280 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1276 q1279
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q384 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q160 q1010)) :); have q1281 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1265 q1280 :);
     have q1282 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1254 q1281 :); have q1319 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1282 q1318 :); have q1360 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1357 q1359
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q165 q384 q611 128 q1010) :); have q1380 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1010 :); have q1381 := (q962
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q165 q384 q611 128 q1010) q970 q1380 q1010 q992 q994 q995 q996 q998 q999 q1000 q1001 q1002 q1003 q1006 q1007 q1009 :);
     have q1382 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1379 q1381 q1009 :); have q1383 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1366 q1371 q1382 :);
     have q1384 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1360 q1383 :); have q1385 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1329 q1384 :); have q1404 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ q566 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q297 q982 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q297) 1) q1009 (q967 q1005 q1004 q1382) :);
     have q1405 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1389 q1403 q1404 :); have q1421 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
     (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1420 q1009 (q968 q999 q988 q1382) :); have q1422 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1406 q1419 q1421 :);
     have q1423 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1405 q1422 :); have q1443 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1423 q1442 :); have q1444 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1385 q1443 :);
     have q1445 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1319 q1444 :); have q1446 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1243 q1445 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1446 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1447 :)
   let q1469 := OAI.NumberTheory.HeckeWeil.Money.scale 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q165
   let q1470 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1469
   let q1471 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365
   let q1472 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 (log 1) + q1471
   let q1473 := q1470 + q1472
   let q1474 := OAI.NumberTheory.HeckeWeil.Money.scale 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q164 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q1475 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q370
   have q1476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q1475
   have q1477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1474 _ q1476
   have q1478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1473 _ q1477
   let q1479 := OAI.NumberTheory.HeckeWeil.Money.scale 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q161
   let q1480 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q375 + q1479
   let q1481 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q385
   let q1482 := q387 + OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q376
   let q1483 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000 q965
   let q1484 := q1483 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1485 := q1482 + q1484
   let q1486 := q1480 + q1481 + q1485
   have q1487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1486 _ q1478
   let q1488 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q393
   let q1489 := q1488 + q1474
   let q1490 := q1489 + q1473
   let q1491 := OAI.NumberTheory.HeckeWeil.Money.scale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q370
   let q1492 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q1491 + q1474 + q1473 + q1486
   have q1493 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 210
     (q1490 + q1486) q1492 q370 q1487
   have q1494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1489 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q1472 _ q1470 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q1471 _ _ q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q365)))
   have q1495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1486 _ q1494
   have q1498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1485 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q1480 q1481 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q410 _ q1479 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q375)))
   have q1499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q1489 + (q1470 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008
     (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q365))) _ q1498
   have q1503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1473 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 _ q1474 q1488 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q197 _ _ q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q164)))
   let q1504 := q410 + q1479
   let q1505 := q1504 + q1481
   let q1506 := q1505 + q1485
   have q1507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1506 _ q1503
   let q1508 := q197 + OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q1509 := q1488 + q1508 + q1473
   have q1510 := OAI.NumberTheory.HeckeWeil.Money.payScale 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 100 (q1509 + q1506)
     (q1490 + q1506) q164 q1507
   have q1511 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1505 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q1482 _ q1484 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 _ _ q387 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q376)))
   have q1512 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1509 _ q1511
   have q1515 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q1516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q393 _ q1515
   have q1517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1508 _ q1516
   have q1518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1473 _ q1517
   let q1519 := OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999999999999968159166418947330284497803908316071271281459200 q376
   let q1520 := q387 + q1519
   let q1521 := q1505 + (q1520 + q1484)
   have q1522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1521 _ q1518
   let q1523 := q425 + q1508
   let q1524 := q1523 + q1473
   let q1525 := q1524 + q1521
   have q1526 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1525
     (q1509 + q1521) 1 q1522
   have q1527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1473 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 q1508 _ q425 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q197 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000 _)))
   have q1528 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1521 _ q1527
   have q1529 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324800000000 1 q1525 (q425 + (q197 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q1473 + q1521)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1528
   have q1533 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1505 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 q1484 _ q1520 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q1483 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000 _)))
   have q1534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1524 _ q1533
   have q1536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1523 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q1472 _ q1470 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ q1471 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _)))
   let q1537 := q1505 + (q1520 + (q1483 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have q1538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1537 _ q1536
   have q1542 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000000 q965
   have q1543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1542
   have q1544 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1520 _ q1543
   have q1545 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1505 _ q1544
   let q1546 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log 1) + q1471
   let q1547 := q1523 + (q1470 + q1546)
   have q1548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1547 _ q1545
   let q1549 := q1118 + OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649600000000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1550 := q1520 + q1549
   let q1551 := q1547 + (q1505 + q1550)
   have q1552 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 100000000 q1551 (q1547 + q1537) q965 q1548
   have q1553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1505 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q1520 _ q1549 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q387 _ q1519 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q386)))
   have q1554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1547 _ q1553
   let q1555 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q386 + q1519 + q1549
   let q1556 := q1505 + q1555
   have q1557 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q1551 (q1547 + q1556) q386 q1554
   have q1560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1523 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 _ q1470 q1546 q165
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q178 q1469 _ q165
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q165)))
   have q1561 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1556 _ q1560
   have q1562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1555 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q1504 _ q1481 q161
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q1479 _ q410 q161
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q161)))
   let q1563 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q178 + q1546
   let q1564 := q1523 + q1563
   have q1565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1562
   have q1571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q410 + OAI.NumberTheory.HeckeWeil.Money.scale 35729648526698538663654333780335662202879999999999999999999999999999999999999999999999999999999999999999996815916641894733028449780390831607127128145920000 q161) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q385 _ q458)
   have q1572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1550 _ q1571
   have q1573 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1572
   have q1574 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q410 + OAI.NumberTheory.HeckeWeil.Money.scale 35729648526698538663654333780335662202879999999999999999999999999999999999999999999999999999999999999999996815916641894733028449780390831607127128145920000 q161 + q1481) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q1520 _ q1549 q386 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q387 _ q1519 q386
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q386)))
   have q1575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1574
   have q1576 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1573 q1575
   have q1577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q472
   have q1578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (q410 + OAI.NumberTheory.HeckeWeil.Money.scale 35729648526698538663654333780335662202879999999999999999999999999999999999999999999999999999999999999999996815916641894733028449780390831607127128145920000 q161) _ q1577
   have q1579 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1550 _ q1578
   have q1580 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1579
   let q1582 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q482
   have q1583 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1582 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q1479 _ q410 q161
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q161))
   have q1584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1550 _ q1583
   have q1585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1584
   have q1586 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072960000 q164
   have q1587 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1586
   have q1588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q425 _ q1587
   have q1589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1563 _ q1588
   let q1590 := q1504 + q1582
   have q1591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1590 + q1550) _ q1589
   have q1594 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1549 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 _ q1519 q387 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q376))
   have q1595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1590 _ q1594
   have q1596 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q425 + q1474 + q1563) _ q1595
   let q1597 := q1482 + q1549
   let q1598 := q1590 + q1597
   have q1599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1598 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 _ _ q1563 q370
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q425 _ q1474 q370
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 178648242633492693318271668901678311014399999999999999999999999999999999999999999999999999999999999999999984079583209473665142248901954158035635640729600 q393 q1491 _ q370 q1475)))
   let q1601 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q1491 + q1474
   have q1602 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q165
   have q1603 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1602
   have q1604 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1546 _ q1603
   have q1605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1601 _ q1604
   have q1606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1598 _ q1605
   let q1610 := OAI.NumberTheory.HeckeWeil.Money.scale 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 q165
   have q1611 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (log 1)
   have q1612 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1471 _ q1611
   have q1613 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1610) _ q1612
   have q1614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1601 _ q1613
   have q1615 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1598 _ q1614
   let q1616 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (log 1) + q1471
   have q1617 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1618 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1610 _ q1617
   have q1619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1616 _ q1618
   have q1620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1601 _ q1619
   have q1621 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1598 _ q1620
   let q1622 := q1601 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1610 + q1616)
   have q1623 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
     (q1601 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1610 + q1616) + q1598) (q1622 + q1598) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1621
   have q1624 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1582 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q410 _ q1479 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q375))
   have q1625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1597 _ q1624
   have q1626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1622 _ q1625
   have q1627 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1623 q1626
   let q1629 := q1480 + q1582
   have q1630 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1629 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ q1549 q1482 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ _ q1118 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324800000000 58970934187398635718202819467925431045324800000000 _)))
   have q1631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1622 _ q1630
   have q1632 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1622 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ q1485 q1629 q965
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324800000000 _ q1484 q1482 q965 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324800000000 q1118 q1483 _ q965 q1542)))
   let q1635 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1610 + q1616
   have q1636 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
   have q1637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1491 _ q1636
   have q1638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1474 _ q1637
   have q1639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1635 _ q1638
   let q1640 := q1629 + q1485
   have q1641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1640 _ q1639
   have q1642 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q384
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q1629 q1485 q384 (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q1582 q1480 q384 q1577))) q1641
   have q1643 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 75482795759870253719299608918944551738015744
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1610 _ q1643
   have q1645 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1616 _ q1644
   have q1646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1601 _ q1645
   have q1647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1640 _ q1646
   let q1648 := q1622 + q1640
   have q1649 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q1648 (q1601 + q1635 + q1640) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1647
   have q1650 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1649
   have q1651 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1642 q1650
   let q1652 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1491 + q1474
   let q1653 := q1652 + q1635
   let q1654 := q1480 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q385) + q1485
   have q1655 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q1653 + q1654) q1648 q963 q1651
   have q1656 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 1733 q165
   have q1657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1656
   have q1658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1616 _ q1657
   have q1659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1652 _ q1658
   have q1660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1654 _ q1659
   have q1662 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 589709341873986357182028194679254310453248
     (log 1)
   have q1663 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1471 _ q1662
   have q1664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1469) _ q1663
   have q1665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1652 _ q1664
   have q1666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1654 _ q1665
   have q1667 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 1179418683747972714364056389358508620906496
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1668 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1469 _ q1667
   have q1669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1472 _ q1668
   have q1670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1652 _ q1669
   have q1671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1654 _ q1670
   let q1672 := q1652 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1469 + q1472)
   have q1673 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
     (q1652 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000000000000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1469 + q1472) + q1654) (q1672 + q1654) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1671
   have q1674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1672 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q1485 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q1481 q1480 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q385 _ q458)))
   have q1675 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1673 q1674
   have q1679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1652 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 q1470 _ q1472 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q1469 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _)))
   have q1680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1486 _ q1679
   let q1681 := q1652 + q1473 + q1486
   have q1682 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q1681 (q1672 + q1486) (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1680
   have q1683 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248000000000000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q1684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1491 _ q1683
   have q1685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1474 _ q1684
   have q1686 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1473 _ q1685
   have q1687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1486 _ q1686
   have q1688 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052864000000000000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q1681 q1492 1 q1687
   have q1697 := fun (q1450 : q365 = q810 → q375 = q812 → q376 = q648 → log 1 = 0 → q161 = q165 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q161 ≤ q164 → q376 ≤ q370 → 0 < q165 → log 1 ≤ q821 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     (q1451 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q963 ≤ q165) (q1452 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q965) (q1453 : q384 = log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q386) (q1454 : 0 < q165) (q1455 : q376 ≤ q370) (q1456 : q161 ≤ q164) (q1457 : q161 = q165) (q1458 : q966 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q386)
     (q1459 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q1460 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1461 : log 1 = 0) (q1462 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q1463 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q1464 : q376 = q648) (q1465 : q375 = q812) (q1466 : q365 = q810) (q1467 : @LT.lt ℝ _ 0 1) => have q1496 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1466 :);
     have q1497 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1493 q1495 q1496 :); have q1500 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1465 :); have q1501 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1499
     (@OAI.NumberTheory.HeckeWeil.Money.payNeg 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q1490 _ _ q365 q1494)) q1500 :);
     have q1502 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1497 q1501 :); have q1513 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1464 :); have q1514 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1510 q1512 q1513 :);
     have q1530 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1526 q1529 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1463) :); have q1531 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1514 q1530 :);
     have q1532 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1502 q1531 :); have q1535 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1528 q1534 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1462) :);
     have q1539 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1461 :); have q1540 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _) q1538 q1539 :);
     have q1541 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1535 q1540 :); have q1558 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1458 :); have q1559 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1552 q1557 q1558 :);
     have q1566 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1457 :); have q1567 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1561 q1565 q1566 :); have q1568 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1559 q1567 :);
     have q1569 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1541 q1568 :); have q1570 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1532 q1569 :); have q1581 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1576 q1580
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq q384 _ q1453) :); have q1592 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1585 q1591 q1456 :); have q1593 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1581 q1592 :);
     have q1600 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1596 q1599 q1455 :); have q1607 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 17864824263349269331827166890167831101439999999999999999999999999999999999999999999999999999999999999999998407958320947366514224890195415803563564072958267 _) q1606 q1454 :);
     have q1608 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1600 q1607 :); have q1609 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1593 q1608 :);
     have q1633 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1631 q1632 q1452 :); have q1661 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1655 q1660 q1451 :);
     have q1689 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1682 q1688 q1459 :); have q1695 := (fun (q1468 : log 1 ≤ q821) => have q1628 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1615 q1627 q1468 :);
     have q1634 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1628 q1633 :); have q1676 := (q1450 q1466 q1465 q1464 q1461 q1457 q1460 q1456 q1455 q1454 q1468 :); have q1677 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q808 q1467 q1676 :);
     have q1678 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1666 q1675 q1677 :); have q1690 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1678 q1689 :);
     have q1691 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1661 q1690 :); have q1692 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1634 q1691 :); have q1693 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1609 q1692 :);
     have q1694 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1570 q1693 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1694 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1695 :)
   have q1709 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q375
   let q1710 := q825 + q824
   have q1711 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1710 _ q1709
   have q1712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q365) _ q1711
   have q1713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q1712
   let q1717 := q410 + q1710
   let q1718 := q823 + q1717
   have q1719 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1718 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ q833 q836 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q197 q830 q832 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q164)))
   have q1720 := OAI.NumberTheory.HeckeWeil.Money.payScale 3722040 100 (q853 + q1718) (q837 + q1718) q164 q1719
   have q1721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q1710 _ q410 q376 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q824 q860 q825 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3722040 q376)))
   have q1722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q853 _ q1721
   have q1725 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q410 q161 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q825 q876 q860 q161
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 372204000 372204000 q161)))
   have q1726 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q870 _ q1725
   have q1732 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
   have q1733 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q393 _ q1732
   have q1734 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q869 _ q1733
   let q1735 := q865 + (q410 + (q876 + q860))
   have q1736 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1735 _ q1734
   have q1737 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 (q880 + q1735) (q870 + q1735) 1 q1736
   have q1739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q865 + (q410 + (q825 + q860))) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ _ q879 q164 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q197 q830 q888 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 372204000 q164)))
   have q1741 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q865 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q1710 _ q410 q376 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q824 q860 q825 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3722040 3722040 q376)))
   have q1742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q894 _ q1741
   let q1747 := q823 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 q375 + q1710)
   have q1748 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q899 + q833 + q1747) (q910 + q1747) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ q910 _ _ q915)
   have q1749 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1747 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 q899 _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q1732))
   have q1757 := fun (q1698 : q365 = q810) (q1699 : q375 = q812) (q1700 : q376 = q648) (q1701 : log 1 = 0) (q1702 : q161 = q165) (q1703 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1704 : q161 ≤ q164) (q1705 : q376 ≤ q370) (q1706 : 0 < q165) (q1707 : log 1 ≤ q821) => have q1714 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1699 :);
     have q1715 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1713 (@OAI.NumberTheory.HeckeWeil.Money.payNeg 17724 _ _ q365 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q837 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 _ _ q365 q841))) q1714 :); have q1716 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 17724 _ _ _ q810 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 17724 210 _ _ q370 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q837 q838 _ q370 q834)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q837 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 _ _ q365 q841)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq q365 q810 q1698)) q1715 :); have q1723 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1700 :);
     have q1724 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1720 q1722 q1723 :); have q1727 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1702 :); have q1728 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 q870 q853 _ q165 q864) q1726 q1727 :); have q1729 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 17724 _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q853 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 q865 _ _ q859))
     (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1701)) q1728 :); have q1730 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1724 q1729 :); have q1731 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1716 q1730 :);
     have q1738 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1737 (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q880 _ q1735 _ q886)) q1703 :);
     have q1740 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 372204000 _ q1735 _ q161 q1725) q1739 q1704 :); have q1743 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1742
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q894 _ _ q370 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3722040 q879 q899 _ q370 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3722040 q393 _ _ q370 q828))) q1705 :);
     have q1744 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1740 q1743 :); have q1745 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1738 q1744 :); have q1746 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q1718 _ q909 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q823 q865 q1717 _ q859)) (@OAI.NumberTheory.HeckeWeil.Money.payPlus 17724 _ _ _ _ q375
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q909 q910 q1718 _ q907)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q1718 _ q910 q375
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q1717 _ q823 q375 q1711))) q1707 :); have q1755 := (fun (q1708 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1750 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1748 q1749 q1708 :); have q1751 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1746 q1750 :); have q1752 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 372203999 _ _ _ _ q165 (@OAI.NumberTheory.HeckeWeil.Money.payZero 372204000 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 372204000 _ q909 _ q165 q900) q1706) q1751 :);
     have q1753 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1745 q1752 :); have q1754 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1731 q1753 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1754 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1755 :)
   have q1758 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1757
   have q1759 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1697 q1758
   have q1765 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q565
   have q1766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q567 _ q1765
   have q1767 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1766
   have q1768 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q573) _ q572
   have q1770 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q567 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q573 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _))) q1768
   have q1779 := fun (q1760 : q296 = q296) (q1761 : q297 = q297) (q1762 : q564 < 1) => have q1764 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1760 :);
     have q1769 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1767 q1768 q1764 :); have q1771 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1761 :); have q1772 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1770
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q567 q581 _ q297 q589) q1771 :); have q1773 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1769 q1772 :); have q1774 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q295 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q581 q295 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q564 q573 _ q295 q565)))
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q581 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q564 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q1762 :); have q1777 := (fun (q1763 : q566 ≤ 1) =>
     have q1775 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1774 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q566 _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q297
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q567 q581 _ q297 q589)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q567 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q564 _
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1))) q1763) :); have q1776 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1773 q1775 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1776 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1777 :)
   have q1780 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1779
   let q1785 := OAI.NumberTheory.HeckeWeil.Money.scale 3862 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q1786 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1785) (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q1785) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q1732)
   let q1787 := OAI.NumberTheory.HeckeWeil.Money.scale 3862 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q1788 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1787
   have q1789 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q1785) q1788 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1785 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ q941))
   have q1791 := OAI.NumberTheory.HeckeWeil.Money.payZero 3862 q1788
   have q1794 := OAI.NumberTheory.HeckeWeil.Money.payScale 1931 2 q1788 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 7724 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q295 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 q1787 _ _ q295 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3862 _ _ _ q295
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3862 3862 q295)))
   have q1795 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1931 1
   have q1796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1787 _ q1795
   have q1798 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1931 5000 1
   have q1799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1785 _ q1798
   have q1805 := fun (q1781 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1782 : 0 < q295) (q1783 : q564 < 1) =>
     have q1790 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1786 q1789 q1781 :); have q1792 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1791 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 q1787 _ _ q295
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3862 _ _ _ q295 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3862 3862 q295))) q1782 :); have q1793 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1790 q1792 :);
     have q1797 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1794 q1796 q1783 :); have q1803 := (fun (q1784 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q1800 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q1785 q1787 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ q941))) q1799 q1784 :); have q1801 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1797 q1800 :); have q1802 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1793 q1801 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1802 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1803 :)
   have q1806 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1805
   have q1807 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q964
   have q1808 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hc
   let q1810 : ℝ := Nat.cast u.Y
   have q1813 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q1810
   have q1814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q964) _ q1813
   have q1815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 C) _ q1814
   have q1816 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q964
   have q1817 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1810) _ q1816
   have q1818 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 C) _ q1817
   have q1824 := fun (q1809 : q1810 ≤ q964) (q1811 : C ≤ q1810) => have q1819 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1815 q1818 q1809 :); have q1822 := (fun (q1812 : q964 < C) =>
     have q1820 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q964 C q1818 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ C (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 C)) q1812)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ C q1810 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ C (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 C)) q1815 q1811) :);
     have q1821 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1819 q1820 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1821 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1822 :)
   have q1825 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1810
   have q1826 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
   have q1827 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
   have q1828 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
   have q1829 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q1830 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
   have q1831 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1829 q1830
   have q1832 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
   have q1833 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
   have q1834 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1832 q1833
   have q1835 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1831 q1834
   have q1836 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1828 q1835
   have q1837 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1836
   have q1838 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
   have q1839 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1837 q1838
   have q1840 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q257 q1839
   have q1841 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
   have q1842 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1840 q1841
   have q1843 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1827 q1842
   have q1844 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1826 q1843
   have q1845 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q265 q1844
   have q1846 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1825 q1845
   have q1847 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1846 (ParamV.y_small u)
   have q1848 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1824 q1847 hc'
   have q1849 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right C) _ _ _ q1807 q1808 q1848
   have q1853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q1816
   have q1854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1810) _ q1853
   have q1855 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q1856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q964) _ q1855
   have q1857 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1810) _ q1856
   have q1863 := fun (q1850 : q1810 ≤ q964) (q1851 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q1810) => have q1861 := (fun
     (q1852 : q964 < rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
     have q1858 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1854 q1857 q1852 :); have q1859 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1858 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q1810 q1857
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q1810 q1813) q1851) :); have q1860 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q1810 q964
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q1810 q1813) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q964 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q964 q1816)) q1850) q1859 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q1860 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1861 :)
   have q1864 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1863 q1847 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q1810 _ q1810 q264 q1825) (@ParamV.y_big u))
   have q1865 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q1807 (@exp_pos _) q1864
   have q1866 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q209
   have q1867 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 0 1
   have q1868 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1867 q936
   have q1869 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q950
   have q1870 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
   have q1871 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
   have q1872 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q351 q1871
   have q1873 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
   have q1874 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1872 q1873
   have q1875 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1870 q1874
   have q1876 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q1875
   have q1877 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1876 (ell_eq u)
   have q1878 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1877
   have q1879 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1869 q1878
   have q1880 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
   have q1881 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1879 q1880
   have q1882 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1868 q1881
   have q1883 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1866 q1882
   have q1884 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 3
   have q1885 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1884 q204
   have q1886 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1885 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
   have q1887 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1886 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q157 R)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q157 R)))
   have q1888 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1887 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q1889 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1888 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q2)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q2)))
   have q1890 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr C) q1889
   have q1891 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)
   have q1892 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1891 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q975 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q2 _ C)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass R q157 C)))
   have q1893 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ C) q1892
   have q1894 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm C _) q1893
   have q1895 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1890 q1894
   have q1896 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q360 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q1897 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 2
   have q1898 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q157 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q1897 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q157 q157 _ _ q204 q341) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q157 1))
   have q1899 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1898 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
   have q1900 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1896 q1899
   have q1901 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass (q157 ^ 2 :) R (q297 * q2)
   have q1902 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (q157 ^ 2 :)
   have q1903 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1902 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q972 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm R _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q297 q2 R))
   have q1904 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1901 q1903
   have q1905 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) q1904
   have q1906 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1900 q1905
   have q1907 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q293 _ _ _ q1895 q1906
   have q1911 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1883
   have q1912 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1882
   have q1913 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1881
   have q1916 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 3 0 q975
   have q1921 := fun (q1914 : 0 < q976) => have q1919 := (fun (q1915 : q975 ≤ 0) => have q1917 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q1916 q1915 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1917 q1914 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1919 :)
   have q1922 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q157 1
   have q1923 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q1867) q936
   have q1924 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q1925 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1924 hr
   have q1926 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q119 q1925
   have q1927 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q1923 q1926
   have q1928 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q1922 q1927
   have q1933 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q209 q1808
   have q1934 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1880 q1933
   have q1935 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1934
   have q1936 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1933
   have q1937 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q265
   have q1938 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q1937
   have q1939 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q1940 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1941 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q157 2
   have q1944 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 13862 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 q296)) _ q943
   have q1945 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (OAI.NumberTheory.HeckeWeil.Money.scale 13862 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 13862 q295 + OAI.NumberTheory.HeckeWeil.Money.scale 13862 q296) + q299)
   have q1950 := fun (q292 : (¬q293 ≤ q294 * (ParamV.X u ^ 2 * R) :)) => have q1908 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q1907 q292 :); have q1909 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1908 :);
     have q1910 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q1883 q1909 :); have q1929 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1928 q1909 :); have q1930 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1921 q1929 :);
     have q1931 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1930 :); have q1932 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1929 :);
     have q1942 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1449 q1759 q1780 q1806 q1849 q1865 q1910 q1911 q1912 q1913 q1931 q952 q1932 q1935 q530 q1936 q237 q187 q1938 q1939 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one
     (@log_exp _) q1940 q419 q321 q309 (log_inv (ParamV.P u ^ 210 :)) q402 q1941 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); have q1943 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q961 q1942 q268 :);
     have q1946 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1944 q1945 q1943 :); have q1947 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q953 q1946 :);
     have q1948 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q948 q1947 :); have q1949 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q336 q1948 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1949 :)
   have q1951 := LE.le.trans q291 (Classical.byContradiction q1950)
   let q1953 := OAI.NumberTheory.HeckeWeil.Money.scale 21000 q161
   let q1954 := OAI.NumberTheory.HeckeWeil.Money.scale 210 q376 + q1953
   let q1955 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q365 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q375 + q1954
   have q1956 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 210 q370
   have q1957 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 21000 q164) _ q1956
   let q1958 := OAI.NumberTheory.HeckeWeil.Money.scale 21000 q165 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)
   have q1959 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1958 _ q1957
   have q1960 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1955 _ q1959
   let q1961 := q393 + OAI.NumberTheory.HeckeWeil.Money.scale 21000 q164
   let q1962 := q1961 + q1958
   let q1963 := q810 + OAI.NumberTheory.HeckeWeil.Money.scale 21000 q164 + q1958
   have q1964 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 210 (q1962 + q1955) (q1963 + q1955) q370 q1960
   have q1965 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q365
   have q1966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q375) _ q1965
   have q1967 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1954 _ q1966
   have q1968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1962 _ q1967
   have q1969 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1964 q1968 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q402)
   have q1970 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q375
   have q1971 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q365) _ q1970
   have q1972 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1954 _ q1971
   have q1973 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1962 _ q1972
   have q1974 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q1962 q365 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q1954 q365
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q410 q365 q1965)))
   have q1975 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1973 q1974 q406
   have q1976 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1969 q1975
   let q1977 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q365 + q410
   let q1978 := q1977 + q1954
   have q1979 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1978 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21000 _ q1961 q1958 q164 (@OAI.NumberTheory.HeckeWeil.Money.payRight 21000 q197 _ q393 q164
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21000 q164)))
   let q1980 := q393 + q197
   let q1981 := q1980 + q1958
   have q1982 := OAI.NumberTheory.HeckeWeil.Money.payScale 210 100 (q1981 + q1978) (q1962 + q1978) q164 q1979
   have q1983 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1981 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 210 q1954 _ q1977 q376 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 210 _ _ q1953 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 210 210 q376)))
   have q1984 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1982 q1983 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q419)
   let q1985 := q1977 + (OAI.NumberTheory.HeckeWeil.Money.scale 420 q376 + q1953)
   have q1986 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q1981 + q1985)
   have q1987 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1985 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1958 _ q1980 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q166))
   have q1988 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1986 q1987 q171
   have q1989 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1984 q1988
   have q1990 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1976 q1989
   have q1991 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21000 q165
   have q1992 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ q1991
   have q1993 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1980 _ q1992
   have q1994 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1985 _ q1993
   let q1995 := q178 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)
   have q1996 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21000 21000 q161
   have q1997 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 420 q376) _ q1996
   have q1998 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1977 _ q1997
   have q1999 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1980 + q1995) _ q1998
   have q2000 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1994 q1999 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q187)
   have q2001 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21000 q164
   have q2002 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q393 _ q2001
   have q2003 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1995 _ q2002
   have q2004 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1985 _ q2003
   have q2005 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1999 q2004 q237
   have q2006 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q2000 q2005
   have q2007 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1961 + q1995) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 210 q1954 _ q1977 q376 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 210 _ _ q1953 q376
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 210 210 q376)))
   have q2008 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2007 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 210 _ _ q1978 q370 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 210 q1961 _ q1995 q370 q1957)) q530
   have q2009 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1963 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1977 _ q1954 q375 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q410 _ _ q375 q1970))
   have q2014 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q295
   have q2015 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q2014
   have q2016 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q296 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q297) _ q2015
   have q2017 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q2016
   have q2020 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q564 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
   have q2021 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q296 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q297) _ q2020
   let q2022 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q564
   have q2023 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q296
   have q2024 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q297) _ q2023
   have q2025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2022 _ q2024
   have q2026 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q2021 q2025
   have q2030 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q297
   have q2031 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q296) _ q2030
   have q2032 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q564) _ q2031
   have q2033 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q564 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q296 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q297))
   have q2039 := fun (q2010 : q296 = q296) (q2011 : q297 = q297) (q2012 : q297 ≤ 0) => have q2018 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q2010 :); have q2019 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2017
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q296 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q296))) q2018 :);
     have q2027 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q2011 :); have q2028 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2026 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q297
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q566 _ q297 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q297))) q2027 :); have q2029 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q2019 q2028 :);
     have q2034 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2032 q2033 q2012 :); have q2037 := (fun (q2013 : q295 < 1) => have q2035 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2034
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q295 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q295 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q564 _ q295 q2014)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1))) q2013) :); have q2036 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2029 q2035 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q2036 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q2037 :)
   have q2047 := fun (q2040 : q2 * q297 ≤ 0) (q2041 : 0 < q2) => have q2045 := (fun (q2042 : 0 < q297) => have q2043 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q2041 q2042 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q2043 q2040 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q2045 :)
   have q2058 := fun (q1952 : ¬0 < q294) => have q2048 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ q294 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1896 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q297 q2))) q1952 :); have q2049 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q2048 :);
     have q2050 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2047 q2049 q1879 :); have q2051 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2039 q309 q321 q2050 :);
     have q2052 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q557 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q2051 :);
     have q2053 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1963 _ q1978 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1958 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ q166))) q2009 q2052 :); have q2054 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 20999 _ _ _ _ q165
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 21000 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21000 _ _ q1978 q165 (@OAI.NumberTheory.HeckeWeil.Money.payRight 21000 q1995 _ _ q165 q1992)) q269) q2053 :);
     have q2055 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2008 q2054 :); have q2056 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2006 q2055 :); have q2057 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1990 q2056 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q2057 :)
   exact @le_of_mul_le_mul_left _ _ _ _ _ _ _ (@PosMulStrictMono.toPosMulReflectLE _ _ _ _ q1) (LE.le.trans (Eq.mp q64 q62) q1951) (Classical.byContradiction q2058))

omit [NNData] in
lemma log_ell (u : ParamV) : log (ell u) ≤ u.L ^ (1.01 : ℝ) := by
  rw [ell_eq, log_pow]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := log (ParamV.P u)
   let q3 := log (Nat.cast (Param.r u.base))
   have q4 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q5 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q4 2
   have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
   have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q11
   have q18 := fun (q6 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q7 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q9 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q6 :); have q10 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
     (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q7 :); have q16 := (fun
     (q8 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q13 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q12 q8 :); have q14 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q10 q13 :);
     have q15 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q9 q14 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q15 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q16 :)
   have q19 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q18 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
   have q20 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q5 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q19
   have q21 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
   have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q24 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
   have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q22 q25
   have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
   have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q27
   have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q28
   let q30 : ℝ := Nat.cast u.base.t
   have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q30
   have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q29 q31
   have q33 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q32 (Param.t_big u.base)
   have q34 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q33
   have q35 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q20 q34
   let q37 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q30)
   let q38 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q30
   have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q37) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)
   have q42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q41
   have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q37)
   have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q3) _ q43
   have q50 := fun (q36 : q37 = q38) (q39 : q37 ≤ q3) => have q45 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q44 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q36) :); have q48 := (fun (q40 : q3 < q38) =>
     have q46 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q37 q3 q44 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q39)
     (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q3 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)) q42 q40) :);
     have q47 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q45 q46 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q47 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q48 :)
   have q51 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q30 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q52 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
   have q53 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q51 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q52)
   have q54 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q30 q52
   have q55 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
   have q56 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
   have q57 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q56 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q30 q30 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q31))
   have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q55 q57
   have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q58 (Param.r_eq u.base)
   have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q61 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q50 q53 q60
   have q62 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q35 q61
   let q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q3
   have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q3
   have q71 := fun (q63 : q64 ≤ 0) => have q69 := (fun (q65 : 0 < q3) => have q67 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q66 q65 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q67 q63 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q69 :)
   let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q64
   let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q3
   let q80 := log q30
   let q91 := q64 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999
   let q93 := q64 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99
   let q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0 * q2
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 2047795200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q100
   let q102 := log q3
   let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 q102
   let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log 1) + q103
   let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838475739451630000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104
   have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q105 _ q101
   let q107 := log q64
   let q108 := OAI.NumberTheory.HeckeWeil.Money.scale 20684800000000 q107
   let q109 := q108 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q110 := log q93
   let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 q110
   let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log q2)
   let q113 := log q94
   let q114 := q112 + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 q113
   let q115 := q111 + q114
   let q116 := q109 + q115
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q106
   let q118 := log q91
   let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 q118
   let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0)) + q119
   let q121 := log q38
   let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 q121
   let q123 := q122 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 q80
   let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q123
   let q125 := q120 + q124
   let q126 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q117
   let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q105 + q116
   let q129 := q128 + q126
   let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q105 + q116 + q126
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payScale 204779520000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q129 q130 1 q127
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204779520000 204779520000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1) _ q132
   have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q105 _ q133
   have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q134
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q135
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payScale 204779520000 1 q129
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 409559040000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q105 + q116 + q126)
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q136
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204779520000 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q141
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q128 _ q142
   have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409559040000 409559040000 (log 1)
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q146
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838475739451630000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q149
   have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q150
   have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000000000 _ q120 q124 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000000000 _ _ q119 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000000000 _)))
   let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 819118080000 (log 1) + q103
   let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838475739451630000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q154) + q116
   have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q153
   have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q157
   have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q158
   let q160 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0)) + q119 + q124
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q159
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q161
   let q163 := q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q164 := q155 + q163
   have q165 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000000000 1 (q155 + (q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) q164 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q162
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0))
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q166
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q167
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q155 _ q169
   have q171 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q165 q170
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838475739451630000 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q173
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q175
   have q177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q163 _ q176
   let q178 := OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516699451630000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q154)
   let q179 := q178 + q116
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000000000 2 q164 (q179 + q163) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q177
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q181
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0))) _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q185
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q180 q186
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40755220480000 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q192
   have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q193
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q194
   have q196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q195
   let q197 := q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payScale 204779520000 1 (q179 + q197) (q179 + (q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q196
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))) _ q199
   have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0))) _ q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q201
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q202
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q198 q204
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 q109 _ q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ _ q108 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 204779520000 204779520000 _)))
   have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q206
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516289892590000 409559040000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   let q210 := OAI.NumberTheory.HeckeWeil.Money.scale 614338560000 (log 1) + q103
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q210 _ q209
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q211
   let q213 := q108 + OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q115
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q212
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q214
   let q216 := OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516289892590000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q210)
   let q217 := q216 + q213
   have q218 := OAI.NumberTheory.HeckeWeil.Money.payScale 204779520000 2 (q217 + q197)
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516699451630000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q210) + q213 + q197) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q215
   have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 614338560000 204779520000 (log 1)
   have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q219
   have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516699451630000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q220
   have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q221
   have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q213 _ q222
   have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q197 _ q223
   have q225 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q218 q224
   have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20684800000000 q107
   have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q228
   have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q115 _ q229
   have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q230
   let q232 := q160 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q231
   let q234 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q107 + OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   let q235 := q216 + (q234 + q115) + q232
   have q236 := OAI.NumberTheory.HeckeWeil.Money.payScale 204800000000 101 q235 (q217 + q232) q107 q233
   have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 q115 _ q234 q110 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000000000 q111 _ q114 q110
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 q110)))
   have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q237
   let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 q110
   let q240 := q239 + q114
   let q241 := q216 + (q234 + q240)
   let q242 := q241 + q232
   have q243 := OAI.NumberTheory.HeckeWeil.Money.payScale 204800000000 100 q235 q242 q110 q238
   have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000000000 q118
   have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0))) _ q245
   have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q246
   have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q247
   have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q248
   let q250 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q118
   let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0)) + q250 + q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q252 := q241 + q251
   have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 1000000 q252 q242 q118 q249
   have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480020480000 q234 _ q240 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480020480000 _ _ _ q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480020480000 q107)))
   have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q254
   let q256 := OAI.NumberTheory.HeckeWeil.Money.scale 20480020480000 q107
   let q257 := q256 + OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q258 := OAI.NumberTheory.HeckeWeil.Money.payScale 20480000 1000001 q252 (q216 + (q257 + q240) + q251) q107 q255
   have q260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ q114 q239 q113 (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ _ q112 q113
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000000000 q113)))
   have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q260
   have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q261
   have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0))
   have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q250 _ q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q265
   let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q113
   let q268 := q239 + (q112 + q267)
   have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q216 + (q257 + q268)) _ q266
   have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 (log q2)
   have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q267 _ q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q239 _ q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ q272
   have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q216 _ q273
   let q275 := OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0)) + q250
   let q276 := q275 + q124 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q274
   have q278 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 q277
   have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204779520000 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
   have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q256 _ q288
   let q290 := q239 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log q2) + q267)
   have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 (q256 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) q257 q290 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) q289
   let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 614338560000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q102
   let q293 := OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516289892590000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292
   let q294 := OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293
   have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ q291
   have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q295
   have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204779520000 q102
   have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 614338560000 (log 1)) _ q297
   have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516289892590000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q298
   have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q299
   have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q257 + q290) _ q300
   have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q301
   have q303 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q296 q302
   have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 _ q109 q290 q107 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 q256 q108 _ q107
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480020480000 204779520000 q107)))
   have q305 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q304
   have q314 := fun (q306 : 0 < q91) (q307 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999) (q308 : 0 ≤ q64) => have q312 := (fun (q309 : q64 ≤ 0) =>
     have q310 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpZeroPos _ _ q307 q308 q309 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q310 q306 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q312 :)
   have q317 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 299 0 q2
   have q322 := fun (q315 : 0 < q94) => have q320 := (fun (q316 : q2 ≤ 0) => have q318 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q317 q316 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q318 q315 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q320 :)
   have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204779520000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
   let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q80
   have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q122 + q329) _ q328
   have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q331
   let q333 := q109 + q290
   let q334 := q294 + q333
   have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q332
   have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 204779520000 q80
   have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q122 _ q336
   have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q337
   have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q339
   have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q340
   have q342 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q335 q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 204779520000 204779520000 q121
   have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q343
   have q345 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q344
   have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q345
   have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q346
   have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q347
   have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14193268531199999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1
   have q353 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q352
   have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ q353
   have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q354
   let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 q121
   let q357 := q275 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q356 + q329))
   let q358 := q357 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 40755220480000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q355
   let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q293 + q333 + q358
   have q361 := OAI.NumberTheory.HeckeWeil.Money.payScale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883830774589748 6931 q360 (q334 + q358) 1 q359
   have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838516289892590000 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838307745897480000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q363 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q362
   have q364 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q363
   have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q364
   have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q365
   let q367 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 40955903999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997676824035790070000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292) + q333 + q358
   have q368 := OAI.NumberTheory.HeckeWeil.Money.payScale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883830774589748 10000 q360 q367 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q366
   have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838348705897480000 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838475329892590000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q370
   have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q371
   have q373 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q372
   have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q373
   let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838348705897480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292
   let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q375 + q333 + q358
   have q377 := OAI.NumberTheory.HeckeWeil.Money.payScale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883847532989259 10000 q376 q367 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q374
   have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1
   have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q378
   have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q379
   have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q380
   have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q358 _ q381
   let q383 := OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q375 + q333
   let q384 := q383 + q358
   have q385 := OAI.NumberTheory.HeckeWeil.Money.payScale 2047795199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999883847532989259 6932 q376 q384 1 q382
   have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20275220480000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
   have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q387
   have q389 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q388
   have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q389
   have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q383 _ q390
   let q392 := q357 + (OAI.NumberTheory.HeckeWeil.Money.scale 409559040000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   let q393 := q383 + q392
   have q394 := OAI.NumberTheory.HeckeWeil.Money.payScale 4950005000 4096 q393 q384 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q391
   have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838348705897480000 94158995110000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ q395
   have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q396
   have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q397
   have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q392 _ q398
   let q400 := OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838442864892590000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q292)
   let q401 := q400 + q333
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payScale 4950005000 19022 q393 (q401 + q392) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q399
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 q329 _ q356 q80 q336)
   have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q275 _ q407
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q408
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q409
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0))) _ q245
   let q413 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q356 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 q80)
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q413 _ q412
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _ q414
   have q416 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q400 + (q109 + q268)) _ q415
   have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q400 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ q268 q109 q110 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000000000 q111 q239 _ q110
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480000000000 20480000000000 q110)))
   let q420 := q120 + q413 + (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q420 _ q419
   have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 20480000000000 q113
   have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q112 _ q422
   have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q423
   have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q109 _ q424
   have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q400 _ q425
   have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q420 _ q426
   have q433 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ q413 q120 q121 (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 q123 _ _ q121 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 q122 q356 _ q121 q343)))
   have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q400 + q116) _ q433
   let q435 := q120 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q123) + (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 q400 _ q116 q102 (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ _ _ q102
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 q292 q210 _ q102 q298)))
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 409559040000 204779520000 (log 1)
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q438
   have q440 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838442864892590000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q439
   have q441 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q440
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q441
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q442
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838442864892590000 409559040000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q444
   have q446 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q445
   have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q446
   have q448 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q447
   let q449 := OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838443274451630000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104) + q116
   have q450 := OAI.NumberTheory.HeckeWeil.Money.payScale 204779520000 2
     (OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838442864892590000
     (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q104) + q116 + q435) (q449 + q435) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q448
   have q451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))) _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ q124 q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 _ _ q123 _ q328))
   have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q449 _ q451
   have q453 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q450 q452
   let q455 := q449 + q126
   have q456 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000000000 4096 q455 (q449 + (q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 20480000000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0))
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 q126 _ q449 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ _ _ _ q183)))
   have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20477951999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998838443274451630000 32465000000000 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
   have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q457
   have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.scale 14195316326399999999999999999999999999999999999999999999999999999999999999999999999999999999999999194831098681543388 1 + OAI.NumberTheory.HeckeWeil.Money.scale 204779520000
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q458
   have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q459
   have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q460
   have q462 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000000000 6493 q455 q130 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q461
   have q471 := fun (q72 : q73 = q74 → q37 = q38 → 0 < q64 → q3 ≤ q37 → 0 < q38) (q75 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q76 : q38 ≤ q3) (q77 : q3 ≤ q37) (q78 : q37 = q38) (q79 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q80) (q81 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q82 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 6493 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q83 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q84 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)) (q85 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 2 0)) (q86 : log
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 299 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 11 0))
     (q87 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
     (q88 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q89 : log 1 = 0) (q90 : q2 ≤ q91) (q92 : q93 < q94) (q95 : log (rexp
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q96 : OAI.NumberTheory.HeckeWeil.Money.scale 1
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q97 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1000000 999999) (q98 : q73 = q74) => have q138 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q131 q137 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q96) :);
     have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q143 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q95) :); have q145 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q138 q144 :);
     have q152 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 409559040000 _) q151 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q89) :);
     have q172 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q171 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q86) :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q170 q187
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q85) :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q172 q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q152 q189 :);
     have q191 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q145 q190 :); have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q205 q207 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q84) :);
     have q226 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 q197 _ q217 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ _ q160 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ _ _ _ q201))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q83) :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q208 q226 :);
     have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q361 q368 q88 :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q377 q385 q87 :);
     have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q394 q402 q81 :); have q404 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q386 q403 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q369 q404 :);
     have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ q392 q401 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 204779520000 _ _ q357 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 204779520000 _ _ _ _ q140))) q410 q79 :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q443 q453 q75 :);
     have q463 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q456 q462 q82 :); have q464 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q454 q463 :); have q469 := (fun (q99 : 0 ≤ q64) =>
     have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q243 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpQ q64 100 99 q99)) :);
     have q259 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q258 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpQ q64 1000000 999999 q99)) :);
     have q279 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpNN _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99) q99 :); have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q279 q92 :);
     have q281 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q280 :); have q282 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q281 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q262 q278 q282 :);
     have q284 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q259 q283 :); have q285 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q244 q284 :); have q286 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q227 q285 :);
     have q287 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q191 q286 :); have q323 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q322 q280 :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q323 q90 :);
     have q325 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q314 q324 q97 q99 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q325 :); have q327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q305
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q326) :); have q349 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q72 q98 q78 q325 q77) :); have q350 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q348
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q349) :); have q351 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q327 q350 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q351 q405 :);
     have q417 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q323 q90 :); have q418 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20480000000000 _ q401 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 _ q333 q400 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480000000000 q268 q290 q109 _ q272))) q416 q417 :); have q428 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _
     (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99) q325 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q428 q92 :); have q430 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q421 q427 q429 :);
     have q431 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q418 q430 :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q411 q431 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q434 q436
     (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q38 q121 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q38) _ q3 q102 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) (q72 q98 q78 q325 q77) q76) :);
     have q465 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q437 q464 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q432 q465 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q406 q466 :);
     have q468 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q287 q467 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q468 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q469 :)
   let q477 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q64
   let q478 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q38
   let q479 := q478 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q37
   let q480 := q74 + q477 + q479
   have q481 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q480 (q74 + q73 + q479) q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q73 q74 q64
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)))
   let q482 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q3 + q477
   have q483 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q480 (q482 + q479) q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q479 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q477 q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q3)))
   have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q37
   have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q478 _ q487
   have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q488
   have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q38
   let q491 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
   have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q491 _ q490
   have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ q492
   let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q38 + q491
   have q497 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q482 + q496)
   have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q64)
   have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q496 _ q498
   have q507 := fun (q472 : q73 = q74) (q473 : q37 = q38) (q474 : 0 < q64) (q475 : q3 ≤ q37) => have q484 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q472 :);
     have q485 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q481 q483 q484 :); have q486 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q473 :);
     have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q489 q493 q486 :); have q495 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q485 q494 :);
     have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q497 q499 q474 :); have q501 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q3
     (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q74 _ q73 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q3))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q479 _ q37 q488) q475 :); have q505 := (fun (q476 : q38 ≤ 0) =>
     have q502 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q496 _ q38 q492)
     (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q476) q501 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q500 q502 :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q495 q503 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q504 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q505 :)
   have q508 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q507
   have q509 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q54 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q59)
   have q510 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
   have q511 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q509 q510
   have q512 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q513 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
   have q514 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
   have q515 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
   have q516 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 11 1 2 2 rfl
   have q517 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 299 24 1 11 rfl
   have q518 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1000001 6
   have q519 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1000001) (10 ^ 6)
   have q520 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1000000
   have q521 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
   have q522 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
   have q523 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
   have q524 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q522 q523
   have q525 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q526 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q527 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q525 q526
   have q528 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q524 q527
   have q529 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q521 q528
   have q530 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q529
   have q531 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
   have q532 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q530 q531
   have q533 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q520 q532
   have q534 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q535 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q533 q534
   have q536 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q519 q535
   have q537 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q518 q536
   have q538 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q537
   have q539 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) (OfScientific.ofScientific 1000001 true 6)) _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q538
   have q540 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q539 (@And.right _ _ (@ParamV.P_bounds u))
   have q541 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
   have q542 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q541 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q543 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 101 2
   have q544 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 101) (10 ^ 2)
   have q545 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
   have q546 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 2
   have q547 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q548 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q522 q547
   have q549 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1
   have q550 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl
   have q551 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q549 q550
   have q552 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q548 q551
   have q553 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q546 q552
   have q554 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q553
   have q555 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99 0
   have q556 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q554 q555
   have q557 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q545 q556
   have q558 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 100 0 0 99 100 99 rfl
   have q559 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q557 q558
   have q560 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q544 q559
   have q561 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q543 q560
   have q562 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q64 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q3 q3 _ _
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)) q561
   have q563 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) (OfScientific.ofScientific 101 true 2)) _ _ q542 q562
   have q566 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q567 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1000000 999999
   have q568 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q3
   have q572 := fun (q1 : @Not (@LE.le ℝ _ (Nat.cast 300 * q2) (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) (OfScientific.ofScientific 101 true 2)))) => have q564 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q563 q1 :);
     have q565 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q564 :); have q569 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q471 q508 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q5 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q19) q61 q511 q53 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q30
     (@exp_pos _) q33) q512 q513 q514 q515 q516 q517 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q540 q565 (@log_exp _) q566 q567 q568 :);
     have q570 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q71 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q569) :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q62 q570 :)
   exact Classical.byContradiction q572)

set_option maxHeartbeats 4000000 in
lemma root_budget [Pads] [NumberField F] {S : Finset Nat.Primes} {p : Nat.Primes}
    (hFK : F ≤ K) (hd : u.dim = X.g) (he : X.e ≤ u.Y)
    (hs : SmallPrimes u S) (hb : StartBudget S u p K)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (hc : 1 ≤ C) (hc' : C ≤ u.Y) (hr : 1 ≤ R) (hr' : R ≤ u.P)
    (hh : X.height x ≤ u.X^2 * R)
    [NumberField ((X.auto d).field K x)] (hun : Unram ((X.auto d).field K x) p) :
    RootBudget S u p ((X.auto d).field K x) := by
  have hdg := Set.ncard_le_ncard (rep.orbit hx) rep.finite
  rw [rep.card] at hdg
  refine to_root hb hs ((X.auto d).le_field _ _)
    (((rep.smooth hx).finrank_field hFK).trans_le (Nat.mul_le_mul_right _ hdg)) ?_ hun
    ((rep.cost hx).trans ?_)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _
     have q1 := @Nat.cast_mul ℝ semiring.toNonAssocSemiring (AV.e X) (ell u ^ AV.g X)
     have q2 := @congrArg _ Prop _ _ (fun _a => log _a ≤ stepCost u) q1
     have q3 := @congrArg _ Prop _ _ (fun _a => log (Nat.cast (AV.e X) * _a) ≤ stepCost u) (@Nat.cast_pow ℝ semiring (ell u) (AV.g X))
     have q4 := @congrArg _ Prop _ _ (fun _a => log (Nat.cast (AV.e X) * Nat.cast (ell u) ^ _a) ≤ stepCost u) (Eq.symm hd)
     have q5 := @Nat.cast_pos _ _ _ instIsOrderedRing instNontrivial (AV.e X)
     have q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     let q8 : ℝ := Nat.cast u.base.t
     have q9 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q8 q7
     have q10 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q11 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)))
     have q13 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q10 q12
     have q14 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q13 (Param.r_eq u.base)
     have q15 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q14)
     have q16 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q15
     have q17 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99))
     have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q20 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q18 q19
     have q21 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q20 (@And.left _ _ (@ParamV.P_bounds u))
     have q22 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q16 q21
     have q23 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ell u))
     have q25 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
     have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
     have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q19 q26
     have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q27 q28
     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q25 q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q24 q30
     have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q31 (ell_eq u)
     have q33 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q23 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q32)
     let q35 : ℝ := Nat.cast u.dim
     have q41 := fun (q34 : HPow.hPow (α := ℝ) (Nat.cast (ell u)) q35 ≤ OfNat.ofNat (nat_lit 0)) => have q39 := (fun (q36 : @LT.lt ℝ _ 0 (Nat.cast (ell u))) => have q37 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q35 q36 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q37 q34 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q39 :)
     have q45 := fun (q6 : ¬HPow.hPow (α := ℝ) (Nat.cast (ell u)) u.dim ≠ OfNat.ofNat (nat_lit 0)) => have q42 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)) (@OAI.NumberTheory.HeckeWeil.Money.Translate.nnpos _ q6)) :);
       have q43 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q41 q42 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q33 q43 :)
     have q46 := log_mul (LT.lt.ne' (Iff.mpr q5 (AV.e_pos X))) (Classical.byContradiction q45)
     have q47 := @congrArg _ Prop _ _ (fun _a => _a ≤ stepCost u) q46
     let q48 : ℝ := Nat.cast (AV.e X)
     let q49 := log q48
     have q50 := @congrArg _ Prop _ _ (fun _a => q49 + _a ≤ stepCost u) (log_pow (Nat.cast (ell u)) u.dim)
     have q51 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     have q52 := @add_le_add _ _ _ q51 (@covariant_swap_add_of_covariant_add _ _ _ q51) _ _ _ _ (@le_refl ℝ instPreorder q49) (@mul_le_mul_of_nonneg_left ℝ _ _ _ q35 _ _ (@IsOrderedRing.toPosMulMono ℝ _ _ instIsOrderedRing) (@log_ell u)
       (@Nat.cast_nonneg' ℝ _ _ q51 Real.instZeroLEOneClass _))
     let q54 := @HAdd.hAdd ℝ ℝ ℝ _ q49 (@HMul.hMul ℝ ℝ ℝ _ q35 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) (OfScientific.ofScientific 101 true 2)))
     let q56 := log q35
     let q57 := q8 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
     let q58 := log q57
     let q59 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q8
     let q60 := log q59
     let q61 := log (Nat.cast (Param.r u.base))
     let q62 := log q61
     let q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q61
     let q64 := q63 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99
     let q65 := q64 * q35
     let q66 := log q65
     let q67 := log q64
     let q68 := q67 + q56
     let q69 := log q63
     let q70 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) + q62
     let q71 := log q8
     let q72 := log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q71
     let q73 := q63 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49
     let q74 := log q73
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q74
     let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 51 q69
     let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q58
     let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q71
     let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q66
     let q81 := q49 + q65
     let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q65
     let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q49
     let q86 := log q49
     let q87 := q86 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 43325 q49
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q110
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q112
     let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 q62
     let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 q69
     let q116 := q115 + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     let q117 := OAI.NumberTheory.HeckeWeil.Money.scale 30075176435573304216283437928641969833115648 (log 1) + q114 + q116
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q113
     let q119 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q86
     let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q74 + q119
     let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 q60
     let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q121
     let q123 := q120 + q122
     let q124 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 q71
     let q125 := q124 + OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782400000000 q58
     let q126 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q127 := q123 + q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q127 _ q118
     let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 14742733546849658929550704866981357761331200 1 + q111
     let q130 := q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q131 := q130 + q117
     let q132 := q131 + q127
     let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 1 + q111
     let q134 := q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q135 := q134 + q117
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payScale 1503758821778665210814171896432098491655782399956675 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q132 (q135 + q127) 1 q128
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1503758821778665210814171896432098491655782399956675 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q139
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q127 _ q140
     let q142 := q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payScale 1503758821778665210814171896432098491655782399956675 1 q132 (q142 + q117 + q127)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q141
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1503758821778665210814171896432098491655782399956675 1503758821778665210814171896432098491655782399956675 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q147
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q148
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30075176435573304216283437928641969833115648 30075176435573304216283437928641969833115648 (log 1)
     have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q152
     have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q153
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q154
     let q156 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q123 + q156) _ q155
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
     have q161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q160
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q161
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q162
     let q164 := OAI.NumberTheory.HeckeWeil.Money.scale 60150352871146608432566875857283939666231296 (log 1) + q114
     let q165 := q130 + (q164 + q116)
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q163
     let q167 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q168 := q123 + q167
     let q169 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 1 (q165 + q168) (q165 + (q123 + q169)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q166
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q171
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q172
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q173
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q174
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q175
     have q177 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q170 q176
     have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15037588217786652108141718964320984916557824 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q115 _ q178
     have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q164 _ q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q180
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q181
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000091099182476142616307516488262422391657857024 30075176435573304216283437928641969833115648
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q186
     have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q187
     let q189 := OAI.NumberTheory.HeckeWeil.Money.scale 45112764653359956324425156892962954749673472 (log 1) + q114
     let q190 := q115 + OAI.NumberTheory.HeckeWeil.Money.scale 30075176435573304216283437928641969833115648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     let q191 := q189 + q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q188
     have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q192
     let q194 := q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000091099182476142616307516488262422391657857024
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q195 := q194 + q191
     have q196 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 2 (q195 + q168) (q130 + q191 + q168) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q193
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 45112764653359956324425156892962954749673472 15037588217786652108141718964320984916557824 (log 1)
     have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q197
     have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q198
     have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q199
     have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q168 _ q200
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q196 q201
     have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q171
     have q204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q203
     have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q125 _ q204
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q205
     have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q206
     have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782400000000 _ _ q124 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1503758821778665210814171896432098491655782400000000 q58))
     have q210 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q209
     have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q210
     let q212 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q58
     let q213 := q124 + q212
     let q214 := q213 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q215 := q195 + (q123 + q214)
     let q216 := q125 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q217 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 100000000 q215 (q195 + (q123 + q216)) q58 q211
     have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q124 _ q212 q71
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 15037588217786652108141718964320984916557824 15037588217786652108141718964320984916557824 q71))
     have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q218
     have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q195 _ q219
     let q221 := OAI.NumberTheory.HeckeWeil.Money.scale 30075176435573304216283437928641969833115648 q71 + q212 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q222 := q123 + q221
     let q223 := q195 + q222
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 1 q215 q223 q71 q220
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ q190 q189 q69
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ q115 _ q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 q69)))
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q222 _ q228
     let q230 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q69
     let q231 := q230 + OAI.NumberTheory.HeckeWeil.Money.scale 30075176435573304216283437928641969833115648 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     let q232 := q194 + (q189 + q231)
     let q233 := q232 + q222
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 51 q233 q223 q69 q229
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q221 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q120 _ q122 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ _ q119 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 14742733546849658929550704866981357761331200 q74)))
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q235
     let q237 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998233809610244022584362718689120110940885352448 q74 + q119
     let q238 := q237 + q122
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 50 q233 (q232 + (q238 + q221)) q74 q236
     have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q214 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ q122 q237 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ _ q121 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 _)))
     have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q242
     have q244 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q243 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q232 q71
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q214 q221 q238 q71 q218))
     have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15037588217786652108141718964320984916557824 15037588217786652108141718964320984916557824 q60
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q245
     have q247 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q237 _ q246
     have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q214 _ q247
     have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q248
     let q251 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q62
     let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 45112764653359956324425156892962954749673472 (log 1) + q251
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q230 _ q178)
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q253
     let q255 := OAI.NumberTheory.HeckeWeil.Money.scale 30075176435573304216283437928641969833115648 q60
     let q256 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q255
     let q257 := q237 + q256
     let q258 := q257 + q214
     have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q254
     have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 q62
     have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 45112764653359956324425156892962954749673472 (log 1)) _ q260
     have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q231 _ q261
     have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q262
     have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q263
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q259 q264
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 q69
     have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _ q266
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q267
     have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q268
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q269
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 69831534543583962341055575297936878441857024 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000021267647932558653966460912964485513216000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q276
     have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q277
     let q279 := q252 + q116
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q278
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q280
     let q282 := q129 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 69831534543583962341055575297936878441857024
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q283 := q282 + q279 + q258
     have q284 := OAI.NumberTheory.HeckeWeil.Money.payScale 2169300089120982704579013122377522348031999999937500000000000000000000000000000000000000000000000000000000002126764793255865396646091296448551321600 10000 q283 (q194 + q279 + q258)
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q281
     have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 1
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q285
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 69831534543583962341055575297936878441857024
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q286
     have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q287
     have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q288
     let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000029485467093699317859101409733962715522662400 1 + q111
     let q291 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 69831534543583962341055575297936878441857024
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q292 := q291 + q279 + q258
     have q293 := OAI.NumberTheory.HeckeWeil.Money.payScale 2169300089120982704579013122377522348031999999937500000000000000000000000000000000000000000000000000000000002126764793255865396646091296448551321600 6932 q283 q292 1 q289
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 69831534543583962341055575297936878441857024 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q296
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q297
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q298
     let q300 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q301 := q300 + q279
     let q302 := q301 + q258
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 3671286185983069362339286856523677958144 19021 q302 q292 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q299
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q159
     have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q304
     have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q213 _ q305
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q257 _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q301 _ q307
     let q309 := q213 + (OAI.NumberTheory.HeckeWeil.Money.scale 3007517643557330421628343792864196983311564799913350 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payScale 3671286185983069362339286856523677958144 4096 q302 (q301 + (q257 + q309)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q308
     let q314 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q121
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q314 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 _ _ q119 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q74))
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q315
     let q317 := q189 + q116
     let q318 := q300 + q317
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q316
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q320
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q321
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q322
     let q324 := OAI.NumberTheory.HeckeWeil.Money.scale 14742733546849658929550704866981357761331200 q74
     let q325 := q324 + q119 + q314 + q309
     have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q325 _ q323
     let q327 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q317
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payScale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 1 (q318 + q325)
       (q327 + q325) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q326
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 _ _ q314 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q119 _ q324 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q86)))
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q327 _ q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q328 q330
     have q332 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q73
     have q333 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q49
     have q334 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q333 1
     have q341 := fun (q335 : q79 < q74) (q336 : 0 < q73) => have q339 := (fun (q337 : q73 ≤ q82) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q73 q74 q332 _ q82 q79
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q65 q66 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q65) 1) q336 q337) q335 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q339 :)
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 q212 _ q124 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1503758821778665210814171896432098491655782399956675 q58))
     let q350 := q324 + OAI.NumberTheory.HeckeWeil.Money.scale 43386001782419654091580262447550446960639999998749999999999999999999999999999999999999999999999999999999996438133753394345850866335968506259166248042496 q86 + q314
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q350 _ q349
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q327 _ q351
     let q354 := q124 + OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675 q58 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ _ q314 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 14742733546849658929550704866981357761331200 _ _ q324 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 43386001782419654091580262447550446960639999998749999999999999999999999999999999999999999999999999999999996423391019847496191936785263639277808486711296 14742733546849658929550704866981357761331200 q86)))
     let q356 := q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000106136770693929268415658207226743376574414848
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q357 := q356 + q317
     have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q355
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 14742733546849658929550704866981357761331200 1
     have q360 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q359
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000106136770693929268415658207226743376574414848
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q360
     have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q361
     let q363 := q350 + q354
     have q364 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q362
     have q365 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q358 q364
     have q366 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 1887069893996756342982490222973613793450393600
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q366
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q368
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _ q369
     let q371 := q327 + q363
     have q372 := OAI.NumberTheory.HeckeWeil.Money.payScale 14742733546849658929550704866981357761331200 128 q371 (q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000106136770693929268415658207226743376574414848
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q317 + q363) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q370
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q372
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q365 q373
     let q375 := q324 + OAI.NumberTheory.HeckeWeil.Money.scale 43386001782419654091580262447550446960639999998749999999999999999999999999999999999999999999999999999999996423391019847496191936785263639277808486711296 q86 + q314
     let q376 := q375 + q354
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 340282366920938463463374607431768211456 (q357 + q376) q371 q87 q374
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 43325 43325 q49
     have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 1) _ q378
     have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000106136770693929268415658207226743376574414848
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q379
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ q380
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q381
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 15037588217786652108141718964320984916557824 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 43325 _ _ q124 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1503758821778665210814171896432098491655782399956675 43325 q58))
     have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q387
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q388
     have q391 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 _ _ q314 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 q119 _ q324 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 q86)))
     have q392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q391
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 _ q120 q314 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 q324 _ q119 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998204324143150323266503617279386148225362690048 q74)))
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q357 _ q393
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ q189 q116 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ _ q114 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30075176435573304216283437928641969833115648 15037588217786652108141718964320984916557824 _)))
     let q398 := q120 + q314 + q126
     have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ q397
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000106136770693929268415658207226743376574414848 15037588217786652108141718964320984916557824
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q401
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q117 _ q402
     have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q398 _ q403
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 1 (q356 + q117 + q398) (q135 + q398) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q404
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15037588217786652108141718964320984916557824 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q406
     have q408 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q407
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q408
     have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q409
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q405 q410
     have q420 := fun (q55 : q56 ≤ q58 → log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q60 ≤ q62 → log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1 → q66 = q68 → q69 = q70 → q60 = q72 → OAI.NumberTheory.HeckeWeil.Money.scale 100 q67 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q69 → q75 = q76 → q77 = q78 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q71 → OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → log 1 = 0 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q79 < q74)
       (q80 : q81 = q81 → q73 < q81 → q82 < q73 → q73 ≤ q83) (q84 : q81 = q81 → q73 < q81 → q82 < q73 → q73 < q83) (q85 : q49 ≤ q58 → OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q87 ≤ q49 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58 → log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q60 ≤ q62 → log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1 → q69 = q70 → q60 = q72 → q75 = q76 → q77 = q78 → OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) → log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → log 1 = 0 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q86 < q74)
       (q88 : q49 ≤ q58) (q89 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) (q90 : q56 ≤ q58)
       (q91 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q92 : q60 ≤ q62) (q93 : log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q94 : q66 = q68) (q95 : 0 < q73) (q96 : q69 = q70) (q97 : q60 = q72) (q98 : q77 = q78) (q99 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q71) (q100 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q101 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q102 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
       (q103 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q104 : log 1 = 0) (q105 : q73 < q81) (q106 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q107 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q108 : q81 = q81) => have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q143 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q107) :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q149
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q106) :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q150 :); have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 30075176435573304216283437928641969833115648 _) q157 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104) :); have q183 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q177 q182
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q102) :); have q184 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q158 q183 :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q184 :);
       have q208 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q202 q207 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q101) :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q98 :);
       have q226 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q217 q224 q225 :); have q227 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q208 q226 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q244 q249
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q97) :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q265 q270 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q96) :);
       have q272 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q250 q271 :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q284 q293 q103 :);
       have q311 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q310 q100 :); have q312 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q294 q311 :); have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q301 q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ q257 q309 q60 q247))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q301 _ _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q279 _ q300 q62
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q252 q189 q116 q62 q261))) q92 :); have q353 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 _ _ q327 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 _ q309 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 _ _ q213 _ q146))) q352 q89 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q389 q88 :);
       have q412 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q399 q411 q91 :); have q418 := (fun (q109 : 0 ≤ q63) => have q240 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 50 49 q109 :);
       have q241 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q234 q239 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q240) :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q241 q272 :);
       have q274 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q227 q273 :); have q275 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q185 q274 :); have q342 := (OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 100 99 q109 :);
       have q343 := (q55 q90 q91 q92 q93 q94 q96 q97 q342 q240 q98 q99 q100 q101 q102 q103 q104 q106 q107 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q341 q343 q95 :);
       have q345 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q332 _ q83 _ q334 q95 (q84 q108 q105 q344) :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q319 q331 q345 :);
       have q347 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q313 q346 :); have q348 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q312 q347 :); have q383 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ q332 _ q83 _ q334 q95
       (q80 q108 q105 q344) :); have q384 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q333 128 q383 :); have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q377 q382 q384 :);
       have q386 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q353 q385 :); have q395 := (q85 q88 q384 q89 q91 q92 q93 q96 q97 q240 q98 q100 q101 q102 q103 q104 q106 q107 :);
       have q396 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q392 q394 q395 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q396 q412 :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q390 q413 :);
       have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q386 q414 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q348 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q275 q416 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q417 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q418 :)
     have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1109118890880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q440
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) _ q441
     let q443 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 q62
     let q444 := OAI.NumberTheory.HeckeWeil.Money.scale 11313024000000 q69
     let q445 := q443 + q444
     let q446 := OAI.NumberTheory.HeckeWeil.Money.scale 11091200000000 q67
     let q447 := OAI.NumberTheory.HeckeWeil.Money.scale 11091200000000 q74 + q446
     let q448 := q445 + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q447)
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q442
     let q450 := OAI.NumberTheory.HeckeWeil.Money.scale 11091200000000 q56
     let q451 := OAI.NumberTheory.HeckeWeil.Money.scale 11091200000000 q66 + q450
     let q452 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 q60
     let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q452
     let q454 := q451 + q453
     let q455 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 q71
     let q456 := q455 + OAI.NumberTheory.HeckeWeil.Money.scale 11091200000000 q58
     let q457 := q456 + (OAI.NumberTheory.HeckeWeil.Money.scale 110911889088 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     let q458 := q454 + q457
     have q459 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q449
     let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) + q448
     let q461 := q460 + q458
     have q462 := OAI.NumberTheory.HeckeWeil.Money.payScale 110911889088 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q461
       (OAI.NumberTheory.HeckeWeil.Money.scale 1109118890880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625
       (log 1)) + q448 + q458) 1 q459
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 110911889088 110911889088 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) _ q464
     have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q465
     have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 110911889088 1 q461 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 221823778176
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625
       (log 1)) + q448 + q458) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q467
     have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 110911889088 110911889088 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q470
     have q472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q456 _ q471
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q472
     have q474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q473
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 221824000000 (log 1)
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q477
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q478
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q479
     have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q454 + (q456 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))) _ q480
     have q483 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q484 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q483
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q484
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q456 _ q485
     have q487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q486
     let q488 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989978413015625 (log 1)) + q448
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q488 _ q487
     let q490 := q454 + (q456 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912000000 1 (q488 + q490) (q488 + (q454 + (q456 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q489
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
     have q493 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q492
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q493
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q456 _ q494
     have q496 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q495
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q488 _ q496
     have q498 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q491 q497
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 110912000000 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q447 _ q499
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q500
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989978413015625 (log 1))) _ q501
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q502
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625 221824000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1)) _ q507
     have q509 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q508
     let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q447
     let q511 := q445 + q510
     have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q509
     have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q512
     let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1)) + q511
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912000000 2 (q514 + q490) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + q511 + q490) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q513
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 110912000000 (log 1)
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q516
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q517
     have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q518
     have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ q519
     have q521 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q515 q520
     have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q492
     have q523 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q522
     have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q456 _ q523
     have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q524
     have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q525
     have q528 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11091200000000 q58
     have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q455 _ q528
     have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q529
     have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q530
     have q532 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q531
     let q533 := q455 + q212
     let q534 := q514 + (q454 + (q533 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))
     have q535 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912 100000000 q534 (q514 + (q454 + (q456 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) q58 q532
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912 q455 _ q212 q71 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 110912000000 110912 q71))
     have q537 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q536
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q537
     let q539 := q454 + (OAI.NumberTheory.HeckeWeil.Money.scale 110912110912 q71 + q212 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))))
     let q540 := q514 + q539
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912 1 q534 q540 q71 q538
     have q545 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11313024000000 _ q445 q510 q69 (@OAI.NumberTheory.HeckeWeil.Money.payRight 11313024000000 q230 q444 q443 q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11313024000000 q69)))
     have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q545
     let q547 := q443 + q230
     let q548 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + (q547 + q510) + q539
     have q549 := OAI.NumberTheory.HeckeWeil.Money.payScale 221824000000 51 q548 q540 q69 q546
     have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 _ _ q446 q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11091200000000 11091200000000 q74))
     have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q550
     have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q551
     have q553 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q552
     let q554 := OAI.NumberTheory.HeckeWeil.Money.scale 22182400000000 q74
     let q555 := q554 + q446
     let q556 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + (q547 + (OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q555)) + q539
     have q557 := OAI.NumberTheory.HeckeWeil.Money.payScale 221824000000 50 q548 q556 q74 q553
     have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 11091200000000 _ q446 q554 q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11091200000000 q67))
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q559
     have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q560
     have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q561
     let q563 := q554 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q67
     let q564 := OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q563
     let q565 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + (q547 + q564) + q539
     have q566 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912000000 100 q565 q556 q67 q562
     have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11202112000000 q547 _ q564 q69 (@OAI.NumberTheory.HeckeWeil.Money.payRight 11202112000000 q230 _ q443 q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11202112000000 q69)))
     have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q567
     let q569 := OAI.NumberTheory.HeckeWeil.Money.scale 11202112000000 q69
     let q570 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + (q443 + q569 + q564)
     have q571 := OAI.NumberTheory.HeckeWeil.Money.payScale 110912000000 101 q565 (q570 + q539) q69 q568
     let q573 := OAI.NumberTheory.HeckeWeil.Money.scale 110912 q71 + q212
     let q574 := q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 110912000000 _ q453 q451 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 _ _ q452 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 110912000000 _)))
     have q576 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q570 _ q575
     have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 _ _ q212 q71 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 110912 110912000000 q71))
     have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q454 _ q577
     have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q570 _ q578
     have q580 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q576 q579
     have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 110912000000 110912000000 q60
     have q582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q581
     have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q451 _ q582
     have q584 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q583
     have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q570 _ q584
     have q591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ q499
     have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q251 + q569) _ q591
     have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q592
     let q594 := OAI.NumberTheory.HeckeWeil.Money.scale 221824000000 q60
     let q595 := OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q594
     let q596 := q451 + q595 + q574
     have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q593
     have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 110912000000 q62
     have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q569 _ q598
     have q600 := OAI.NumberTheory.HeckeWeil.Money.payLeft 110912000000 (q251 + q569) (q443 + q569) q564 q62 q599
     have q601 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q600
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q601
     have q603 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q597 q602
     have q604 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11202112000000 110912000000 q69
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q251 _ q604
     let q606 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q563
     have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q606 _ q605
     have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q607
     have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q608
     have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 _ q451 q595 q66 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 _ _ q450 q66
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11091200000000 q66)))
     let q612 := q251 + q444
     have q613 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625
       (log 1)) + (q612 + q606)) _ q611
     have q614 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 11091200000000 _ q446 q554 q67 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11091200000000 q67))
     have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q612 _ q614
     have q616 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1))) _ q615
     let q617 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q66
     let q618 := q617 + q450
     have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q618 + q595 + q574) _ q616
     have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 q618 _ q595 q56 (@OAI.NumberTheory.HeckeWeil.Money.payRight 11091200000000 q450 _ q617 q56
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11091200000000 11091200000000 q56)))
     let q621 := OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0)) + q555
     let q622 := q612 + q621
     let q623 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515053015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1)) + q622
     have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q623 _ q620
     have q625 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q619 q624
     have q629 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 515053015625 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1)) _ q629
     have q631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q630
     have q632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q631
     let q633 := q617 + OAI.NumberTheory.HeckeWeil.Money.scale 22182400000000 q56
     let q634 := q633 + q595
     let q635 := q634 + q574
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q635 _ q632
     let q637 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 (log 1)) + q622
     let q638 := q637 + q635
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payScale 27078125 19021 q638 (q623 + q635) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q636
     have q640 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))) _ q483
     have q641 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q640
     have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q641
     have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q642
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q643
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payScale 27078125 4096 q638 (q637 + (q634 + (q573 + (OAI.NumberTheory.HeckeWeil.Money.scale 221823778176 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))))) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q644
     have q647 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 110912 110911889088 q71
     have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q647
     have q649 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110911889088 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0)))) _ q648
     have q650 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q649
     have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q650
     let q653 := q533 + (OAI.NumberTheory.HeckeWeil.Money.scale 110911889088 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))))
     have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q653 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 _ q595 q633 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 _ _ q594 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625 _)))
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q654
     have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989867501015625 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989534765015625
       (log 1)
     have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q656
     have q658 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q657
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q658
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q633 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q594) + q653) _ q659
     have q665 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q581
     have q666 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q633 _ q665
     have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q653 _ q666
     have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979402266031250
       (log 1)) + q622) _ q667
     have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q444 _ q598
     have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q621 _ q669
     have q671 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999979402266031250 (log 1))) _ q670
     let q672 := q633 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q452) + q653
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q671
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625
       (log 1)
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q675
     have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q676
     let q678 := q445 + q621
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q677
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q679
     have q681 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) _ q681
     have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q682
     have q684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q678 _ q683
     have q685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q672 _ q684
     let q686 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) + q678
     have q687 := OAI.NumberTheory.HeckeWeil.Money.payScale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 1
       (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625
       (log 1)) + q678 + q672) (q686 + q672) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q685
     have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q653 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 _ q453 q633 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 _ _ q452 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 _)))
     have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q686 _ q688
     have q690 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q687 q689
     have q693 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11091200000000 11091200000000 q56
     have q694 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q617 _ q693
     have q695 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q453 _ q694
     have q696 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q653 _ q695
     have q697 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q686 _ q696
     have q699 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 110912000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 _ q554 q446 q74 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 11091200000000 11091200000000 q74))
     have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q445 _ q699
     have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1))) _ q700
     let q702 := q618 + q453
     let q703 := q702 + q457
     have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q703 _ q701
     have q705 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625 11091200000000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) _ q705
     have q707 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q706
     have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q707
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q703 _ q708
     let q710 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3199996800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) + q448
     have q711 := OAI.NumberTheory.HeckeWeil.Money.payScale 11091200000000 1 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 3199996799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989645677015625
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625
       (log 1)) + q448 + q703) (q710 + q703) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q709
     have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 11091200000000 q66
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q450 _ q712
     have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q453 _ q713
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q714
     have q716 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q710 _ q715
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q711 q716
     have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000736877015625 1599998400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1599998399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999989756589015625 (log 1)) _ q719
     have q721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 110911889088
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q720
     have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q448 _ q721
     have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q458 _ q722
     have q724 := OAI.NumberTheory.HeckeWeil.Money.payScale 159999840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q461 (q710 + q458) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q723
     have q733 := fun (q421 : q56 ≤ q58) (q422 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q423 : q60 ≤ q62)
       (q424 : log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q425 : q66 = q68) (q426 : q69 = q70) (q427 : q60 = q72)
       (q428 : OAI.NumberTheory.HeckeWeil.Money.scale 100 q67 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q69) (q429 : q75 = q76) (q430 : q77 = q78) (q431 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q71) (q432 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q433 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q434 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
       (q435 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q436 : log 1 = 0) (q437 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q438 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
       have q469 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q462 q468 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q438) :); have q475 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q467 q474
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q437) :); have q476 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q469 q475 :); have q482 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 221824000000 _) q481 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q436) :); have q504 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q498 q503
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q434) :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q482 q504 :); have q506 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q476 q505 :);
       have q527 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q521 q526 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q433) :); have q542 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q430 :);
       have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q541 q542 :); have q544 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q527 q543 :); have q558 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q549 q557
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q429) :); have q572 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q566 q571 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q428) :);
       have q586 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q580 q585 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q427) :); have q587 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q572 q586 :);
       have q588 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q558 q587 :); have q589 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q544 q588 :); have q590 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q506 q589 :);
       have q610 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q603 q609 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q426) :); have q626 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q425 :);
       have q627 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q613 q625 q626 :); have q628 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q610 q627 :);
       have q646 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q639 q645 q432 :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 110911889088 _ _ q637 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 110911889088 _ _ q634 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 110911889088 _ _ q573 _ q471))) q651 q431 :);
       have q661 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q655 q660 q424 :); have q662 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q652 q661 :); have q663 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q646 q662 :);
       have q664 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q628 q663 :); have q674 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q668 q673 q423 :);
       have q691 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q680 q690 q422 :); have q692 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q674 q691 :); have q698 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q697
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 11091200000000 _ _ q686 q58 (@OAI.NumberTheory.HeckeWeil.Money.payRight 11091200000000 q653 q457 _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11091200000000 q533 q456 _ q58 q529))) q421 :); have q725 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q724
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 159999840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q461 _ _ q459) q435 :); have q731 := (fun (q439 : q74 ≤ q79) =>
       have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q704 q717 q439 :); have q726 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q718 q725 :); have q727 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q698 q726 :);
       have q728 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q692 q727 :); have q729 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q664 q728 :); have q730 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q590 q729 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q730 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q731 :)
     have q734 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q733
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q49)
     let q740 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q81
     let q741 := q740 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q73
     have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q739
     let q743 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q49
     have q744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q743 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q65)
     have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q741 _ q744
     have q746 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q742 q745
     have q749 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q740 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q73)
     let q750 := q743 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q65
     have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q749
     let q752 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q73
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q752 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q81)
     have q754 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q750 _ q753
     let q757 := q743 + q82
     let q758 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q81
     let q759 := q758 + q752
     have q760 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q757 + q759) (q750 + q759) q65 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q750 _ q65 q744)
     have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q757 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q752 _ q758 q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q73))
     have q768 := fun (q735 : q81 = q81) (q736 : q73 < q81) (q737 : q82 < q73) => have q747 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q735 :); have q748 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q81))) q746 q747 :);
       have q755 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q751 q754 q736 :); have q756 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q748 q755 :);
       have q762 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q760 q761 q737 :); have q766 := (fun (q738 : q83 < q73) => have q763 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q757 _ q49 q739)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q73
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q758 q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73))) q738 :); have q764 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q762 q763 :);
       have q765 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q756 q764 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q765 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q766 :)
     have q769 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q768
     have q780 := fun (q770 : q81 = q81) (q771 : q73 < q81) (q772 : q82 < q73) => have q774 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q81 q81
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q741 _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q740 q758 _ q81 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q81))) q746
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q81 q81 q770)) (@OAI.NumberTheory.HeckeWeil.Money.payLt 1 _ _ _ q73 q81 q751 q754 q771) :); have q778 := (fun (q773 : q83 ≤ q73) =>
       have q775 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q757 _ q49 q739))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q73 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q758 q73 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q73))) q773 :);
       have q776 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q82 q73 q760 q761 q772) q775 :); have q777 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q774 q776 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q777 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q778 :)
     have q781 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q780
     let q800 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998249142053132746229649451422181771552957136896 (log 1) + q114 + q116
     let q801 := q130 + q800
     let q802 := OAI.NumberTheory.HeckeWeil.Money.scale 14742733546849658929550704866981357761331200 q86
     let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q121
     let q804 := q324 + q802 + q803
     let q805 := q804 + q126
     let q806 := q801 + q805
     let q807 := q134 + q800
     have q808 := OAI.NumberTheory.HeckeWeil.Money.payScale 1503758821778665210814171896432098491655782399956675 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q806 (q807 + q805) 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q130 q134 _ _ q113))
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payScale 1503758821778665210814171896432098491655782399956675 1 q806 (q142 + q800 + q805)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1503758821778665210814171896432098491655782399956675 q801 _ q805 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1503758821778665210814171896432098491655782399956675 q130 q142 q800 _ q139))
     have q812 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998249142053132746229649451422181771552957136896 30075176435573304216283437928641969833115648
       (log 1)
     have q813 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q812
     have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q813
     have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q814
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q804 + q156) _ q815
     let q818 := q130 + (OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998279217229568319533865734860110413522790252544 (log 1) + q114 + q116)
     let q819 := q804 + q167
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 1 (q818 + q819) (q818 + (q804 + q169)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q167 q169 q804 _ q162))
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q174
     have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q818 _ q821
     have q823 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q820 q822
     have q827 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998264179641350532881757593141146092537873694720 15037588217786652108141718964320984916557824
       (log 1)
     have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q827
     have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _ q828
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q829
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q819 _ q830
     have q832 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 2 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30075176435573304216283437928641969833115648 _ _ q819 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30075176435573304216283437928641969833115648 q194 q130 _ _ q188))) q831
     let q835 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998264179641350532881757593141146092537873694720 (log 1) + q114
     let q836 := q835 + q190
     let q837 := q194 + q836
     let q838 := q837 + (q804 + q214)
     have q839 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 100000000 q838 (q837 + (q804 + q216)) q58
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782400000000 _ _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782400000000 q214 q216 q804 q58 q209))
     let q840 := q804 + q221
     let q841 := q837 + q840
     have q842 := OAI.NumberTheory.HeckeWeil.Money.payScale 15037588217786652108141718964320984916557824 1 q838 q841 q71 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q837 q71
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q214 q221 q804 q71 q218))
     have q845 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q840 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ q836 q194 q69
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q231 q190 q835 q69 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q230 q115 _ q69 q266)))
     let q846 := q194 + (q835 + q231)
     let q847 := q846 + q840
     have q848 := OAI.NumberTheory.HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 51 q847 q841 q69 q845
     have q849 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q221 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ _ q803 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q324 _ q802 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 14742733546849658929550704866981357761331200 q74)))
     have q850 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q846 _ q849
     let q851 := OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400 q74 + q802
     let q852 := q851 + q803
     have q853 := OAI.NumberTheory.HeckeWeil.Money.payScale 294854670936993178591014097339627155226624 50 q847 (q846 + (q852 + q221)) q74 q850
     have q855 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q214 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ q803 q851 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ _ q121 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 15037588217786652108141718964320984916557824 _)))
     have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q846 _ q855
     have q857 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q856 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q846 q71
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q214 q221 q852 q71 q218))
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q245
     have q859 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q851 _ q858
     have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q214 _ q859
     have q861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q846 _ q860
     let q863 := OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998264179641350532881757593141146092537873694720 (log 1) + q251
     have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q863 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q230 _ q178)
     have q865 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q864
     let q866 := q851 + (OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q255) + q214
     have q867 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q865
     have q868 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q194 q62
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q863 q835 q231 q62 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q251 q114 _ q62 q260)))
     have q869 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q867 q868
     let q875 := q863 + q116
     let q876 := q282 + q875 + q866
     have q877 := OAI.NumberTheory.HeckeWeil.Money.payScale 2169300089120982704579013122377522348031999999937500000000000000000000000000000000000000000000000000000000002126764793255865396646091296448551321600 10000 q876 (q194 + q875 + q866)
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000021267647932558653966460912964485513216000000 _ _ q866 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000021267647932558653966460912964485513216000000 q282 q194 _ _ q278))
     let q878 := q291 + q875 + q866
     have q879 := OAI.NumberTheory.HeckeWeil.Money.payScale 2169300089120982704579013122377522348031999999937500000000000000000000000000000000000000000000000000000000002126764793255865396646091296448551321600 6932 q876 q878 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 _ _ q866 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557823999566750000000000000000000000000000000000000000000000000000000014742733546849658929550704866981357761331200 q282 q291 q875 _ q287))
     have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 q256 _ q851 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 _ _ q255 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248 _)))
     let q884 := q300 + q875
     have q885 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q884 _ q883
     have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998264179641350532881757593141146092537873694720 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998219066876697172925433167984253129583124021248
       (log 1)
     have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q251 _ q886
     have q888 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q887
     have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ q888
     have q890 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q851 + q256 + q309) _ q889
     let q892 := q851 + q314 + q309
     have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 43386001782419654091580262447550446960639999998749999999999999999999999999999999999999999999999999999999996483246518047705807190761125399222120997715968 (log 1)) _ q260
     have q894 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q893
     have q895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ q894
     have q896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q892 _ q895
     have q900 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998249142053132746229649451422181771552957136896 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072
       (log 1)
     have q901 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ q900
     have q902 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q901
     have q903 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q300 _ q902
     have q904 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q892 _ q903
     have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q906 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q905
     have q907 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q906
     have q908 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ q907
     have q909 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q892 _ q908
     let q910 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q800
     have q911 := OAI.NumberTheory.HeckeWeil.Money.payScale 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072 1 (q300 + q800 + q892)
       (q910 + q892) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q909
     have q912 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q913 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q912
     have q914 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q851 _ q913
     have q915 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q914
     have q916 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ q915
     have q917 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q911 q916
     have q919 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ q851 q803 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q324 _ q802 q74
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 14742733546849658929550704866981357761331200 q74)))
     have q920 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ q919
     have q921 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ _ q803 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 14742733546849658929550704866981357761331200 q802 _ q324 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 14742733546849658929550704866981357761331200 q86)))
     have q922 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ q921
     let q925 := q324 + OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400 q86 + q803
     have q926 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q925 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 _ _ q213 _ q146)
     have q927 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ q926
     have q928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q910 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 _ q354 q925 q58 q349)
     have q930 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 _ _ q803 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 14742733546849658929550704866981357761331200 q802 _ q324 q86
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14742733546849658929550704866981357761331200 14742733546849658929550704866981357761331200 q86)))
     have q931 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q807 _ q930
     have q932 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q931 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q807 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q134 _ q800 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14742733546849658929550704866981357761331200 q133 q290 _ _ q360)))
     have q933 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 21693000891209827045790131223775223480319999999374999999999999999999999999999999999999999999999999999999998234104464914959577541309703217450568040579072 1887069893996756342982490222973613793450393600
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q934 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q933
     have q935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q934
     have q936 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ q935
     let q937 := q925 + q354
     have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q937 _ q936
     let q939 := q910 + q937
     have q940 := OAI.NumberTheory.HeckeWeil.Money.payScale 14742733546849658929550704866981357761331200 128 q939 (q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1503758821778665210814171896432098491655782399956675
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 21693000891209827045790131223775223480319999999375000000000000000000000000000000000000000000000000000000000121174358911715920523799926191064361490972672
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q800 + q937) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q938
     have q941 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q940
     have q942 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q932 q941
     let q943 := q804 + q354
     have q944 := OAI.NumberTheory.HeckeWeil.Money.payScale 43325 340282366920938463463374607431768211456 (q807 + q943) q939 q87 q942
     have q946 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q387
     have q947 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q807 _ q946
     have q956 := fun (q782 : q49 ≤ q58) (q783 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q87 ≤ q49) (q784 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) (q785 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q786 : q60 ≤ q62) (q787 : log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1)
       (q788 : q69 = q70) (q789 : q60 = q72) (q790 : q75 = q76) (q791 : q77 = q78) (q792 : OAI.NumberTheory.HeckeWeil.Money.scale 19021 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4096
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) (q793 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1)
       (q794 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 3 0))
       (q795 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q796 : log 1 = 0) (q797 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q798 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
       have q810 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q808 q809 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q798) :); have q811 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q810
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1503758821778665210814171896432098491655782399956675 _ q806 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1503758821778665210814171896432098491655782399956675 q801 _ q805 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1503758821778665210814171896432098491655782399956675 q130 q142 q800 _ q139)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 q805 _ q801 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1503758821778665210814171896432098491655782399956675 q126 q156 q804 _ q147)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q797)) :);
       have q817 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 30075176435573304216283437928641969833115648 _) q816 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q796) :);
       have q824 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q823 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 q818 _ q819 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q130 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q116 q190 _ _ q179)))
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q794) :); have q825 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q817 q824 :); have q826 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q811 q825 :);
       have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q832 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q819 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q167 q216 q804 _ q205)) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q793) :);
       have q834 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q791 :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q839 q842 q834 :); have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q833 q843 :);
       have q854 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q848 q853 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q790) :); have q862 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q857 q861
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q789) :); have q870 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q869 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ _ q866 q69
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ q194 q69 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ q116 q863 q69 q267)))
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q788) :); have q871 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q862 q870 :); have q872 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q854 q871 :);
       have q873 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q844 q872 :); have q874 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q826 q873 :); have q880 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q877 q879 q795 :);
       have q881 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3671286185983069362339286856523677958144 19021 _ q878 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69831534543583962341055575297936878441857024 _ _ q866 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 69831534543583962341055575297936878441857024 q300 q291 q875 _ q297)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3671286185983069362339286856523677958144 4096 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q866 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q214 q309 _ _ q306))) q792 :); have q882 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q880 q881 :);
       have q891 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q885 q890 q787 :); have q897 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 _ _ _ q60 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15037588217786652108141718964320984916557824 _ _ q309 q60
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 15037588217786652108141718964320984916557824 q314 q256 q851 q60 q246))) q896 q786 :); have q898 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q891 q897 :);
       have q899 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q882 q898 :); have q918 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q904 q917 q785 :);
       have q929 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q927 q928 q784 :); have q945 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q944 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q807 _ q943 q49
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q134 _ q800 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q133 _ _ q49 q379))) q783 :); have q948 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q807 _ q943 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q134 _ q800 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 43325 q133 _ _ q49 q379))) q947 q782 :);
       have q949 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q945 q948 :); have q950 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q929 q949 :); have q954 := (fun (q799 : q74 ≤ q86) =>
       have q923 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q920 q922 q799 :); have q924 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q918 q923 :); have q951 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q924 q950 :);
       have q952 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q899 q951 :); have q953 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q874 q952 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q953 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q954 :)
     have q957 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q956
     have q958 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q48
     have q959 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q57
     let q961 : ℝ := Nat.cast u.Y
     have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q961
     let q965 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q57
     have q966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q965 _ q964
     have q967 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q48) _ q966
     have q968 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q961) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57)
     have q969 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q48) _ q968
     have q975 := fun (q960 : q961 ≤ q57) (q962 : q48 ≤ q961) => have q970 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q967 q969 q960 :); have q973 := (fun (q963 : q57 < q48) =>
       have q971 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q57 q48 q969 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q48)) q963) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q48 q961 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q48)) q967 q962) :); have q972 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q970 q971 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q972 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q973 :)
     have q976 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q961
     have q977 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
     have q978 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q979 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
     have q980 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q981 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
     have q982 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q983 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
     have q984 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q982 q983
     have q985 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q986 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q987 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q985 q986
     have q988 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q984 q987
     have q989 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q981 q988
     have q990 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q989
     have q991 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
     have q992 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q990 q991
     have q993 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q980 q992
     have q994 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q995 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q993 q994
     have q996 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q979 q995
     have q997 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q977 q996
     have q998 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q997
     have q999 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q976 q998
     have q1000 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q999 (ParamV.y_small u)
     have q1001 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q48
     have q1002 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q1001 q976
     have q1003 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1002 he
     have q1004 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q975 q1000 q1003
     have q1005 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q958 _ _ _ q959 (Iff.mpr q5 (AV.e_pos X)) q1004
     have q1009 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57)
     have q1010 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q961) _ q1009
     have q1011 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q1012 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q965 _ q1011
     have q1013 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q961) _ q1012
     have q1019 := fun (q1006 : q961 ≤ q57) (q1007 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q961) => have q1017 := (fun
       (q1008 : q57 < rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
       have q1014 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1010 q1013 q1008 :); have q1015 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1014 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q961 q1013
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q961 q964) q1007) :); have q1016 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q961 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q961 q964) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q965 _ _ q57
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q57))) q1006) q1015 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1016 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1017 :)
     have q1020 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q1021 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q1022 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1021 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q982
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q1023 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q980 q1022
     have q1024 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1023 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q1025 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1020 q1024
     have q1026 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q1025
     have q1027 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1026 q976
     have q1028 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1027 (ParamV.y_big u)
     have q1029 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1019 q1000 q1028
     have q1030 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q959 (@exp_pos _) q1029
     have q1031 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q35
     have q1032 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q35
     have q1033 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q980 q1032
     have q1034 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1033 (And.left (ParamV.dim_bounds u))
     have q1035 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1034
     have q1043 := fun (q1036 : q961 ≤ q57) (q1037 : q35 ≤ q961) => have q1041 := (fun (q1038 : q57 < q35) => have q1039 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q57 q35
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q57 q968) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q35 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35)) q1038)
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q35 q961 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q35 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q35))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q961 q966) q1037) :); have q1040 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q961 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q961 q966) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q57 q968) q1036) q1039 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1040 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1041 :)
     have q1044 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q1032 q976
     have q1045 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1044 (And.right (ParamV.dim_bounds u))
     have q1046 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1043 q1000 q1045
     have q1047 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q1031 _ _ _ q959 q1035 q1046
     have q1048 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1049 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1048 1
     have q1055 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1055
     have q1062 := fun (q1050 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1051 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1053 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q1050 :);
       have q1054 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q1051 :); have q1060 := (fun (q1052 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q1057 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q1056 q1052 :); have q1058 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1054 q1057 :); have q1059 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1053 q1058 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1059 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1060 :)
     have q1063 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1062 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1064 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1049 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1063
     have q1065 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q59
     have q1066 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q61
     have q1076 := fun (q1067 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1068 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1070 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q1067 :);
       have q1071 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q1068 :); have q1074 := (fun (q1069 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q1072 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1071
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q1069) :); have q1073 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1070 q1072 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1073 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1074 :)
     have q1077 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1076 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1078 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1077 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q8 (@exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q8 _ q8 q1026 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)) (@Param.t_big _)))
     let q1080 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
     have q1084 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q1080) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q59)
     have q1085 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ q1084
     have q1086 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q1080
     let q1087 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q59
     have q1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1087 _ q1086
     have q1089 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q61) _ q1088
     have q1095 := fun (q1079 : q1080 = q59) (q1081 : q1080 ≤ q61) => have q1083 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1079 :); have q1090 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1085 q1089 q1083 :);
       have q1093 := (fun (q1082 : q61 < q59) => have q1091 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q1080 q61 q1089 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q61
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q61)) q1081) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q61 q59 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q61
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q61)) q1085 q1082) :); have q1092 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1090 q1091 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1092 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1093 :)
     have q1096 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1097 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q1096 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q7)
     have q1098 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q14)
     have q1099 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1095 q1097 q1098
     have q1100 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q1065 _ _ _ q1066 q1078 q1099
     have q1110 := fun (q1101 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1102 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1104 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1101 :);
       have q1105 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q1102 :); have q1108 := (fun (q1103 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1106 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1105
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q1103) :); have q1107 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1104 q1106 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1107 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1108 :)
     have q1111 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1110 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1112 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q1048 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q1077 q1111
     let q1114 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q63
     let q1115 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q61
     let q1120 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q1080
     let q1121 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q59 + q1120
     let q1122 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q61 + q1114 + q1121
     let q1123 := q1115 + q1114 + q1121
     have q1124 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q1122 q1123 q61 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q1115 q1114 q61
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q61)))
     let q1125 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q61 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q63
     have q1126 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q1122 (q1125 + q1121) q63 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q1121 q63 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1114 _ _ q63
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q63)))
     have q1130 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q59
     have q1131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1120 _ q1130
     have q1132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1125 _ q1131
     have q1133 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q1080
     have q1134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1087 _ q1133
     have q1135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1125 _ q1134
     have q1139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1115 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q63)
     have q1140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1121 _ q1139
     have q1147 := fun (q1113 : q1114 = q1115) (q1116 : q1080 = q59) (q1117 : q1080 ≤ q61) (q1118 : 0 < q59) => have q1127 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1113 :);
       have q1128 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1124 q1126 q1127 :); have q1129 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1116 :);
       have q1136 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1132 q1135 q1129 :); have q1137 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1128 q1136 :);
       have q1138 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1135 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q1125 _ _ q61 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q1115 _ q61
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q61))) q1117 :); have q1145 := (fun (q1119 : q63 ≤ 0) => have q1141 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1140
       (OAI.NumberTheory.HeckeWeil.Money.payZero 1 q1123) q1119 :); have q1142 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q59 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q1121 _ q59 q1131) q1118) q1141 :); have q1143 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1138 q1142 :);
       have q1144 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1137 q1143 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1144 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1145 :)
     have q1148 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q61
     have q1149 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1147 q1148 q1097 q1098 q1078
     have q1150 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 100 99) q1149
     have q1151 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1150 q1035
     have q1152 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1151
     have q1153 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 49) q1149
     have q1154 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1149
     have q1155 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1078
     have q1156 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
     have q1157 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q1156
     have q1158 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q1159 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl
     have q1160 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl
     have q1161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q49
     have q1162 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 101 2
     have q1163 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 101) (10 ^ 2)
     have q1164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
     have q1165 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 2
     have q1166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q1167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q982 q1166
     have q1168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 1
     have q1169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl
     have q1170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1168 q1169
     have q1171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1167 q1170
     have q1172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1165 q1171
     have q1173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1172
     have q1174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99 0
     have q1175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1173 q1174
     have q1176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1164 q1175
     have q1177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 100 0 0 99 100 99 rfl
     have q1178 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1176 q1177
     have q1179 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1163 q1178
     have q1180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1162 q1179
     have q1181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q63 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q61 q61 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q61) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q61 _)) q1180
     have q1182 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1032 q1181
     have q1183 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q35 q64
     have q1184 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1182 q1183
     have q1185 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1161 q1184
     have q1186 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 102 2
     have q1187 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 102) (10 ^ 2)
     have q1188 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 101
     have q1189 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1188 q1175
     have q1190 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 101 0 0 99 50 49 rfl
     have q1191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1189 q1190
     have q1192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1187 q1191
     have q1193 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1186 q1192
     have q1194 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q63 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q61 q61 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q61) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q61 _)) q1193
     have q1195 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q54 (stepCost u) _ _ q1185 q1194
     have q1198 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q1199 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q81
     have q1202 := fun (q53 : ¬q54 ≤ stepCost u) => have q1196 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q1195 q53 :); have q1197 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1196 :);
       have q1200 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q420 q734 q769 q781 q957 q1005 q1030 q1047 q1064 q1100 q1112 q1152 q1153 q1154 q1155 q1157 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q8 (@exp_pos _)
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q8 _ q8 q1026 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8))
       (@Param.t_big _))) q1158 q1159 q1160 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one q1197 (@log_exp _) q1198 q1199 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q1200 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q1149) :)
     have q1203 := le_imp_le_of_le_of_le q52 (@le_refl ℝ instPreorder (stepCost u)) (Classical.byContradiction q1202)
     have q1204 := Eq.mpr (id q4) (Eq.mpr (id q47) (Eq.mpr (id q50) q1203))
     exact Eq.mpr (id q2) (Eq.mpr (id q3) q1204))
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _
     have q1 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have q2 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ instIsOrderedAddMonoid
     let q3 : ℝ := Nat.cast (ell u)
     let q4 := log q3
     have q5 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ (@start_cost _ _ _ _ qi1 hb) (@le_refl ℝ instPreorder (limit u R))
     have q6 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q5 (@le_refl ℝ instPreorder (q3 * AV.height X x))
     have q7 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q6 (@le_refl ℝ instPreorder (q4 ^ 2 :))
     let q8 := ParamV.P u ^ 310
     have q9 := @Nat.cast_nonneg' _ _ _ q2 Real.instZeroLEOneClass (ell u)
     have q10 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q1 hh q9
     have q11 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ (@le_refl ℝ instPreorder (q3 + limit u R)) q10
     have q12 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q11 (@le_refl ℝ instPreorder (q4 ^ 2 :))
     let q14 := ParamV.P u ^ 305
     have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     let q17 := q4 ^ 2
     have q24 := fun (q16 : 0 < q17) (q18 : q4 ≤ 0) => have q22 := (fun (q19 : 0 ≤ q4) => have q20 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q19 q18 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q20 q16 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q22 :)
     have q25 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 152
     let q26 : ℝ := Nat.cast (Param.r u.base)
     have q27 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q26 50
     have q28 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q26 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q28 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q26 q26 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q26 99))
     have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q31 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q29 q30
     have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q31 (@And.left _ _ (@ParamV.P_bounds u))
     have q33 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q27 q32
     have q34 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q25 q33
     have q35 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q4 2
     have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 1))
     have q37 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 305
     have q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 304
     have q39 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q30 q38
     have q40 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 304
     have q41 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q39 q40
     have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q37 q41
     have q43 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q36 q42
     let q49 := ParamV.P u ^ 300
     let q54 := ParamV.P u ^ 305
     let q57 := log q49
     let q58 := log (ParamV.P u)
     let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 300 q58
     let q61 := log q17
     let q62 := log q4
     let q64 := log q54
     let q65 := OAI.NumberTheory.HeckeWeil.Money.scale 305 q58
     let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 15000 q61 + OAI.NumberTheory.HeckeWeil.Money.scale 15250 q57
     let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 15000 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 q62 + q67
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4575000 q58
     have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 92070000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q69
     let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 15250 q4
     let q72 := OAI.NumberTheory.HeckeWeil.Money.scale 63822924 1 + q71
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q72 _ q70
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q73
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q58
     let q76 := q72 + (q75 + OAI.NumberTheory.HeckeWeil.Money.scale 92070000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 4575000 q58
     let q78 := q77 + OAI.NumberTheory.HeckeWeil.Money.scale 92070000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q79 := q72 + q78
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payScale 15000 305 (q76 + q68) (q79 + q68) q58 q74
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15000 15000 q64
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 30000 q62) _ q81
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q67 _ q82
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q83
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15000 q61
     have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 15250 q57) _ q86
     have q88 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 30000 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 q62) _ q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q88
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 30000 q62
     have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 30000 q64) _ q90
     let q92 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q61 + OAI.NumberTheory.HeckeWeil.Money.scale 15250 q57
     have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q92 _ q91
     have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ q93
     let q95 := OAI.NumberTheory.HeckeWeil.Money.scale 30000 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 60000 q62
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payScale 15000 2 (q76 + (OAI.NumberTheory.HeckeWeil.Money.scale 30000 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 q62 + q92)) (q76 + (q95 + q92)) q62 q94
     have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q76 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15250 _ q92 q95 q57 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15250 _ _ _ q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15250 q57)))
     let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q57
     let q104 := q95 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q61 + q103)
     have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 63792924 _ q72 q78 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 63792924 _ _ q71 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 63792924 _)))
     let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 30000 1 + q71
     let q107 := q106 + q78 + q104
     let q108 := q79 + q104
     have q109 := OAI.NumberTheory.HeckeWeil.Money.payScale 9204 6931 q107 q108 1 q105
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 92040000 q78 _ q106 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 92040000 _ _ q77 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 92070000 92040000 _)))
     let q111 := q106 + (q77 + OAI.NumberTheory.HeckeWeil.Money.scale 184110000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q104
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payScale 9204 10000 q107 q111 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q110
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 92040000 92070000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q116
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q118
     let q120 := q77 + OAI.NumberTheory.HeckeWeil.Money.scale 92040000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q121 := q106 + q120 + q104
     have q122 := OAI.NumberTheory.HeckeWeil.Money.payScale 9207 10000 q121 q111 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q119
     have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 63822924 q106 _ q120 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 63822924 _ _ q71 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 63822924 _)))
     have q124 := OAI.NumberTheory.HeckeWeil.Money.payScale 9207 6932 q121 (OAI.NumberTheory.HeckeWeil.Money.scale 63852924 1 + q71 + q120 + q104) 1 q123
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15250 250 q4
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 63852924 1) _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q128
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 250 15250 q4
     have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 63852924 1) _ q132
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q133
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q134
     let q136 := OAI.NumberTheory.HeckeWeil.Money.scale 63852924 1 + OAI.NumberTheory.HeckeWeil.Money.scale 250 q4
     let q137 := q136 + q120
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q137 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15250 _ q92 q95 q57 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15250 q103 _ _ q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15250 q57)))
     have q148 := fun (q141 : 0 < q49) (q142 : 0 ≤ ParamV.P u) => have q146 := (fun (q143 : ParamV.P u ≤ 0) => have q144 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 299 q142 q143 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q144 q141 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q146 :)
     let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 15000 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 60000 q62 + q67
     have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30000 _ q136 q78 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 63822924 30000 _)))
     have q156 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30000 q68 _ _ q62 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30000 _ _ q67 q62
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 30000 _ _ _ q62 q90))) q155
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 92040000 30000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q77 _ q157
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q158
     have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q154 _ q159
     let q161 := q137 + q154
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payScale 30000 1 q161 (q136 + q78 + q154) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q160
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q162
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q156 q163
     let q165 := OAI.NumberTheory.HeckeWeil.Money.scale 63822924 1 + OAI.NumberTheory.HeckeWeil.Money.scale 250 q4 + q78
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payScale 15000 2 (q165 + q68) q161 (q62 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q164
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15000 _ q72 q78 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15000 _ q71 _ q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 250 15000 q4)))
     have q176 := fun (q47 : 0 < q4 → 0 ≤ q3 → 0 < q3) (q48 : q3 ≤ q49) (q50 : 0 ≤ ParamV.P u) (q51 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q52 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q53 : q54 < q17) (q55 : 0 ≤ q3) (q56 : q57 = q59) (q60 : q61 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q62) (q63 : q64 = q65) =>
       have q85 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q80 q84 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q63) :); have q97 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q60 :);
       have q98 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q96 q97 :); have q99 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q85 q98 :); have q101 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q56 :);
       have q102 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q100 (@OAI.NumberTheory.HeckeWeil.Money.payScale 15250 300 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4575000 q76 q79 _ q58 q73)) q101 :);
       have q113 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q109 q112 q52 :); have q114 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q102 q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q99 q114 :);
       have q125 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q122 q124 q51 :); have q174 := (fun (q66 : 0 < q4) => have q130 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 250 _) q129 q66 :); have q131 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q125 q130 :); have q139 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ (q47 q66 q55) q48 :);
       have q140 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q135 q138 q139 :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (q47 q66 q55) q48 :);
       have q150 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q148 q149 q50 :); have q151 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q25 q150 :); have q152 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q151 q53 :);
       have q153 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 15000 _ _ q137 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15000 _ q95 q92 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15000 _ _ _ q64 q81))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 15000 _ _ q137 q61 (@OAI.NumberTheory.HeckeWeil.Money.payRight 15000 q92 q67 _ q61 q87)) q152 :);
       have q168 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 1 q66 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q167 q168 :);
       have q170 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q153 q169 :); have q171 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q140 q170 :); have q172 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q131 q171 :);
       have q173 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q115 q172 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q173 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q174 :)
     have q185 := fun (q177 : 0 < q4) (q178 : 0 ≤ q3) => have q183 := (fun (q179 : q3 ≤ 0) => have q180 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q178 q179 :); have q181 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q180 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q177 q181 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q183 :)
     have q186 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q185
     have q187 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
     have q188 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
     have q189 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q30 q188
     have q190 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
     have q191 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q189 q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q187 q191
     have q193 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q192
     have q194 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q193 (ell_eq u)
     have q195 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q194
     have q196 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q197 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
     have q198 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 305
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log 1)
     have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q4) _ q202
     have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q213 := fun (q206 : q4 < 0) (q207 : 0 ≤ q3) => have q211 := (fun (q208 : q3 ≤ 0) => have q209 := (OAI.NumberTheory.HeckeWeil.Money.DB.logZero _ q207 q208 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q206
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q209) :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q211 :)
     have q220 := fun (q13 : (¬q4 ^ 2 ≤ q14 :)) => have q44 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q43 q13 :); have q45 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q44 :);
       have q46 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q34 q45 :);
       have q199 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q176 q186 q195 q33 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q45 q196 q197
       (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 2) q198 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q24 q46 q199 :); have q201 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q200 :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q213 q200 q196 :); have q215 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q205 q214 :);
       have q216 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q215 :);
       have q217 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q204 q216 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q201 q217 :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one)) q218 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q219 :)
     have q221 := @le_refl ℝ instPreorder (q3 + limit u R + q3 * (ParamV.X u ^ 2 * R) :)
     have q222 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q221 (Classical.byContradiction q220)
     let q224 : ℝ := Nat.cast u.base.t
     let q225 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q224
     let q226 := OAI.NumberTheory.HeckeWeil.Money.scale 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q225
     let q227 := OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q64
     let q228 := log (R * q26)
     let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q228
     let q230 := q3 * (R * q26)
     let q231 := log q230
     let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q231
     let q233 := q229 + (OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 (log R) + q232)
     let q234 := q226 + q227 + q233
     let q235 := log q26
     let q236 := OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004852400 q235
     let q237 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003699955 q58
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q238
     have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q239
     have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q240
     let q242 := OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q4
     let q243 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q230)
     let q244 := q242 + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q243
     let q245 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q224)
     let q246 := OAI.NumberTheory.HeckeWeil.Money.scale 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q245
     let q247 := log q225
     let q248 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q247
     let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q248
     let q250 := q244 + (q246 + q249)
     let q251 := log q224
     let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q251
     let q253 := log (q26 ^ 100)
     let q254 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 q253
     let q255 := q252 + (OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q57 + q254)
     let q256 := log q58
     let q257 := log q235
     let q258 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q256 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q257 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q259 := q255 + q258
     let q260 := q250 + q259
     have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q241
     let q262 := OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q75 + q237
     let q263 := OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003699955 q58
     let q264 := q263 + q237 + q234
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 305 (q262 + q234 + q260) (q264 + q260) q58 q261
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ _ q233 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q227 _ q226 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q64)))
     have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q266
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q265 q267 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198)
     have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ _ q252 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q103 _ q254 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q57)))
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q269
     let q271 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262 q64
     let q272 := q226 + q271 + q233
     let q273 := q262 + q272
     have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q273 _ q270
     have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003639300 q58
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q275
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q276
     have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ q277
     let q279 := q250 + (q252 + (q103 + q254) + q258)
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q278
     let q281 := OAI.NumberTheory.HeckeWeil.Money.scale 7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003639300 q58
     let q282 := OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q281
     let q283 := q282 + q237 + q272 + q279
     have q284 := OAI.NumberTheory.HeckeWeil.Money.payScale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 300 (q273 + q279) q283 q58 q280
     have q285 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q197
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q284 q285
     have q287 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q268 q286
     have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004852400 _ q237 q282 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004852400 _ q236 _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004852400 q235)))
     have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q279 _ q288
     let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q235
     let q291 := q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q292 := q282 + q291 + q272
     have q293 := OAI.NumberTheory.HeckeWeil.Money.payScale 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 100 (q292 + q279) q283 q235 q289
     have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 _ _ q252 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 q254 _ q103 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 q253)))
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q294
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q292 _ q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q26 100
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q293 q296 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q297)
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q282 q291 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q281 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q300 := q103 + OAI.NumberTheory.HeckeWeil.Money.scale 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000097048 q253
     let q301 := q252 + q300
     let q302 := q301 + q258
     let q303 := q250 + q302
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q299
     let q305 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q281
     let q306 := q305 + q291
     let q307 := q306 + q272
     let q308 := q307 + q303
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q308 (q292 + q303) 1 q304
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q310
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q311
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q312
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q272 _ q313
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q314
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 1 q308 (q305 + (q290 + (OAI.NumberTheory.HeckeWeil.Money.scale 3466
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q272 + q303) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q315
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q309 q316 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q257) _ q318
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q256) _ q319
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q301 _ q320
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q250 _ q321
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q307 _ q322
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q315 q323 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have q325 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q317 q324
     have q326 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q298 q325
     have q327 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q287 q326
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q306 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _ _ q233 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _ q226 q271 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q225)))
     let q329 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q256 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q257 + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q330 := q301 + q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q250 + q330) _ q328
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _ _ q244 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q246 _ q249 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q245)))
     let q333 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q225
     let q334 := q333 + q271
     let q335 := q334 + q233
     have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q306 + q335) _ q332
     have q337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q224 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q338 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q339 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q337 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q338)
     have q340 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q331 q336 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q339)
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q306 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ q233 q334 q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ q229 _ q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q228)))
     let q342 := OAI.NumberTheory.HeckeWeil.Money.scale 19950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009680538 q245
     let q343 := q342 + q249
     let q344 := q244 + q343 + q330
     have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q344 _ q341
     let q346 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q228
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log R)
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q232 _ q347
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q346 _ q348
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ q349
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q306 _ q350
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q344 _ q351
     let q353 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262 (log R) + q232
     let q354 := q334 + (q346 + q353)
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q291 _ q305 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q290 _ _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q235)))
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q344 _ q355
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q352 q356
     have q358 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
     have q359 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q224 q338
     have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26
     have q361 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q362 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q361 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q224 q224 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q224)))
     have q363 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q360 q362
     have q364 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q363 (Param.r_eq u.base)
     have q365 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q359 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q364)
     have q366 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q358 q365
     have q367 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q366
     have q368 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q357 q368
     have q370 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q340 q369
     have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ q244 q343 q243
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ _ q242 q243
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q243)))
     let q372 := OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q235
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q305 + (q372 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q354) _ q371
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q374
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q375
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q376
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q377
     let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q243
     let q380 := q242 + q379 + q343 + q330
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q380 _ q378
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q334 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q353 _ q346 q231
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q232 _ _ q231
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q231)))
     let q383 := q305 + (q372 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q383 _ q382
     have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q380 _ q384
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q385
     have q387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q388 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q387 q360
     have q389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q388 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
     have q390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q389 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q26 R)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q26 R)))
     have q391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q390 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
     have q392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q391 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q3)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q230 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q3)))
     have q393 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le (limit u R) _ _ _ q392 q42
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q330 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ _ q343 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q242 _ q379 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q4)))
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q383 + q354) _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q383 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ _ q334 q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q346 q229 q353 q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q228)))
     let q403 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262 q4 + q379
     let q404 := q403 + q343
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q404 + q330) _ q402
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q401 q405
     have q407 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q358 hr'
     have q408 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q407
     have q409 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q408 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q194)
     have q410 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q409 q366
     have q411 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q410
     have q412 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q411
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q385 q406 q412
     have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q249 q342 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q248 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 _)))
     let q415 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q251
     let q416 := q415 + q300
     let q417 := q416 + q329
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q414
     let q419 := q334 + (q229 + q353)
     let q420 := q383 + q419
     have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q420 _ q418
     have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q251
     have q423 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q300 _ q422
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q329 _ q423
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _ q424
     have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q420 _ q425
     have q427 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q421 q426
     have q428 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q247
     have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q428
     have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q342 _ q429
     have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q430
     have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q431
     have q433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q420 _ q432
     have q443 := fun (q434 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q435 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q437 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q434 :); have q438 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q435 :); have q441 := (fun (q436 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q438 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q436) :);
       have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q437 q439 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q440 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q441 :)
     have q444 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q443 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q445 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q446 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q447 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q448 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q449 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q448 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q450 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q446 q449
     have q451 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q450 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q452 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q445 q451
     have q453 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q452
     have q454 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q224
     have q455 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q453 q454
     have q456 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q455 (Param.t_big u.base)
     have q457 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q444 q457
     have q459 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q458
     have q460 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q433 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q459)
     have q461 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q413 q460
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q466 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q465
     have q467 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q466
     have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q467
     have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q419 _ q468
     let q470 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 q247
     let q471 := q403 + (q342 + q470)
     let q472 := q471 + q417
     have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q472 _ q469
     let q474 := q372 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q475 := q305 + q474 + q419 + q472
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q475 (q420 + q472) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q473
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q281 _ q477
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q474 _ q478
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q419 _ q479
     have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q472 _ q480
     let q482 := q282 + q474
     let q483 := q482 + q419
     have q484 := OAI.NumberTheory.HeckeWeil.Money.payScale 2500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q475 (q483 + q472) 1 q481
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q476 q484 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q472 q483 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q417 q471 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q258 q329 q416 _ q320))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q483 q251 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q302 q471 q251
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q416 q301 q258 q251 q423))) (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q224 (@exp_pos _) q456)
     have q487 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q485 q486
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q482 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q233 _ q334 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ q353 q229 _ q348))
     let q489 := q471 + q302
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q489 _ q488
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q282 _ q474 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q281 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003639300 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q58)))
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q489 _ q491
     have q493 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q358 hr'
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q490 q492 q493
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q302 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _ _ q403 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q246 q342 q470 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q245)))
     let q496 := OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 7525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003651431 q58
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q496 + q474 + q335) _ q495
     have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q474 _ q496 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q372 q236 _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q235)))
     let q499 := q246 + q470
     let q500 := q403 + q499 + q302
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q500 _ q498
     have q502 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q359 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q364)
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q497 q501 q502
     let q504 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024262
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q505 := q496 + q504
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q505 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 _ q334 q233 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q227 q271 q333 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q64)))
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q500 _ q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q302 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q403 _ q499 q243
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q379 _ _ q243
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q243)))
     let q509 := q333 + q227 + q233
     let q510 := q505 + q509
     have q511 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q508
     have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q302 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q244 _ q499 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q242 _ _ q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q4)))
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q516
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q300 _ q252 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q103 _ _ q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q57)))
     let q519 := q244 + q499
     have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q519 _ q518
     have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q520
     have q522 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q409 q195
     have q523 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q517 q521 q522
     have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 q253
     have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 q57) _ q524
     have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q252 _ q525
     have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q526
     have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q519 _ q527
     have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q528
     have q530 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 7525000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003651431 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048524 q58
     have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17330000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ q530
     have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q504 _ q531
     have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q509 _ q532
     let q534 := q519 + q259
     have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q533
     have q536 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q365
     have q537 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q536 q32
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 q535 q537
     let q539 := q263 + q504
     have q540 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q539 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _ _ q233 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q333 q226 q227 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 q225)))
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q540
     have q542 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 9975000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004840269 _) q541 q458
     have q543 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q538 q542
     have q544 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q523 q543
     let q545 := q539 + q234
     have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q519 q259 q247 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q499 q244 q247
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q470 q246 q247 q429)))
     have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q257
     have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q547
     have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q256) _ q548
     have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ q549
     let q551 := q244 + (q246 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q248))
     have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ q550
     have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q552
     have q554 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q225
     have q555 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q235
     have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q225
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q245) _ q559
     have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q235) _ q560
     have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q235) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q333 q245 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q245))
     have q568 := fun (q556 : q245 = q225) (q557 : q245 ≤ q235) => have q563 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q561 q562 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q556) :); have q566 := (fun (q558 : q235 < q225) =>
       have q564 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q245 q235 q562 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q235)) q557) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q235 q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q235)) q561 q558) :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q563 q564 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q565 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q566 :)
     have q569 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q568 q339 q502
     have q570 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q554 _ _ _ q555 q458 q569
     have q571 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q546 q553 q570
     have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864 10398 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q573 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q572
     have q574 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q573
     have q575 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q574
     have q576 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q575
     let q577 := q551 + q259
     have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q577 _ q576
     let q579 := q263 + (q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013864
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q234
     let q580 := q579 + q577
     have q581 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 6 q580 (q545 + q577) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q578
     have q582 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q581 q553
     have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q258 _ q255 q256 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ _ q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q256)))
     have q584 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q579 _ q583
     have q585 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q58
     let q587 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q235
     have q589 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q235
     have q594 := fun (q586 : 0 < q587) => have q592 := (fun (q588 : q235 ≤ 0) => have q590 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q589 q588 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q590 q586 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q592 :)
     let q596 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q587
     let q597 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q235
     let q602 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q225 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q245
     let q603 := q290 + q596 + q602
     have q604 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q603 (q597 + q596 + q602) q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q290 q597 q596 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235)))
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q603 (q290 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q587 + q602) q587 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q602 q587
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q596 _ q290 q587 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q587)))
     have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q225
     have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q245) _ q607
     have q609 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q290 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q587) _ q608
     have q610 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q290 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q587) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ _ q333 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q245))
     have q620 := fun (q595 : q596 = q597) (q598 : q245 = q225) (q599 : q245 ≤ q235) (q600 : 0 < q225) => have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q605 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q595) :);
       have q611 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q609 q610 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q598) :); have q612 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q606 q611 :);
       have q613 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q610 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q290 q597 _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235))) q599 :); have q618 := (fun (q601 : q587 ≤ 0) => have q614 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q602 q587
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q596 _ q597 q587 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q587))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q601 :);
       have q615 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q602 _ q225 q608) q600) q614 :); have q616 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q613 q615 :); have q617 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q612 q616 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q617 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q618 :)
     have q621 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q235
     have q622 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q620 q621 q339 q502 q458
     have q623 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q594 q622
     let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 64 q235
     let q631 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q58
     let q632 := q631 + q290
     let q633 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q225
     let q634 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q245
     let q635 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q253
     let q636 := q633 + (q634 + q635)
     let q637 := q631 + q597
     let q638 := q637 + q636
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q632 + q636) q638 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q290 q597 _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235)))
     have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q633 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q635 _ q634 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q253)))
     have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q245
     let q643 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q253
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q643 _ q642
     have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q333 _ q644
     have q646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ q645
     let q651 := q631 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q235
     have q652 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q651 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q333 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q635 q643 q634 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q253)))
     have q654 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q235 + (q333 + (q634 + q635)))
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q225
     have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q634 + q635) _ q655
     have q657 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q235) _ q656
     have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q235
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q659
     have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q636 _ q660
     have q662 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q651 + q636) q638 q235 q661
     have q669 := fun (q624 : q253 = q597) (q625 : q245 = q225) (q626 : q245 ≤ q235) (q627 : q253 ≤ q58) (q628 : 0 < q225) => have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q639 q640
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q624) :); have q647 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q632 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q333 q633 _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q225))) q646 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q625) :);
       have q648 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q646 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q632 _ _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q290 _ q631 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q235))) q626 :); have q649 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q647 q648 :); have q650 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q641 q649 :);
       have q653 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q652 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q651 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q627 :); have q658 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q654 q657 q628 :); have q667 := (fun (q629 : q58 ≤ q630) =>
       have q663 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q651 _ q636 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q662 q629 :); have q664 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q658 q663 :); have q665 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q653 q664 :);
       have q666 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q650 q665 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q666 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q667 :)
     have q670 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q669 q297 q339 q502 q537 q458
     have q671 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ q630 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q235 q257 q555 6) _ _ _ q585 q623 q670
     have q672 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q582 q584 q671
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012131 1733 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q673
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q674
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q263 _ q675
     have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q676
     have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q577 _ q677
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 1 (q264 + q577) q580 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q678
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q679 q584
     have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q244 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q249 q246 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q248 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 _)))
     have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q259 _ q681
     have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ q682
     have q684 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q585 1
     have q685 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q692 := OAI.NumberTheory.HeckeWeil.Money.scale 32 q235
     let q693 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q225
     let q694 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q245
     let q695 := q693 + (q694 + q635)
     let q696 := q637 + q695
     have q697 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q632 + q695) q696 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q632 q637 _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q290 q597 q631 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235)))
     have q698 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q693 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q635 q643 q694 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q253)))
     have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q333 q245 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q694 _ q643 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q245)))
     let q705 := q631 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q235
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q333 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q635 q643 q694 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q253)))
     have q708 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q235 + (q333 + (q694 + q635)))
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q225
     have q710 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q694 + q635) _ q709
     have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q235) _ q710
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q235
     have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q713
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q695 _ q714
     have q716 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q705 + q695) q696 q235 q715
     have q723 := fun (q686 : q253 = q597) (q687 : q245 = q225) (q688 : q245 ≤ q235) (q689 : q253 ≤ q58) (q690 : 0 < q225) => have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q697 q698
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q686) :); have q701 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q632 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q333 q693 _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q225))) q700 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q687) :);
       have q702 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q700 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q632 _ _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q290 _ q631 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q235))) q688 :); have q703 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q701 q702 :); have q704 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q699 q703 :);
       have q707 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q706 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q705 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q689 :); have q712 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q708 q711 q690 :); have q721 := (fun (q691 : q58 < q692) =>
       have q717 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q705 _ q695 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q716 q691 :); have q718 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q712 q717 :); have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q707 q718 :);
       have q720 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q704 q719 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q720 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q721 :)
     have q724 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q723 q297 q339 q502 q537 q458
     have q725 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ q692 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q235 q257 q555 5) _ _ _ q585 q623 q724
     let q740 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q231
     let q741 := q740 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
     let q742 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + q741
     let q743 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q243
     let q744 := OAI.NumberTheory.HeckeWeil.Money.scale 199 q245
     let q745 := q743 + q744
     let q746 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q57
     let q747 := q742 + (q745 + (q746 + q643))
     let q748 := OAI.NumberTheory.HeckeWeil.Money.scale 199 q225
     let q749 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q228
     let q750 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q64 + q749
     let q751 := q748 + q750
     have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 305 q58
     let q753 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q235
     let q754 := q753 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q755 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q754 _ q752
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q751 _ q755
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ q756
     let q758 := q75 + q754
     let q759 := q65 + q754 + q751 + q747
     have q760 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 305 (q758 + q751 + q747) q759 q58 q757
     have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q758 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q750 _ q748 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q749 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q64)))
     have q762 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ q761
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q745 q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q103 q746 q643 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57)))
     let q765 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q64
     let q766 := q765 + q749
     let q767 := q748 + q766
     let q768 := q758 + q767
     have q769 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q768 _ q764
     let q770 := q103 + q643
     let q771 := q742 + (q745 + q770)
     have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q771 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300 q758 _ q767 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300 q75 q59 q754 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 300 q58)))
     let q773 := q59 + q754 + q767 + q771
     have q774 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 300 (q768 + q771) q773 q58 q772
     have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q767 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 _ q754 q59 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 q290 q753 _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q235)))
     have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q771 _ q777
     let q779 := q59 + (q290 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q780 := q779 + q767
     have q781 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 100 (q780 + q771) q773 q235 q778
     have q782 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q770 _ q745 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q643 _ q103 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q253)))
     have q783 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q782
     let q787 := q103 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q253
     let q788 := q745 + q787
     have q789 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q742 + q788) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 199 _ q767 q779 q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 199 q333 q748 q766 q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 199 q225)))
     have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 199 q745 _ q787 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 199 q744 _ q743 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 199 199 q245)))
     let q791 := q333 + q766
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q779 + q791) _ q790
     have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q779 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q766 q333 q228 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q346 q749 q765 q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q228)))
     let q795 := OAI.NumberTheory.HeckeWeil.Money.scale 398 q245
     let q796 := q743 + q795 + q787
     have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q742 + q796) _ q794
     let q798 := q333 + (q765 + q346)
     have q799 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q779 + q798) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q742 _ q796 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q741 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
     have q800 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q235
     have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q800
     have q802 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q801
     have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q802
     let q804 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log R) + q741
     have q805 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q804 + q796) _ q803
     have q806 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q799 q805
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q787 q243 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q379 q743 q795 q243
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q243)))
     have q810 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q235 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q798) _ q809
     have q811 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q235) _ q811
     have q813 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q812
     have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q813
     let q815 := q379 + q795 + q787
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q804 + q815) _ q814
     have q817 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q231
     have q818 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q4) _ q817
     have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log R)) _ q818
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q815 _ q819
     let q821 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q235 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q822 := q59 + q821
     let q823 := q822 + q798
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ q820
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q816 q824
     have q827 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q740 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
     have q828 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log R)) _ q827
     have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q815 _ q828
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q823 _ q829
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q822 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q766 q333 q228 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q346 q749 q765 q228
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q228)))
     let q832 := q740 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q4
     have q833 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log R) + q832 + q815) _ q831
     have q834 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q830 q833
     have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log R)
     have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q832 _ q839
     have q841 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q815 _ q840
     have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q822 + q791) _ q841
     let q843 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log R) + q832
     have q844 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q843 + q815) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q822 _ q791 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q59 _ q821 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 300 1 q58)))
     have q846 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q843 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 199 _ _ q787 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 199 q744 q795 q379 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 199 199 q245)))
     have q847 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 301 q58 + q821 + q791) _ q846
     have q848 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 199 q235
     have q849 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q848
     have q850 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 301 q58) _ q849
     have q851 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q791 _ q850
     let q852 := q843 + (q379 + q744 + q787)
     have q853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q852 _ q851
     have q855 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q64)
     have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q333 _ q855
     let q857 := OAI.NumberTheory.HeckeWeil.Money.scale 301 q58 + (q753 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q857 _ q856
     have q859 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q852 _ q858
     have q860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q843 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q745 q787 q243 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q379 q743 q744 q243
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q243)))
     let q861 := q857 + (q333 + q750)
     have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q861 _ q860
     have q866 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q787 _ q745 q57 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q103 q746 _ q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57)))
     have q867 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q861 _ q866
     have q869 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q742 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q745 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q643 _ q746 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q253)))
     have q870 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q861 _ q869
     have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 301 2 q58
     have q872 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q753 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q871
     have q873 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q333 + q750) _ q872
     have q874 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ q873
     have q877 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 199 q225
     have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q750 _ q877
     have q879 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 303 q58 + (q753 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q878
     have q880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ q879
     have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q753 _ q811
     have q883 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 303 q58) _ q882
     have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q751 _ q883
     have q885 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ q884
     have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q747 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q751 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q65 q754 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 303 2 q58)))
     have q887 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 303 q58 + q754 + q751 + q747) q759 q58 q886
     have q895 := fun (q726 : q64 = q65) (q727 : q57 = q59) (q728 : q253 = q597) (q729 : q245 = q225) (q730 : q228 = log R + q235) (q731 : q243 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q231) (q732 : q231 = q4 + q228)
       (q733 : log R ≤ q58) (q734 : q245 ≤ q235) (q735 : q64 < q243) (q736 : q4 ≤ q57) (q737 : q253 ≤ q58) (q738 : 0 < q225) => have q763 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q760 q762
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q726) :); have q775 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q727 :); have q776 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q769 q774 q775 :);
       have q784 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q781 q783 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q728) :); have q785 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q776 q784 :);
       have q786 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q763 q785 :); have q793 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q789 q792 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q729) :);
       have q807 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q797 q806 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q228 _ q730) :); have q808 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q793 q807 :);
       have q826 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q810 q825 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q243 _ q731) :); have q835 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q824 q834
       (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q231 _ q732) :); have q836 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q826 q835 :); have q837 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q808 q836 :);
       have q838 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q786 q837 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q842 q844 q733 :);
       have q854 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q847 q853 q734 :); have q863 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q859 q862 q735 :);
       have q864 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q854 q863 :); have q865 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q845 q864 :); have q868 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q861 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q742 q843 q788 q4 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q741 q832 _ q4 q827))) q867 q736 :);
       have q875 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q870 q874 q737 :); have q876 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q868 q875 :); have q881 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 199 _) q880 q738 :); have q893 := (fun (q739 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < OAI.NumberTheory.HeckeWeil.Money.scale 2 q58) =>
       have q888 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q885 q887 q739 :); have q889 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q881 q888 :); have q890 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q876 q889 :);
       have q891 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q865 q890 :); have q892 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q838 q891 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q892 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q893 :)
     have q904 := fun (q223 : ¬limit u R ≤ q14) => have q394 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q393 q223 :); have q395 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q394 :);
       have q396 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q34 q395 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q396 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q397 :);
       have q399 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q386 q398 :); have q462 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q399 q461 :); have q463 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q370 q462 :);
       have q464 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q327 q463 :); have q512 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q507 q511 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt q54 _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos _ q54 q25 q407) q395) :); have q513 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q503 q512 :); have q514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q494 q513 :);
       have q515 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q487 q514 :); have q896 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q895 q198 q197 q297 q339 q367 q397 q411 q493 q502
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt q54 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos _ q54 q25 q407) q395) q522 q537 q458 :); have q897 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _
       (OAI.NumberTheory.HeckeWeil.Money.scale 2 q58) _ q684 _ _ _ q685 q725 q896 :); have q898 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q680 q683 q897 :);
       have q899 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q672 q898 :); have q900 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q571 q899 :); have q901 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q544 q900 :);
       have q902 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q515 q901 :); have q903 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q464 q902 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q903 :)
     have q905 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ (@le_refl ℝ instPreorder q3) (Classical.byContradiction q904)
     have q906 := @le_refl ℝ instPreorder (q3 * (ParamV.X u ^ 2 * R) :)
     have q907 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q905 q906
     have q908 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q907 (@le_refl ℝ instPreorder q14)
     let q910 := q26 ^ 2
     let q911 := q910 * q3
     let q912 := OAI.NumberTheory.HeckeWeil.Money.scale 50 (log q911)
     let q913 := log (R * q911)
     let q914 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q913
     let q915 := q912 + (OAI.NumberTheory.HeckeWeil.Money.scale 50 q4 + q914)
     let q916 := q915 + (OAI.NumberTheory.HeckeWeil.Money.scale 249 (log R) + (OAI.NumberTheory.HeckeWeil.Money.scale 50 q57 + q635))
     have q917 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15250 q58
     have q918 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q917
     let q919 := log q910
     let q920 := OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 50 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 50 q919)
     have q921 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q920 _ q918
     have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q921
     let q923 := q75 + q597
     let q924 := OAI.NumberTheory.HeckeWeil.Money.scale 15250 q58 + q597 + q920
     have q925 := OAI.NumberTheory.HeckeWeil.Money.payScale 50 305 (q923 + q920 + q916) (q924 + q916) q58 q922
     have q926 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50 50 q64
     have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 50 q919) _ q926
     have q928 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1)) _ q927
     have q929 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q923 _ q928
     have q930 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q929
     have q931 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q925 q930 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198)
     have q932 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50 q919
     have q933 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100 q64) _ q932
     have q934 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1)) _ q933
     have q935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q923 _ q934
     have q936 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q935
     have q937 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q235
     have q938 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q937
     let q939 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q919
     let q940 := OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1) + q939
     have q941 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q940 _ q938
     have q942 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q916 _ q941
     let q943 := q75 + q753 + q940
     have q944 := OAI.NumberTheory.HeckeWeil.Money.payScale 50 2 (q923 + q940 + q916) (q943 + q916) q235 q942
     have q945 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q26 2)
     have q946 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q936 q944 q945
     have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50 q57
     have q948 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q635 _ q947
     have q949 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 249 (log R)) _ q948
     have q950 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q915 _ q949
     have q951 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q943 _ q950
     let q952 := OAI.NumberTheory.HeckeWeil.Money.scale 249 (log R) + (q103 + q635)
     let q953 := q915 + q952
     have q954 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q953 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15000 _ _ q940 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 15000 q75 _ q753 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 15000 q58)))
     let q955 := OAI.NumberTheory.HeckeWeil.Money.scale 15000 q58 + q753 + q940 + q953
     have q956 := OAI.NumberTheory.HeckeWeil.Money.payScale 50 300 (q943 + q953) q955 q58 q954
     have q957 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q951 q956 q285
     have q958 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q946 q957
     have q959 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q931 q958
     let q960 := OAI.NumberTheory.HeckeWeil.Money.scale 15000 q58 + q597
     let q961 := q960 + q940
     have q962 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q961 + q953) q955 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q953 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q940 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q597 q753 _ q235 q937)))
     have q963 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q253
     have q964 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ q963
     have q965 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 249 (log R)) _ q964
     have q966 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q915 _ q965
     have q967 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q961 _ q966
     have q968 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q962 q967 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q297)
     let q969 := OAI.NumberTheory.HeckeWeil.Money.scale 249 (log R) + q770
     have q970 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q915 + q969) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 199 q940 _ q960 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 199 _ _ q939 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 199 199 _)))
     have q971 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
     have q972 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 199 _) q970 q971
     have q973 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50 q913
     have q974 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 50 q4) _ q973
     have q975 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q912 _ q974
     have q976 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q969 _ q975
     let q977 := q960 + (OAI.NumberTheory.HeckeWeil.Money.scale 398 (log 1) + q939)
     have q978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q976
     have q979 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 249 50 (log R)
     have q980 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q770 _ q979
     let q981 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q913
     have q982 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q912 + (OAI.NumberTheory.HeckeWeil.Money.scale 50 q4 + q981)) _ q980
     have q983 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q982
     let q984 := OAI.NumberTheory.HeckeWeil.Money.scale 299 (log R) + q770
     have q985 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50 50 (log q911)
     have q986 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 50 q4 + q981) _ q985
     have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q984 _ q986
     have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q977 _ q987
     have q989 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q983 q988
     have q990 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 2
     have q991 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q26 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ q990 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q910
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q26 q26 _ _ q360 q387) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q26 1))
     have q992 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q991 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R)
     have q993 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q910 R
     have q994 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q992 q993
     have q995 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q994
     have q996 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q995 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q3 _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass R q910 q3))
     have q997 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q996 q42
     have q1007 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q984 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 _ _ q912 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50 _ _ q981 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 50 50 q4)))
     let q1008 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q64 + OAI.NumberTheory.HeckeWeil.Money.scale 50 q919
     have q1009 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q960 + (OAI.NumberTheory.HeckeWeil.Money.scale 398 (log 1) + q1008)) _ q1007
     have q1010 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50 q977 _ _ q919 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 _ _ q960 q919
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 q939 _ _ q919 q933))) q1009
     have q1011 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2 q365
     have q1012 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1011 q409
     have q1013 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1012
     have q1014 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1013
     have q1015 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q988 q1010 q1014
     let q1016 := q912 + (OAI.NumberTheory.HeckeWeil.Money.scale 100 q4 + q981)
     have q1017 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 199 199 (log 1)
     have q1018 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1008 _ q1017
     have q1019 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q960 _ q1018
     have q1020 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1016 + q984) _ q1019
     let q1021 := q960 + (OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1) + q1008)
     have q1022 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1021 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 199 q984 _ q1016 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 199 _ _ q770 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 299 199 _)))
     have q1023 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hr
     have q1024 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1020 q1022 q1023
     have q1025 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1021 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 249 q969 _ q1016 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 249 _ _ q770 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 249 249 _)))
     let q1026 := q1016 + q969
     have q1027 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 15000 249 q58
     have q1028 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q597 _ q1027
     have q1029 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 199 (log 1) + q1008) _ q1028
     have q1030 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1026 _ q1029
     have q1031 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1025 q1030 q493
     have q1032 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1024 q1031
     have q1033 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1015 q1032
     let q1034 := OAI.NumberTheory.HeckeWeil.Money.scale 15249 q58 + q597
     let q1035 := q1034 + q920
     have q1036 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1035 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50 q1016 _ q969 q913 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 _ _ q912 q913
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 q981 q914 _ q913 q973)))
     let q1038 := q912 + (OAI.NumberTheory.HeckeWeil.Money.scale 100 q4 + q914)
     have q1039 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1038 + q952) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q1034 _ q920 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q597 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 15249 1 q58)))
     have q1040 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q1035 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q952 q969 _ q253 q965)) q1039 q537
     have q1041 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q952 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 _ _ q912 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50 _ _ q914 q4
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 50 50 q4)))
     have q1042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q924 _ q1041
     have q1043 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q924 _ q950
     have q1044 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1042 q1043 q522
     have q1045 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1040 q1044
     have q1049 := fun (q909 : (¬q3 * (ParamV.X u ^ 2 * R) ≤ q14 :)) => have q998 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q997 q909 :); have q999 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q998 :);
       have q1000 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q34 q999 :); have q1001 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1000 :); have q1002 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1001 :);
       have q1003 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q978 q989 q1002 :); have q1004 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q972 q1003 :);
       have q1005 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q968 q1004 :); have q1006 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q959 q1005 :); have q1037 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50 _ _ q1026 q64 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50 q920 _ _ q64 q928)) q1036 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt q54 _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos _ q54 q25 q407) q999) :); have q1046 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1037 q1045 :); have q1047 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1033 q1046 :);
       have q1048 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1006 q1047 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1048 :)
     have q1050 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ (@le_refl ℝ instPreorder (q3 + q14)) (Classical.byContradiction q1049)
     have q1051 := @add_le_add _ _ _ q2 (@covariant_swap_add_of_covariant_add _ _ _ q2) _ _ _ _ q1050 (@le_refl ℝ instPreorder q14)
     let q1053 := q765 + (q746 + OAI.NumberTheory.HeckeWeil.Money.scale 20480 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q1054 := ParamV.P u ^ 310
     let q1055 := log q1054
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q1055
     have q1057 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 95111 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1056
     let q1058 := OAI.NumberTheory.HeckeWeil.Money.scale 610 q58
     have q1059 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1057
     have q1060 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1053 _ q1059
     let q1061 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q1055
     let q1062 := OAI.NumberTheory.HeckeWeil.Money.scale 95111 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1061
     let q1063 := q1058 + q1062
     let q1064 := OAI.NumberTheory.HeckeWeil.Money.scale 920 q58 + q1062 + q1053
     have q1065 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 310 (q1063 + q1053) q1064 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 310 _ _ q1053 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 310 q1058 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 610 310 q58)))
     have q1066 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 310
     have q1067 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1066
     have q1068 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1060 q1065 q1067
     let q1069 := OAI.NumberTheory.HeckeWeil.Money.scale 310 q58
     let q1070 := q1069 + q1062
     have q1071 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 305 (q1070 + q1053) q1064 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 610 _ _ q1053 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 610 _ _ q1062 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 310 610 q58)))
     have q1072 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1071 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q1053 _ q1070 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q765 _ _ q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q64))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q198)
     have q1073 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20480 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57)
     have q1074 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q64) _ q1073
     have q1075 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1070 _ q1074
     let q1076 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q64 + (q103 + OAI.NumberTheory.HeckeWeil.Money.scale 20480 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)))
     let q1077 := q1063 + q1076
     have q1078 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 300 (q1070 + q1076) q1077 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300 q1070 q1063 _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 300 q1069 q1058 q1062 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 310 300 q58)))
     have q1079 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1075 q1078 q285
     have q1080 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1072 q1079
     have q1081 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1068 q1080
     have q1082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1076 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 95105 _ q1062 q1058 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 95105 _ _ q1061 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6 95105 _)))
     let q1083 := q1058 + (OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1061)
     let q1084 := q1083 + q1076
     have q1085 := OAI.NumberTheory.HeckeWeil.Money.payScale 5 19021 q1084 q1077 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1082
     have q1086 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20480 20480 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q1087 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ q1086
     have q1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q64) _ q1087
     have q1089 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1083 _ q1088
     let q1090 := q103 + OAI.NumberTheory.HeckeWeil.Money.scale 40960 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
     have q1091 := OAI.NumberTheory.HeckeWeil.Money.payScale 5 4096 q1084 (q1083 + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q64 + q1090)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q1089
     have q1092 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q1093 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1085 q1091 q1092
     let q1094 := q765 + q1090
     have q1095 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1096 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1061 _ q1095
     have q1097 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1096
     have q1098 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1097
     have q1099 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 3 (q1058 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1061) + q1094) (q1083 + q1094) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1098
     have q1100 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1099 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q1094 _ q1083 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q765 _ q1090 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q64)))
     have q1101 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 q1055
     have q1102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1101
     have q1103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1102
     have q1104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1103
     let q1107 := q256 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1108 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q1107
     let q1110 := OAI.NumberTheory.HeckeWeil.Money.scale 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q257
     let q1114 := log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q251
     let q1123 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q1055
     let q1124 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 (log 1) + q1123
     let q1125 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956797440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1124
     have q1126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 537230 q58
     have q1127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1126
     have q1128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1) _ q1127
     have q1129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1125 _ q1128
     let q1130 := OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 q257
     let q1131 := OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 q256 + q1130
     let q1132 := OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 q247
     let q1133 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1132
     let q1134 := OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 q251
     let q1135 := q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q1136 := q1133 + q1135
     let q1137 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q64 + q1131 + q1136
     have q1138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1137 _ q1129
     let q1139 := OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1 + (q75 + OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     let q1140 := OAI.NumberTheory.HeckeWeil.Money.scale 537230 q58
     let q1141 := OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1 + (q1140 + OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     let q1142 := q1141 + q1125
     have q1143 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 310 (q1139 + q1125 + q1137) (q1142 + q1137) q58 q1138
     have q1144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 q1055
     have q1145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 (log 1)) _ q1144
     have q1146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956797440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1145
     have q1147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1139 _ q1146
     have q1148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1137 _ q1147
     let q1151 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 q1055
     let q1152 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 (log 1) + q1151
     let q1153 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956797440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1152
     let q1154 := q1139 + q1153
     have q1155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1154 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q1136 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q1131 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q64)))
     have q1156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 528565 q58
     have q1157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1156
     have q1158 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1) _ q1157
     have q1159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1153 _ q1158
     let q1160 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q64
     let q1161 := q1160 + q1131
     let q1162 := q1161 + q1136
     have q1163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1159
     let q1164 := OAI.NumberTheory.HeckeWeil.Money.scale 528565 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q1165 := OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1 + q1164
     let q1166 := q1165 + q1153 + q1162
     have q1167 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 305 (q1154 + q1162) q1166 q58 q1163
     have q1170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q1165 q1153 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q1164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q1171 := OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 1 + q1164
     let q1172 := q1171 + q1153
     let q1173 := q1172 + q1162
     have q1174 := OAI.NumberTheory.HeckeWeil.Money.payScale 2948546709369931785910140973396271552266240 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1173 q1166 1 q1170
     have q1175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q1176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 528565 q58) _ q1175
     have q1177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 1) _ q1176
     have q1178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1153 _ q1177
     have q1179 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ q1178
     have q1180 := OAI.NumberTheory.HeckeWeil.Money.payScale 2948546709369931785910140973396271552266240 1 q1173
       (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 528565 q58 + OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q1153 + q1162)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1179
     have q1184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1135 _ q1133 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 _ _ q1134 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 _)))
     have q1185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1172 _ q1184
     have q1187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 2948546709369931785910140973396271552266240
       (log 1)
     have q1188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1187
     have q1189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956797440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1188
     have q1190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1171 _ q1189
     have q1191 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1161 + (q1133 + (q1134 + OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))) _ q1190
     have q1195 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 2948546709369931785910140973396271552266240
       (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1132 _ q1195
     have q1197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1196
     have q1198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1197
     let q1199 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999647479377752749984698165124811948244818979761 (log 1) + q1151
     let q1200 := q1171 + (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956797440 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1199)
     have q1201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1200 _ q1198
     have q1202 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2948546709369931785910140973396271552266240 q251
     have q1203 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1202
     have q1204 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1133 _ q1203
     have q1205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1204
     have q1206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1200 _ q1205
     have q1207 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1201 q1206
     have q1208 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 q247
     have q1209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1208
     have q1210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1209
     have q1211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1210
     have q1212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1200 _ q1211
     let q1215 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 q247
     let q1216 := q1161 + (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1215 + (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
     have q1217 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597440 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000004253529586511730793292182592897102643200000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1199 _ q1217
     have q1219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1171 _ q1218
     have q1220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1219
     let q1221 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1199
     let q1222 := q1171 + q1221 + q1216
     have q1223 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000000425352958651173079329218259289710264320 10000 q1222 (q1200 + q1216) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1220
     have q1224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 q1171 _ q1221 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 _ _ q1164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 _)))
     let q1225 := OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1 + q1164
     let q1226 := q1225 + q1221
     have q1227 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000000425352958651173079329218259289710264320 6932 q1222 (q1226 + q1216) 1 q1224
     have q1232 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q1233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q415 _ q1232
     have q1234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1215) _ q1233
     have q1235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1234
     have q1236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1226 _ q1235
     have q1237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1202
     have q1238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1215) _ q1237
     have q1239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1238
     have q1240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1226 _ q1239
     have q1242 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1215 _ q1242
     have q1244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1135 _ q1243
     have q1245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _ q1244
     have q1246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1226 _ q1245
     have q1247 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999647479377752749984698165124811948244818979761 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999641582284334010121126344842865155701714447281
       (log 1)
     have q1248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1247
     have q1249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1248
     have q1250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1225 _ q1249
     let q1251 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1215
     have q1252 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1161 + (q1251 + q1135)) _ q1250
     let q1254 := OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533427042 (log 1) + q1151
     let q1255 := q1225 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1254)
     have q1256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1255 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 _ _ q1161 q247
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2948546709369931785910140973396271552266240 _ q1251 q1135 q247 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1132 q1215 _ q247 q1208)))
     let q1257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1132 + q1135
     have q1258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1257 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1131 _ q1160 q257
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1130 _ _ q257
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 q257)))
     have q1259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1255 _ q1258
     let q1263 := q1161 + q1257
     have q1264 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1254 _ q1264
     have q1266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1225 _ q1265
     have q1267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ q1266
     let q1268 := q1225 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1254)
     have q1269 := OAI.NumberTheory.HeckeWeil.Money.payScale 2948546709369931785910140973396271552266240 6 (q1268 + q1263) (q1255 + q1263) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1267
     have q1270 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1269 q1259
     have q1271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1257 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1131 _ q1160 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2948546709369931785910140973396271552266240 _ _ q1130 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 q256)))
     have q1272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1268 _ q1271
     let q1274 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 q256
     let q1275 := q1160 + (q1274 + q1130) + q1257
     let q1276 := OAI.NumberTheory.HeckeWeil.Money.scale 377413978799351268596498044594722758690078720 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1254
     have q1277 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 2948546709369931785910140973396271552266240 1
     have q1278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1164 _ q1277
     have q1279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1276 _ q1278
     have q1280 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ q1279
     have q1281 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2948546709369931785910140973396271552266240 q1263 _ _ q256 q1271) q1280
     have q1282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 377413978799351268596498044594722758690078720 _ q1276 q1225 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 377413978799351268596498044594722758690078720 _ _ q1254 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 377413978799351268596498044594722758690078720 _)))
     let q1283 := q1268 + q1275
     have q1284 := OAI.NumberTheory.HeckeWeil.Money.payScale 2948546709369931785910140973396271552266240 128 q1283 (q1225 + q1276 + q1275) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1282
     have q1285 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1284
     have q1286 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1281 q1285
     have q1287 := OAI.NumberTheory.HeckeWeil.Money.payScale 8665 340282366920938463463374607431768211456 (q1165 + q1276 + q1263) q1283 q1107 q1286
     have q1288 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 528565 8665 q58
     have q1289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2948546709369931785910140973396271552266240
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1288
     have q1290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 29485467093699317859101409733962715522662400000000000000000000000000000000000000000000000000000000002948546709369931785910140973396271552266240 1) _ q1289
     have q1291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1276 _ q1290
     have q1292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ q1291
     have q1295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521
       (log 1)
     have q1296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1151 _ q1295
     have q1297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 377413978799351268596498044594722758690078720 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1296
     have q1298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1141 _ q1297
     have q1299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ q1298
     have q1300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 377413978799351268596498044594722758690078720 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1152 _ q1300
     have q1302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1141 _ q1301
     have q1303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1263 _ q1302
     let q1304 := q1141 + (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956792241 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1152)
     have q1305 := OAI.NumberTheory.HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 1
       (q1141 + (OAI.NumberTheory.HeckeWeil.Money.scale 377413978799351268596498044594722758690078720 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1152) + q1263) (q1304 + q1263) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1303
     have q1306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1161 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 _ q1133 q1135 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 _ _ q1132 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999644530831043380052912254983838551973266713521 _)))
     have q1307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1304 _ q1306
     have q1308 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1305 q1307
     have q1310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1162 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5199 _ q1125 q1141 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5199 _ _ q1124 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956792241 5199 _)))
     have q1311 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 3
       (q1141 + (OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026432000000000000000000000000000000000000000000000000000000000000021944809842731321508753028433274731956792241 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1124) + q1162) (q1142 + q1162) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1310
     have q1312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1142 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q1161 _ q1136 q64 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q1160 _ q1131 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q64)))
     have q1313 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1311 q1312
     have q1321 := fun (q1105 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1106 : q1108 ≤ q58)
       (q1109 : q1110 < q256) (q1111 : q247 ≤ q257) (q1112 : log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q1113 : q247 = q1114) (q1115 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q251) (q1116 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1117 : log 1 = 0) (q1118 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q1119 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q1120 : q64 = q65) (q1121 : q1055 = q1069) => have q1149 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1121 :); have q1150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1143 q1148 q1149 :);
       have q1168 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1120 :); have q1169 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1155 q1167 q1168 :);
       have q1181 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1174 q1180 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1119) :); have q1182 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1169 q1181 :);
       have q1183 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1150 q1182 :); have q1186 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1179 q1185 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1118) :);
       have q1192 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1117 :); have q1193 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 2948546709369931785910140973396271552266240 _) q1191 q1192 :); have q1194 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1186 q1193 :);
       have q1213 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1113 :); have q1214 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1207 q1212 q1213 :);
       have q1228 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1223 q1227 q1116 :); have q1229 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1214 q1228 :);
       have q1230 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1194 q1229 :); have q1231 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1183 q1230 :);
       have q1241 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1236 q1240 q1115 :); have q1253 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1246 q1252 q1112 :);
       have q1260 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1256 q1259 q1111 :); have q1261 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1253 q1260 :);
       have q1262 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1241 q1261 :); have q1273 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1270 q1272 q1109 :);
       have q1293 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1287 q1292 q1106 :); have q1294 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1273 q1293 :);
       have q1309 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1299 q1308 q1105 :); have q1319 := (fun (q1122 : q1055 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 3 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q64) =>
       have q1314 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q1304 q1162 q1055 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q1141 q1055
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q1124 q1152 _ q1055 q1145))) q1313 q1122 :); have q1315 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1309 q1314 :);
       have q1316 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1294 q1315 :); have q1317 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1262 q1316 :); have q1318 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1231 q1317 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1318 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1319 :)
     have q1322 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q685 1
     have q1328 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
     have q1329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1328
     have q1335 := fun (q1323 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1324 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1326 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q1323 :);
       have q1327 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q1324 :); have q1333 := (fun (q1325 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q1330 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q1329 q1325 :); have q1331 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1327 q1330 :); have q1332 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1326 q1331 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1332 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1333 :)
     have q1336 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1335 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1337 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1322 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1336
     let q1344 := q693 + (q635 + q694)
     let q1345 := q637 + q1344
     have q1346 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q632 + q1344) q1345 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q632 q637 _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q290 q597 q631 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235)))
     have q1349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q333 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q694 _ q643 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q245)))
     have q1362 := fun (q1338 : q253 = q597) (q1339 : q245 = q225) (q1340 : q245 ≤ q235) (q1341 : q253 ≤ q58) (q1342 : 0 < q225) => have q1347 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1338 :);
       have q1348 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1346 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1344 _ q632 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q693 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q635 q643 q694 q253 q963))) q1347 :); have q1350 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1339 :); have q1351 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q632 q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q333 q693 _ q225 q709)) q1349 q1350 :); have q1352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1349
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q632 q705 _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q290 _ q631 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q235))) q1340 :);
       have q1353 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1351 q1352 :); have q1354 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1348 q1353 :); have q1355 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q705 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q333 q253 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q635 q643 q694 q253 q963)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q705 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q1341 :); have q1360 := (fun (q1343 : q58 < q692) =>
       have q1356 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q705 _ q1344 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 _ q1345 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q705 q637 q1344 q235 q714)) q1343 :);
       have q1357 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 67 _ _ _ _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payZero 68 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ q1344 _ q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q333 q693 _ q225 q709)) q1342) q1356 :); have q1358 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1355 q1357 :);
       have q1359 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1354 q1358 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1359 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1360 :)
     have q1363 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1362 q297 q339 q502 q537 q458
     have q1364 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ q692 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q235 q257 q555 5) _ _ _ q585 q623 q1363
     have q1365 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q585 128 q1364
     let q1372 := q633 + (q635 + q634)
     let q1373 := q637 + q1372
     have q1374 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q632 + q1372) q1373 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q632 q637 _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q290 q597 q631 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q235)))
     have q1389 := fun (q1366 : q253 = q597) (q1367 : q245 = q225) (q1368 : q245 ≤ q235) (q1369 : q253 ≤ q58) (q1370 : 0 < q225) => have q1375 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1366 :);
       have q1376 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1374 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1372 _ q632 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q633 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q635 q643 q634 q253 q963))) q1375 :); have q1377 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1367 :); have q1378 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q632 q225 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q333 q633 _ q225 q655)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q632 q245
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q333 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q634 _ q643 q245 q642))) q1377 :); have q1379 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q632 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q333 q245 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q634 _ q643 q245 q642)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q632 q651 _ q235 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q290 _ q631 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q235))) q1368 :);
       have q1380 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1378 q1379 :); have q1381 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1376 q1380 :); have q1382 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q651 q253 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q333 q253 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q635 q643 q634 q253 q963)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q651 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) q1369 :); have q1387 := (fun (q1371 : q58 ≤ q630) =>
       have q1383 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q651 _ q1372 q58 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q631 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q58))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 _ q1373 q235 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 64 q651 q637 q1372 q235 q660)) q1371 :);
       have q1384 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 35 _ _ _ _ q225 (@OAI.NumberTheory.HeckeWeil.Money.payZero 36 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ q1372 _ q225
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q333 q633 _ q225 q655)) q1370) q1383 :); have q1385 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1382 q1384 :);
       have q1386 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1381 q1385 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1386 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1387 :)
     have q1390 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1389 q297 q339 q502 q537 q458
     have q1391 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ q630 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q235 q257 q555 6) _ _ _ q585 q623 q1390
     have q1401 := fun (q1392 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1393 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q1395 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1392 :);
       have q1396 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q1393 :); have q1399 := (fun (q1394 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q1397 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1396
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q1394) :); have q1398 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1395 q1397 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1398 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1399 :)
     have q1402 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1401 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1403 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q685 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q444 q1402
     have q1404 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q1405 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1321 q1337 q1365 q1391 q570 q1403 q459 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q224 (@exp_pos _) q456) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one
       (@log_exp _) q1404 q198 q1066
     have q1406 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1100 q1104 q1405
     have q1407 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1093 q1406
     have q1408 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q1055
     have q1409 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1408
     have q1410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1409
     have q1411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1410
     have q1412 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q1413 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q1055
     have q1414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1413 _ q1412
     have q1415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1414
     have q1416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1094 _ q1415
     let q1417 := q1058 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1413)
     have q1418 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 (q1058 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1413) + q1094) (q1417 + q1094) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1416
     have q1419 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1418 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1094 _ q1417 q57 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1090 _ q765 q57
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q103 q746 _ q57 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q57))))
     have q1420 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q1054
     have q1421 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q49
     have q1422 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1421 1
     have q1423 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q536 q32
     have q1424 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 310 q1423
     let q1426 := q3 + q54
     let q1428 := q1426 + q54
     let q1430 := q1428 + q54
     let q1435 := OAI.NumberTheory.HeckeWeil.Money.scale 16 q54
     let q1437 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q49
     let q1438 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q1428
     let q1439 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q1430
     let q1440 := q1438 + q1439
     let q1441 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q1054 + q1437
     let q1442 := q1440 + q1441
     let q1443 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q3
     have q1444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1443 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q1435 q1426 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1426))
     have q1445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1442 _ q1444
     have q1446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 2 q54
     have q1447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1426) _ q1446
     have q1448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3) _ q1447
     have q1449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1442 _ q1448
     have q1450 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q1442 q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q1443 _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q3))) q1449
     have q1453 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3 + (OAI.NumberTheory.HeckeWeil.Money.scale 18 q54 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1426)) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q1440 q1441 q1428 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q1438 q1439 q1428 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1428)))
     let q1454 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q1428 + q1439 + q1441
     have q1455 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1426
     have q1456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 18 q54) _ q1455
     have q1457 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3) _ q1456
     have q1458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1454 _ q1457
     have q1459 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 18 2 q54
     let q1460 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q1426
     have q1461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1460 _ q1459
     have q1462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3) _ q1461
     have q1463 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1454 _ q1462
     have q1464 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1458 q1463
     let q1468 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q3 + (OAI.NumberTheory.HeckeWeil.Money.scale 20 q54 + q1460)
     have q1469 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1430
     have q1470 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1428) _ q1469
     have q1471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1441 _ q1470
     have q1472 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1468 _ q1471
     have q1473 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1428
     have q1474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1430) _ q1473
     have q1475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1441 _ q1474
     have q1476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1468 _ q1475
     have q1477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 2 q54
     have q1478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1460 _ q1477
     have q1479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q3) _ q1478
     have q1480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1438 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1430 + q1441) _ q1479
     have q1481 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1476 q1480
     let q1484 := q1443 + (OAI.NumberTheory.HeckeWeil.Money.scale 22 q54 + q1460)
     have q1485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q1054) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q49)
     have q1486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1438 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1430) _ q1485
     have q1487 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1484 _ q1486
     have q1492 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q1054
     have q1493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q49) _ q1492
     have q1494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1438 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1430) _ q1493
     have q1495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1484 _ q1494
     let q1497 := q1440 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1054 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q49)
     have q1498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1497 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10 _ _ q1443 q54 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10 _ _ q1460 q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 22 10 q54)))
     have q1501 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1497 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 16 _ _ q1443 q54 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 16 q1435 _ q1460 q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 16 16 q54)))
     let q1502 := q1443 + (q1435 + q1460)
     have q1503 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 16 (q1502 + q1497) (q1443 + (OAI.NumberTheory.HeckeWeil.Money.scale 32 q54 + q1460) + q1497) q54 q1501
     have q1504 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q1054
     have q1505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 q49) _ q1504
     have q1506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1440 _ q1505
     have q1507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1502 _ q1506
     have q1509 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q1502 + (q1440 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q1054 + q1437)))
       (q1502 + (q1440 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q1054 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q49))) q49 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q1502 q49
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q1440 q49 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q1437 _ _ q49 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q49))))
     have q1510 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1502 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q1441 q1440 q1054 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q1437 q1054
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q1054)))
     have q1517 := fun (q1425 : q1426 = q1426) (q1427 : q1428 = q1428) (q1429 : q1430 = q1430) (q1431 : q3 = q49) (q1432 : q1054 < q1430) (q1433 : 0 < q54) (q1434 : q1435 < q1054) =>
       have q1451 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1425 :); have q1452 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1445 q1450 q1451 :); have q1465 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1427 :);
       have q1466 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1453 q1464 q1465 :); have q1467 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1452 q1466 :);
       have q1482 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1429 :); have q1483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1472 q1481 q1482 :); have q1488 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1431 :);
       have q1489 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q1443 _ _ q3
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q3))) q1487 q1488 :); have q1490 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1483 q1489 :); have q1491 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1467 q1490 :);
       have q1496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1495 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q1484 q1430 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q1440 _ q1430
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q1439 q1438 q1430 q1469))) q1432 :); have q1499 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 10 _) q1498 q1433 :);
       have q1500 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1496 q1499 :); have q1508 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1503 q1507 q1434 :); have q1515 := (fun (q1436 : q1437 < q1054) =>
       have q1511 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1509 q1510 q1436 :); have q1512 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1508 q1511 :);
       have q1513 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1500 q1512 :); have q1514 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1491 q1513 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1514 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1515 :)
     have q1518 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1426
     have q1519 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1428
     have q1520 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q1430
     have q1521 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 310
     have q1522 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 309
     have q1523 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q30 q1522
     have q1524 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 309
     have q1525 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1523 q1524
     have q1526 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1521 q1525
     have q1527 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3) q42
     have q1528 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1527 q42
     have q1529 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1528 q42
     have q1530 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1529 q1526
     have q1533 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q25 q1423
     let q1535 := OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q64
     have q1538 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q54
     have q1539 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q1538 4
     have q1544 := fun (q1534 : q1535 < q1055) (q1536 : 0 < q1054) => have q1542 := (fun (q1537 : q1054 ≤ q1435) => have q1540 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q1420 _ q1435 _ q1539 q1536 q1537 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q1540 q1534 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1542 :)
     let q1563 := OAI.NumberTheory.HeckeWeil.Money.scale 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q225
     let q1564 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1563
     let q1565 := OAI.NumberTheory.HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1055
     let q1566 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q1565
     let q1567 := q1564 + q1566
     let q1568 := OAI.NumberTheory.HeckeWeil.Money.scale 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q235 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q1569 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 659297085909318272960288301899050909695999999999999999999999999999999999999999999999999999999999994444525407177156877458345064409913376574013440 q58
     have q1570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q1569
     have q1571 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1568 _ q1570
     have q1572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1567 _ q1571
     let q1573 := OAI.NumberTheory.HeckeWeil.Money.scale 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q253
     let q1574 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q257
     let q1575 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q256 + q1574
     let q1576 := OAI.NumberTheory.HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q64 + q1573 + q1575
     let q1577 := OAI.NumberTheory.HeckeWeil.Money.scale 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q245
     let q1578 := q1577 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q1579 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q247
     let q1580 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q251
     let q1581 := q1580 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q1582 := q1579 + q1581
     let q1583 := q1578 + q1582
     let q1584 := q1576 + q1583
     have q1585 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1584 _ q1572
     let q1586 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q75 + q1568
     let q1587 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 659297085909318272960288301899050909695999999999999999999999999999999999999999999999999999999999994444525407177156877458345064409913376574013440 q58 + q1568
     let q1588 := q1587 + q1567
     have q1589 := OAI.NumberTheory.HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 310 (q1586 + q1567 + q1584)
       (q1588 + q1584) q58 q1585
     have q1590 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1586 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1566 _ q1564 q1055
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1565 _ _ q1055
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1055)))
     have q1591 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1584 _ q1590
     have q1594 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1583 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 _ _ q1575 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1160 _ q1573 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q64)))
     let q1595 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964158228433401012112634484286515570171445248 q1055
     let q1596 := q1564 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q1595)
     let q1597 := q1586 + q1596
     have q1598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1597 _ q1594
     have q1599 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 648663261943038945977057845416808153087999999999999999999999999999999999999999999999999999999999994534129836093654347176758853693624451145400320 q58
     have q1600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q1599
     have q1601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1568 _ q1600
     have q1602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1596 _ q1601
     let q1603 := q1160 + q1573
     let q1604 := q1603 + q1575
     let q1605 := q1604 + q1583
     have q1606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1605 _ q1602
     let q1607 := OAI.NumberTheory.HeckeWeil.Money.scale 648663261943038945977057845416808153087999999999999999999999999999999999999999999999999999999999994534129836093654347176758853693624451145400320 q58
     let q1608 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q1607
     let q1609 := q1608 + q1568 + q1596 + q1605
     have q1610 := OAI.NumberTheory.HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 305 (q1597 + q1605) q1609 q58 q1606
     have q1614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1596 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 _ q1568 q1608 q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q290 _ _ q235
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q235)))
     have q1615 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1605 _ q1614
     let q1616 := q290 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     let q1617 := q1608 + q1616 + q1596
     have q1618 := OAI.NumberTheory.HeckeWeil.Money.payScale 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 100
       (q1617 + q1605) q1609 q235 q1615
     have q1619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1583 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1603 _ q1575 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1573 _ q1160 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q253)))
     have q1620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1617 _ q1619
     have q1623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1596 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q1608 q1616 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q1607 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q1624 := q1160 + OAI.NumberTheory.HeckeWeil.Money.scale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999820791142167005060563172421432577850857222774 q253 + q1575
     let q1625 := q1624 + q1583
     have q1626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1625 _ q1623
     let q1627 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q1607
     let q1628 := q1627 + q1616
     let q1629 := q1628 + q1596
     let q1630 := q1629 + q1625
     have q1631 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1630 (q1617 + q1625) 1 q1626
     have q1632 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1596 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1616 _ q1627 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q290 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q1633 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1625 _ q1632
     have q1634 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q1630 (q1627 + (q290 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q1596 + q1625)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1633
     have q1638 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1578 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1581 _ q1579 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q1580 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q1639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1638
     have q1640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1629 _ q1639
     have q1642 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
     have q1643 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1595 _ q1642
     have q1644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1564 _ q1643
     have q1645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1628 _ q1644
     let q1646 := q1624 + (q1578 + (q1579 + (q1580 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
     have q1647 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1646 _ q1645
     let q1651 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q1595
     have q1652 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q225
     have q1653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1652
     have q1654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1651 _ q1653
     have q1655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1628 _ q1654
     have q1656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1646 _ q1655
     have q1657 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q245
     have q1658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1657
     have q1659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1579 + (q1580 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q1658
     have q1660 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1659
     let q1661 := q1628 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q333 + q1651)
     have q1662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1661 _ q1660
     have q1665 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q1666 := OAI.NumberTheory.HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722277400 q245
     have q1667 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1666 _ q1665
     have q1668 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1579 + (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q1667
     have q1669 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1668
     have q1670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1661 _ q1669
     have q1671 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q251
     have q1672 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1671
     have q1673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1579 _ q1672
     have q1674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1666 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1673
     have q1675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1674
     have q1676 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1661 _ q1675
     have q1677 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1670 q1676
     let q1678 := q1666 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q1679 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q247
     have q1680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1679
     have q1681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1678 _ q1680
     have q1682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1681
     have q1683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1661 _ q1682
     have q1686 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3538256051243918143092169168075525862719488 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q333 _ q1686
     have q1688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1651 _ q1687
     have q1689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1628 _ q1688
     let q1690 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q247
     let q1691 := q1624 + (q1678 + (q1690 + (q415 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
     have q1692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1691 _ q1689
     let q1693 := OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q333 + q1651
     let q1694 := q1628 + q1693 + q1691
     have q1695 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q1694 (q1661 + q1691) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1692
     have q1696 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1693 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q1627 _ q1616 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q1607 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
     have q1697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1691 _ q1696
     let q1698 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q1607
     let q1699 := q1698 + q1616 + q1693
     have q1700 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q1694 (q1699 + q1691) 1 q1697
     have q1706 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q1707 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q415 _ q1706
     have q1708 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1690 _ q1707
     have q1709 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1678 _ q1708
     have q1710 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1709
     have q1711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1699 _ q1710
     have q1712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q1678 q251
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q1581 q1690 q251 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q415 q1580 _ q251 q1671)))
     have q1713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1699 _ q1712
     have q1715 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1657
     have q1716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1690 + q1581) _ q1715
     have q1717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1624 _ q1716
     have q1718 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1699 _ q1717
     have q1719 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 q235
     have q1720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1719
     have q1721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1698 _ q1720
     have q1722 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1693 _ q1721
     let q1723 := q1577 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q1724 := q1723 + (q1690 + q1581)
     have q1725 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1624 + q1724) _ q1722
     have q1728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1724 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1603 _ q1575 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1573 _ q1160 q253
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q253)))
     have q1729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1698 + q1568 + q1693) _ q1728
     have q1730 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1693 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1698 _ q1568 q58
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q1607 _ _ q58
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 648663261943038945977057845416808153087999999999999999999999999999999999999999999999999999999999994534129836093654347176758853693624451145400320 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999910395571083502530281586210716288925428611387 q58)))
     let q1731 := q1604 + q1724
     have q1732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1731 _ q1730
     let q1734 := OAI.NumberTheory.HeckeWeil.Money.scale 659297085909318272960288301899050909695999999999999999999999999999999999999999999999999999999999994444525407177156877458345064409913376574011707 q58
     let q1735 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q1734 + q1568
     have q1736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1652
     have q1737 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1651 _ q1736
     have q1738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ q1737
     have q1739 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1731 _ q1738
     let q1743 := q1735 + (OAI.NumberTheory.HeckeWeil.Money.scale 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1563 + q1651)
     have q1744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1743 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q1724 q1604 q247
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1582 _ q1723 q247 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q1579 q1690 q1581 q247 q1679)))
     let q1745 := q1723 + q1582
     have q1746 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1745 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1575 _ q1603 q257
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1574 _ _ q257
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q257)))
     have q1747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1743 _ q1746
     have q1749 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 3538256051243918143092169168075525862719488 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1563 _ q1749
     have q1751 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1651 _ q1750
     have q1752 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ q1751
     let q1753 := q1604 + q1745
     have q1754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1753 _ q1752
     let q1755 := q1735 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1563 + q1651)
     have q1756 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q1755 + q1753) (q1743 + q1753) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1754
     have q1757 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1756 q1747
     have q1758 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1745 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1575 _ q1603 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q1574 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q256)))
     have q1759 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1755 _ q1758
     let q1762 := OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1563
     let q1763 := q1762 + q1651
     have q1764 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
     have q1765 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1734 _ q1764
     have q1766 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1568 _ q1765
     have q1767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1763 _ q1766
     let q1768 := q1603 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q256 + q1574) + q1745
     have q1769 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1768 _ q1767
     have q1770 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1753 _ _ q256 q1758) q1769
     have q1771 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1735 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ q1762 q1651 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q1563 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 75482795759870253719299608918944551738015744 _)))
     have q1772 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1768 _ q1771
     let q1773 := q1755 + q1768
     have q1774 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q1773 (q1735 + q1763 + q1768) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1772
     have q1775 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1774
     have q1776 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1770 q1775
     have q1777 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q1734 + q1568 + q1763 + q1753) q1773 q1107 q1776
     have q1778 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 659297085909318272960288301899050909695999999999999999999999999999999999999999999999999999999999994444525407177156877458345064409913376574011707 1733 q58
     have q1779 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q1778
     have q1780 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1568 _ q1779
     have q1781 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1763 _ q1780
     have q1782 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1753 _ q1781
     have q1784 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1587 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 _ q1651 q1762 q1055
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1565 q1595 _ q1055
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1055)))
     have q1785 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1753 _ q1784
     let q1786 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q1565
     have q1787 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 75482795759870253719299608918944551738015744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1788 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1563 _ q1787
     have q1789 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1786 _ q1788
     have q1790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1587 _ q1789
     have q1791 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1753 _ q1790
     let q1792 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1563
     let q1793 := q1587 + (q1792 + q1786)
     have q1794 := OAI.NumberTheory.HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 4 (q1587 + (q1762 + q1786) + q1753)
       (q1793 + q1753) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1791
     have q1795 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1745 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1603 _ q1575 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q1160 _ q1573 q64
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999982079114216700506056317242143257785085722624 q64)))
     have q1796 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1793 _ q1795
     have q1797 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1794 q1796
     let q1799 := q1576 + q1745
     have q1800 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1799 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q1587 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q1566 q1786 q1792 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q1565 _ q1642)))
     have q1801 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 589709341873986357182028194679254310453248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1802 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1563 _ q1801
     have q1803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1566 _ q1802
     have q1804 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1587 _ q1803
     have q1805 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1799 _ q1804
     have q1806 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 (q1587 + (q1792 + q1566) + q1799) (q1588 + q1799) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1805
     have q1807 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1582 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q1577 _ q1665)
     have q1808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1576 _ q1807
     have q1809 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1588 _ q1808
     have q1810 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1806 q1809
     have q1819 := fun (q1545 : log 1 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q1546 : q1108 ≤ q58)
       (q1547 : q1110 < q256) (q1548 : q247 ≤ q257) (q1549 : q247 = q1114) (q1550 : 0 < q225) (q1551 : q253 ≤ q58) (q1552 : q245 ≤ q235) (q1553 : q245 = q225) (q1554 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q251) (q1555 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1556 : log 1 = 0) (q1557 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q1558 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q1559 : q253 = q597) (q1560 : q64 = q65) (q1561 : q1055 = q1069) => have q1592 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1561 :); have q1593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1589 q1591 q1592 :);
       have q1611 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1560 :); have q1612 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1598 q1610 q1611 :);
       have q1613 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1593 q1612 :); have q1621 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1559 :); have q1622 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1618 q1620 q1621 :);
       have q1635 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1631 q1634 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1558) :); have q1636 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1622 q1635 :);
       have q1637 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1613 q1636 :); have q1641 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1633 q1640 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1557) :);
       have q1648 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1556 :); have q1649 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q1647 q1648 :); have q1650 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1641 q1649 :);
       have q1663 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1553 :); have q1664 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1656 q1662 q1663 :); have q1684 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1549 :);
       have q1685 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1677 q1683 q1684 :); have q1701 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1695 q1700 q1555 :);
       have q1702 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1685 q1701 :); have q1703 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1664 q1702 :); have q1704 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1650 q1703 :);
       have q1705 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1637 q1704 :); have q1714 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1711 q1713 q1554 :);
       have q1726 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1718 q1725 q1552 :); have q1727 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1714 q1726 :);
       have q1733 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1729 q1732 q1551 :); have q1740 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1063382396627932698323045648224275660799999999999999999999999999999999999999999999999999999999999991039557108350253028158621071628892542861138700 _) q1739 q1550 :);
       have q1741 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1733 q1740 :); have q1742 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1727 q1741 :);
       have q1748 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1744 q1747 q1548 :); have q1760 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1757 q1759 q1547 :);
       have q1761 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1748 q1760 :); have q1783 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1777 q1782 q1546 :);
       have q1811 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1800 q1810 q1545 :); have q1817 := (fun (q1562 : q1055 ≤ q1535) => have q1798 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1785 q1797 q1562 :);
       have q1812 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1798 q1811 :); have q1813 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1783 q1812 :); have q1814 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1761 q1813 :);
       have q1815 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1742 q1814 :); have q1816 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1705 q1815 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1816 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1817 :)
     have q1820 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1819 q1337 q1365 q1391 q570 q459 q458 q537 q502 q339 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q224
       (@exp_pos _) q456) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one (@log_exp _) q1404 q297 q198 q1066
     have q1821 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1544 q1820 q1424
     let q1825 := q1417 + q1053
     have q1826 := OAI.NumberTheory.HeckeWeil.Money.payScale 5 4096 q1825 (q1417 + (q765 + (q746 + OAI.NumberTheory.HeckeWeil.Money.scale 40960 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))))) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480 q1053 _ q1417 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480 _ _ q765 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 20480 _ _ q746 _ q1086)))
     have q1827 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 95110 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1828 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1413 _ q1827
     have q1829 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1058 _ q1828
     have q1830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1053 _ q1829
     have q1831 := OAI.NumberTheory.HeckeWeil.Money.payScale 5 19022 q1825 (q1058 + (OAI.NumberTheory.HeckeWeil.Money.scale 95111 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1413) + q1053) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1830
     have q1832 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
     have q1833 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1826 q1831 q1832
     have q1837 := fun (q1052 : ¬q3 + q14 + q14 + q14 ≤ q8) => have q1531 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q1530 q1052 :); have q1532 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1531 :);
       have q1822 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1517 q1518 q1519 q1520 q194 q1532 q1533 q1821 :); have q1823 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q1420 _ q1437 _ q1422 q1424 q1822 :);
       have q1824 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1411 q1419 q1823 :); have q1834 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1824 q1833 :);
       have q1835 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1407 q1834 :); have q1836 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1081 q1835 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1836 :)
     have q1838 := le_imp_le_of_le_of_le q1051 (@le_refl ℝ instPreorder q8) (Classical.byContradiction q1837)
     have q1839 := le_imp_le_of_le_of_le q908 (@le_refl ℝ instPreorder q8) q1838
     have q1840 := le_imp_le_of_le_of_le q222 (@le_refl ℝ instPreorder q8) q1839
     have q1841 := le_imp_le_of_le_of_le q12 (@le_refl ℝ instPreorder q8) q1840
     have q1842 := le_imp_le_of_le_of_le q7 (@le_refl ℝ instPreorder q8) q1841
     have q1844 := @congrArg _ Prop _ _ (fun _a => _a < 0) (by norm_num : (-1 + (C - 0) + (1 - C) = 0))
     have q1845 := @Mathlib.Tactic.Linarith.zero_lt_one _ _ _ instIsStrictOrderedRing
     have q1846 := @neg_neg_of_pos _ _ _ instIsOrderedAddMonoid _ q1845
     have q1849 := @Mathlib.Tactic.Linarith.sub_nonpos_of_le _ _ _ instIsOrderedRing _ _ hc
     have q1852 := fun (q1843 : C < 0) => have q1847 := (@Mathlib.Tactic.Linarith.sub_neg_of_lt _ _ _ instIsOrderedRing _ _ q1843 :); have q1848 := (@Mathlib.Tactic.Linarith.add_neg _ _ _ instIsStrictOrderedRing _ _ q1846 q1847 :);
       have q1850 := (@Mathlib.Tactic.Linarith.add_lt_of_neg_of_le _ _ _ instIsStrictOrderedRing _ _ _ q1848 q1849 :); (Mathlib.Tactic.Linarith.lt_irrefl (Eq.mp q1844 q1850) :)
     have q1853 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q1 q1842 (le_of_not_gt q1852)
     let q1855 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log (ParamV.P u ^ 320))
     let q1856 := log (q1054 * C)
     let q1857 := q1123 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q1856
     let q1858 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 (log 1) + q1855 + q1857
     have q1859 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 554560 q58
     have q1860 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1) _ q1859
     have q1861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1860
     have q1862 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1858 _ q1861
     let q1863 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 (log C) + q1274
     let q1864 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 q257
     let q1865 := q224 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
     let q1866 := log q1865
     let q1867 := q1863 + (q1864 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248000000000 q1866)
     let q1868 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 q251
     let q1869 := q1868 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q1870 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1215
     let q1871 := q1869 + q1870
     let q1872 := q1867 + q1871
     have q1873 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1862
     let q1874 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1 + q75 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q1875 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1 + OAI.NumberTheory.HeckeWeil.Money.scale 554560 q58
     let q1876 := q1875 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1858
     have q1877 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 320 (q1874 + q1858 + q1872) (q1876 + q1872) q58 q1873
     have q1878 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (log (ParamV.P u ^ 320) :)
     have q1879 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 (log 1)) _ q1878
     have q1880 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1857 _ q1879
     have q1881 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1874 _ q1880
     have q1882 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1881
     have q1883 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 320
     have q1884 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1883
     have q1885 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1877 q1882 q1884
     have q1886 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q1055
     have q1887 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1733 q1856) _ q1886
     have q1888 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440
       (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log (ParamV.P u ^ 320)) :) _ q1887
     have q1889 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1874 _ q1888
     have q1890 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1889
     let q1891 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q1055 + OAI.NumberTheory.HeckeWeil.Money.scale 1733 q1856
     let q1892 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440
       (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log (ParamV.P u ^ 320)) + q1891
     have q1893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1) _ q1126
     have q1894 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1893
     have q1895 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1892 _ q1894
     have q1896 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1895
     let q1897 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1 + q1140
     let q1898 := q1897 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1892 + q1872
     have q1899 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 310 (q1874 + q1892 + q1872) q1898 q58 q1896
     have q1900 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1890 q1899 q1067
     have q1901 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1885 q1900
     have q1902 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q1903 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1140 _ q1902
     have q1904 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1903
     have q1905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1892 _ q1904
     have q1906 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1905
     let q1907 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480 1 + q1140
     let q1908 := q1907 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q1909 := q1908 + q1892
     let q1910 := q1909 + q1872
     have q1911 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453247999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1910 q1898 1 q1906
     have q1912 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453247999998267 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q1913 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q1912
     have q1914 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1907 _ q1913
     have q1915 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1892 _ q1914
     have q1916 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1872 _ q1915
     have q1917 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453247999998267 1 q1910 (q1907 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999996534
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000043889619685462643017506056866549463913594880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1892 + q1872) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q1916
     have q1918 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1911 q1917 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1404)
     have q1919 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1867 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453247999998267 q1869 _ q1870 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453247999998267 _ _ q1868 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453247999998267 589709341873986357182028194679254310453247999998267 _)))
     have q1920 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1909 _ q1919
     have q1921 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1916 q1920 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have q1922 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1918 q1921
     have q1923 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1901 q1922
     have q1924 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 5897093418739863571820281946792543104532480
       (log 1)
     have q1925 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log (ParamV.P u ^ 320)) :) _ q1924
     have q1926 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1891 _ q1925
     have q1927 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1908 _ q1926
     let q1928 := q1868 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999996534 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q1929 := q1928 + q1870
     let q1930 := q1867 + q1929
     have q1931 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1930 _ q1927
     have q1932 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 5897093418739863571820281946792543104532480 _) q1931 q971
     have q1933 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1929 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248000000000 _ _ q1863 q1866
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248000000000 _ _ q1864 q1866 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248000000000 q1866)))
     let q1934 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999294958755505499969396330249623896489637969920
       (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log (ParamV.P u ^ 320))
     let q1935 := q1908 + (q1934 + q1891)
     have q1936 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1935 _ q1933
     let q1937 := q1864 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1866
     let q1938 := q1863 + q1937
     let q1939 := q1935 + (q1938 + q1929)
     have q1940 := OAI.NumberTheory.HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480 100000000 q1939 (q1935 + q1930) q1866 q1936
     have q1941 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1938 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1928 _ q1870 q251
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1868 _ _ q251
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q251)))
     have q1942 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1935 _ q1941
     let q1943 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064960 q251 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999996534 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q1870
     let q1944 := q1938 + q1943
     have q1945 := OAI.NumberTheory.HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480 1 q1939 (q1935 + q1944) q251 q1942
     have q1946 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1940 q1945 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.rpQ q224 0 99999999
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ q224 q454)))
     have q1947 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1932 q1946
     have q1948 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1908 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q1891 q1934 q1856 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ _ q1856
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q1856)))
     have q1949 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1944 _ q1948
     have q1950 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q1856) _ q1886
     have q1951 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1934 _ q1950
     have q1952 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1908 _ q1951
     have q1953 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1944 _ q1952
     have q1954 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1943 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 q1863 _ q1937 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q1274 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 _)))
     let q1955 := q1934 + (q1123 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q1856)
     let q1956 := q1908 + q1955
     have q1957 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1956 _ q1954
     have q1958 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1953 q1957
     have q1959 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 160
     have q1960 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr C) q1526
     have q1961 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm C q1054
     have q1962 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1960 q1961
     have q1963 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 320
     have q1964 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 319
     have q1965 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q30 q1964
     have q1966 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 319
     have q1967 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1965 q1966
     have q1968 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1963 q1967
     have q1969 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1962 q1968
     let q1976 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log C) + q1274
     let q1977 := q1976 + q1937
     have q1978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1977 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 _ q1870 q1928 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 _ _ q1215 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428904960 5897093418739863571820281946792543104532480 _)))
     have q1979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1956 _ q1978
     have q1980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1977 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1928 _ q1870 q251
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1868 _ _ q251
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q251)))
     have q1981 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1956 _ q1980
     have q1982 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1979 q1981
     have q1983 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q247
     have q1984 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428904960 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1983
     have q1985 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1928 _ q1984
     have q1986 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1977 _ q1985
     have q1987 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1956 _ q1986
     have q1988 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1982 q1987 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q459)
     have q1992 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35382560512439181430921691680755258627194880 8507059173023461586584365185794205286399999999975000000000000000000000000000000000000000000000000000000000008507059173023461586584365185794205286400000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1993 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1992
     have q1994 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1907 _ q1993
     have q1995 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1955 _ q1994
     let q1996 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064960 q247
     let q1997 := q1977 + (q1928 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428904960 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1996))
     have q1998 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1997 _ q1995
     let q1999 := q1907 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1955 + q1997
     have q2000 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999997500000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640 10000 q1999 (q1956 + q1997)
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1998
     have q2001 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1
     have q2002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1140 _ q2001
     have q2003 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q2002
     have q2004 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1955 _ q2003
     have q2005 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1997 _ q2004
     let q2006 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000011794186837479727143640563893585086209064960 1 + q1140
     let q2007 := q2006 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194880
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2008 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999997500000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640 6932 q1999
       (q2007 + q1955 + q1997) 1 q2005
     have q2009 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2000 q2008 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q2010 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1997 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ q1955 q2007 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q1934 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q1855 _ _ _ q1878)))
     have q2011 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999294958755505499969396330249623896489637969920 (log 1) + q1855) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q1123 q1856 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q1856))
     have q2012 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2007 _ q2011
     have q2013 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1997 _ q2012
     have q2021 := fun (q2014 : 0 < q1054) (q2015 : 0 ≤ ParamV.P u) => have q2019 := (fun (q2016 : ParamV.P u ≤ 0) => have q2017 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 309 q2015 q2016 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q2017 q2014 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q2019 :)
     have q2029 := fun (q2022 : 0 < q1054 * C) (q2023 : 0 ≤ C) => have q2027 := (fun (q2024 : q1054 ≤ 0) => have q2025 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q2024 q2023 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q2025 q2022 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q2027 :)
     have q2030 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
     have q2031 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q2030 hc
     have q2038 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428904960 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2039 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1996 _ q2038
     have q2040 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1928 _ q2039
     have q2041 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1977 _ q2040
     have q2042 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (q2007 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999294958755505499969396330249623896489637969920
       (log 1) + q1855 + q1857)) _ q2041
     have q2043 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999294958755505499969396330249623896489637969920 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999283164568668020242252689685730311403428904960
       (log 1)
     have q2044 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1855 _ q2043
     have q2045 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1857 _ q2044
     have q2046 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2007 _ q2045
     have q2047 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1977 + (q1928 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q1996))) _ q2046
     have q2048 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2042 q2047 q1403
     let q2049 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999949999999999999999999999999999999999999999999999999999999998578123324173520211649019935354207893066874880 (log 1) + q1855 + q1857
     let q2050 := q2007 + q2049
     have q2051 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2050 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 _ _ q1977 q247
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 q1251 _ q1928 q247 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 q1215 q1996 _ q247 q1983)))
     let q2052 := q1928 + q1251
     have q2053 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2052 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 q1937 _ q1976 q257
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1864 _ _ q257
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q257)))
     have q2054 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2050 _ q2053
     have q2055 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2051 q2054 q570
     have q2056 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2048 q2055
     have q2058 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35382560512439181430921691680755258627194880 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q2059 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2058
     have q2060 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2006 _ q2059
     have q2061 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2049 _ q2060
     let q2062 := q1977 + q2052
     have q2063 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2062 _ q2061
     let q2064 := q2006 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q2049
     have q2065 := OAI.NumberTheory.HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480 6 (q2064 + q2062) (q2050 + q2062) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q2063
     have q2066 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q2065 q2054
     have q2067 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2052 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480 q1976 _ q1937 q256
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5897093418739863571820281946792543104532480 q1274 _ _ q256
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q256)))
     have q2068 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2064 _ q2067
     have q2069 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2066 q2068 q1391
     let q2070 := OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log C) + OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064960 q256
     have q2071 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q2070 + q1937) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453247999998267 q1869 q1928 q1251 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453247999998267 _ _ q1868 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453247999998267 589709341873986357182028194679254310453247999998267 _)))
     have q2072 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2064 _ q2071
     let q2073 := q1869 + q1251
     have q2074 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2073 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453247999998267 q1937 _ q2070 q1866
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453247999998267 _ _ q1864 q1866 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453247999998267 q1866)))
     have q2075 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2064 _ q2074
     have q2076 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q1865
     let q2078 : ℝ := Nat.cast u.Y
     have q2081 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2078
     have q2082 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q1865 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q2081
     have q2083 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q1865
     have q2084 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q2083
     have q2085 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2078) _ q2084
     have q2093 := fun (q2077 : q2078 ≤ q1865) (q2079 : rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q2078) =>
       have q2086 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2082 q2085 q2077 :); have q2088 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q2082 q2079 :); have q2091 := (fun (q2080 : q1865 < rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q2087 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2085
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q2080 :);
       have q2089 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2087 q2088 :); have q2090 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2086 q2089 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q2090 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q2091 :)
     have q2094 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2078
     have q2095 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
     have q2096 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have q2097 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
     have q2098 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q2099 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
     have q2100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q2098 q2099
     have q2101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q2102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q2103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2101 q2102
     have q2104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2100 q2103
     have q2105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2097 q2104
     have q2106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q2105
     have q2107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
     have q2108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2106 q2107
     have q2109 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q446 q2108
     have q2110 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q2111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2109 q2110
     have q2112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2096 q2111
     have q2113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q2095 q2112
     have q2114 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q454 q2113
     have q2115 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q2094 q2114
     have q2116 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q2115 (ParamV.y_small u)
     have q2117 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2093 q2116 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q2078 _ q2078 q453 q2094) (@ParamV.y_big u))
     have q2118 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q2076 (@exp_pos _) q2117
     have q2119 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2072 q2075 q2118
     have q2120 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2069 q2119
     let q2121 := q1864 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267 q1866
     have q2122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 q256
     have q2123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3466 (log C)) _ q2122
     have q2124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2121 _ q2123
     have q2125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2073 _ q2124
     let q2126 := q1897 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 754827957598702537192996089189445517380157440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q2049
     have q2127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2126 _ q2125
     have q2128 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 5897093418739863571820281946792543104532480 1
     have q2129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1140 _ q2128
     have q2130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 754827957598702537192996089189445517380157440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q2129
     have q2131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2049 _ q2130
     let q2132 := q2070 + q2121 + q2073
     have q2133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2132 _ q2131
     have q2134 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q2127 q2133
     have q2135 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 754827957598702537192996089189445517380157440 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q2136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2135
     have q2137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2006 _ q2136
     have q2138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2049 _ q2137
     have q2139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2132 _ q2138
     let q2140 := q2064 + q2132
     have q2141 := OAI.NumberTheory.HeckeWeil.Money.payScale 5897093418739863571820281946792543104532480 128 q2140 (q2006 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 754827957598702537192996089189445517380157440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q2049 + q2132) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q2139
     have q2142 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q2141
     have q2143 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q2134 q2142
     let q2144 := q1976 + q2121
     let q2145 := q2144 + q2073
     have q2146 := OAI.NumberTheory.HeckeWeil.Money.payScale 17330 340282366920938463463374607431768211456 (q2126 + q2145) q2140 q1107 q2143
     have q2147 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 537230 17330 q58
     have q2148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532479999982670000000000000000000000000000000000000000000000000000000005897093418739863571820281946792543104532480 1) _ q2147
     have q2149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 754827957598702537192996089189445517380157440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q2148
     have q2150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2049 _ q2149
     have q2151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2145 _ q2150
     have q2152 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2146 q2151 q1365
     let q2153 := q1875 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 754827957598702537192996089189445517380157440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2154 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440
       (log 1)
     have q2155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1855 _ q2154
     have q2156 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1857 _ q2155
     have q2157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2153 _ q2156
     have q2158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2145 _ q2157
     have q2159 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 754827957598702537192996089189445517380157440 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q2160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999998267
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q2159
     have q2161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1875 _ q2160
     have q2162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1858 _ q2161
     have q2163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2145 _ q2162
     have q2164 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 1 (q2153 + q1858 + q2145)
       (q1876 + q2145) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q2163
     have q2165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999974999999999999999999999999999999999999999999999999999999999289061662086760105824509967677103946533437440 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q2166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1215 _ q2165
     have q2167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1869 _ q2166
     have q2168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q2144 _ q2167
     have q2169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1876 _ q2168
     have q2170 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q2164 q2169
     have q2171 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2158 q2170 q1337
     have q2172 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 (log C)
     have q2173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1274 _ q2172
     have q2174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q2121 _ q2173
     have q2175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1871 _ q2174
     have q2176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1876 _ q2175
     have q2177 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1871 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q2121 _ q1863 q1866 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ q1864 q1866
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453247999998267 1733 q1866)))
     have q2178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1876 _ q2177
     have q2179 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos hc
     have q2187 := fun (q2180 : q2078 ≤ q1865) (q2181 : C ≤ q2078) => have q2185 := (fun (q2182 : q1865 < C) => have q2183 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q1865 C
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q1865 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q1865 q2083)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ C
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 C)) q2182) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ C q2078 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ C (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 C))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2078 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2078 q2081)) q2181) :); have q2184 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q2078 q1865 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2078 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2078 q2081))
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q1865 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q1865 q2083)) q2180) q2183 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q2184 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q2185 :)
     have q2188 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2187 q2116 hc'
     have q2189 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right C) _ _ _ q2076 q2179 q2188
     have q2190 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q2176 q2178 q2189
     have q2191 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q2171 q2190
     have q2192 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q2152 q2191
     have q2193 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q2120 q2192
     have q2196 := fun (q1854 : (¬C * q8 ≤ ParamV.P u ^ 320 :)) => have q1970 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q1969 q1854 :); have q1971 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1970 :);
       have q1972 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1959 q1971 :); have q1973 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1972 :); have q1974 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1973 :);
       have q1975 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1949 q1958 q1974 :); have q1989 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1975 q1988 :);
       have q1990 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1947 q1989 :); have q1991 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1923 q1990 :);
       have q2032 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2029 q1972 q2031 :); have q2033 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q2021 q2032 q33 :);
       have q2034 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 320 q2033 :); have q2035 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q2034 q1971 :);
       have q2036 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q2010 q2013 q2035 :); have q2037 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q2009 q2036 :);
       have q2057 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q2037 q2056 :); have q2194 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q2057 q2193 :); have q2195 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1991 q2194 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q2195 :)
     exact LE.le.trans q1853 (Classical.byContradiction q2196))

lemma Majority.mark (maj : Majority d K u f x)
    (rep : Report d K u C R f) (hx : x ∈ zeros f)
    (P : X → Prop) {m : ℕ} {r : ℝ}
    (hP : X.e * m^X.g ≤ {y ∈ zeros f | P y}.ncard)
    (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ)^X.g ≤ (m : ℝ)^X.g) :
    r * ((X.auto d).orbit K x).ncard ≤ {y ∈ (X.auto d).orbit K x | P y}.ncard := by
  let A := (X.auto d).orbit K x
  let B := {y ∈ zeros f | P y}
  have sub : B ⊆ zeros f := fun _ hy => hy.1
  have eq : {y ∈ A | P y} = A ∩ B := Set.ext fun y =>
    ⟨fun h => ⟨h.1, rep.orbit hx h.1, h.2⟩, fun h => ⟨h.1,h.2.2⟩⟩
  rw [eq]
  refine fraction_inter rep.finite (rep.orbit hx) sub hr maj ?_
  refine le_trans ?_ (Nat.cast_le.mpr hP)
  rw [rep.card, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end SAV.Approx
