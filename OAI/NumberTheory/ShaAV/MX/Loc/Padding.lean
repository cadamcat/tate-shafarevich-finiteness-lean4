-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Padding

/-!
## Coordinatewise padding

We need partitions on a torus such that most samples (including
repetitions) have a small buffer zone inside their label. Apply the
two-dimensional result `SF.Jets.padding` separately to each circle
coordinate, with exceptional fractions summable over coordinates.

Here labels are chosen on a set of sites `S` with a given address `pos`
into the torus. The result simultaneous for two samples will be used
to partition the source and target indices of an evaluation matrix.
-/

@[expose] public section

noncomputable section
namespace SAV.MX.Loc
open Finset OAI.NumberTheory.RankCircuits.EC Classical

/-- Buffer distance for torus labels. -/
def gap (n : ℕ) (ε R : ℝ) := ε * R / (10^8 * (n+1))

private def embed (x : UnitAddCircle) : Grid 0 :=
  ⟨(x, 0), mem_grid.mpr (zero_smul _ _)⟩

private lemma dist_embed (x y : UnitAddCircle) :
    dist (embed x).val (embed y).val = dist x y := by
  change max (dist x y) (dist (0:UnitAddCircle) 0) = _
  simp

variable {ι S : Type*} [Fintype ι] {n : ℕ} {ε R : ℝ}

/-- A buffered label at a single site. -/
def Padded (pos : S → Fin n → UnitAddCircle) (r : ℝ) (label : S → S) (s : S) : Prop :=
  ∀ t, dist (pos s) (pos t) ≤ r → label s = label t

set_option maxHeartbeats 4000000 in
private lemma padding_aux [Nonempty S] (pos : S → Fin n → UnitAddCircle)
    (p : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) (hR' : R ≤ 1) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (#bad : ℝ) ≤ ε / 8 * Fintype.card ι ∧
      ∀ i ∉ bad, Padded pos (gap n ε R) label (p i) := by
  let δ : ℝ := ε / (8 * (n+1))
  choose code B hnear hcard hbuf using fun k : Fin n =>
    OAI.NumberTheory.ShaFiniteness.Jets.padding (ε := δ) (R := R / 2) (fun i => embed (pos (p i) k))
      (by (set_option backward.isDefEq.respectTransparency false in
           let q2 : ℝ := Nat.cast n + 1
           have q3 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 7 0 q2
           have q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n)
           have q5 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q4
           have q6 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q5 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
           have q7 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q3 q6
           let q9 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q2)⁻¹
           have q14 := fun (q8 : q9 ≤ 0) => have q12 := (fun (q10 : 0 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q2) => OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos _ q9
             (@OAI.NumberTheory.HeckeWeil.Money.DB.invSame _) q10) q8 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q12 :)
           have q22 := fun (q15 : q9 * ε ≤ 0) (q16 : 0 < ε) => have q20 := (fun (q17 : 0 < q9) => have q18 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q17 q16 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q18 q15 :) :);
             (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q20 :)
           have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
           have q24 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv ε (8 * q2)
           have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
           have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q25 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
           have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q26
           have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ε) q27
           have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε q9
           have q30 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q28 q29
           have q31 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q24 q30
           have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q31
           have q38 := fun (q1 : ¬0 < δ) => have q33 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q32 q1 :); have q34 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q33 :);
             have q35 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q22 q34 he :); have q36 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q14 q35 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q7 q36 :)
           exact byContradiction q38)) (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : ℝ := Nat.cast n + 1
                                            let q3 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q2)
                                            let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q3
                                            let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log 1) + q4)
                                            let q6 := Real.log q2
                                            let q7 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q2)⁻¹
                                            let q8 := Real.log (q7 * ε)
                                            let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q8 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log ε)
                                            let q10 := Real.log q7
                                            have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q10
                                            have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q11
                                            have q13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q6) _ q12
                                            have q14 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q13
                                            let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q6 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + q9)
                                            have q16 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q3
                                            have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log 1)) _ q16
                                            have q18 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q17
                                            have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q18
                                            have q20 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q19
                                            have q21 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q14 q20 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q10 _ (@Real.log_inv _))
                                            have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 20000 (Real.log 1)
                                            have q23 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q3) _ q22
                                            have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q23
                                            have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q24
                                            have q26 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
                                            have q27 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 20000 _) q25 q26
                                            have q28 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q21 q27
                                            have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 207930000 30000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                            have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1) _ q29
                                            let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q3
                                            have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q31 _ q30
                                            have q33 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q32
                                            let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207930000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q31
                                            have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 3 (q34 + q15) (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q31 + q15) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q33
                                            have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40000 10000 (Real.log 1)
                                            have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q3) _ q36
                                            have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q37
                                            have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q38
                                            have q40 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q35 q39
                                            have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
                                            have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q6) _ q41
                                            have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10 + q9) _ q42
                                            have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q43
                                            have q45 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q40 q44 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
                                            let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q6
                                            have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q8
                                            have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log ε)) _ q47
                                            have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q10) _ q48
                                            have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q49
                                            have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q50
                                            let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q10
                                            have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (Real.log ε)
                                            have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q8) _ q53
                                            have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q54
                                            have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q55
                                            have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q56
                                            have q58 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q34 q10 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q46 q10
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ q10 q11))) q57
                                            have q59 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                            have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv ε (8 * q2)
                                            have q61 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                            have q62 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q61 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
                                            have q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q62
                                            have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ε) q63
                                            have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε q7
                                            have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q64 q65
                                            have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q60 q66
                                            have q68 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ q67 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
                                            have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q6
                                            have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q75
                                            have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q52 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q8 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log ε))) _ q76
                                            have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q77
                                            have q79 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q34 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ q41))) q78
                                            have q80 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 7 0 q2
                                            have q81 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n)
                                            have q82 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q81
                                            have q83 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q82 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                            have q84 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q80 q83
                                            have q85 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q84
                                            have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q79 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q34 _ _ q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q31 _ _ q3
                                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q4 _ q3 q16))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q85)
                                            let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q6
                                            let q91 := q90 + (q52 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q8 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log ε)))
                                            have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 144137076 1
                                            have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 207930000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q92
                                            let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log 1) + q4
                                            have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q93
                                            have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q95
                                            let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207930000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94 + q91
                                            have q98 := OAI.NumberTheory.HeckeWeil.Money.payScale 20796 6931 q97 (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207930000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94 + q91) 1 q96
                                            have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 207930000 207960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                            have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q99
                                            have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q100
                                            have q102 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q101
                                            let q103 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 415890000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94 + q91
                                            have q104 := OAI.NumberTheory.HeckeWeil.Money.payScale 20796 10000 q97 q103 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q102
                                            have q105 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q98 q104 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                            have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 207960000 207930000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                            have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q106
                                            have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q94 _ q107
                                            have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q108
                                            let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94 + q91
                                            have q111 := OAI.NumberTheory.HeckeWeil.Money.payScale 20793 10000 q110 q103 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q109
                                            have q112 := OAI.NumberTheory.HeckeWeil.Money.payScale 20793 6932 q110 (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q94 + q91) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 144137076 _ _ q91 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 144137076 _ _ q94 _
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 144137076 _ _ _ _ q92)))
                                            have q113 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q111 q112 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                            have q114 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q105 q113
                                            have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 10000 (Real.log 1)
                                            have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q4 _ q115
                                            have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 144137076 1 + OAI.NumberTheory.HeckeWeil.Money.scale 207960000 (Real.log
                                              (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q116
                                            have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q117
                                            have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log ε)) _ q47
                                            have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q119
                                            have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q120
                                            have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q121
                                            have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q90 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q9 _ q52 _
                                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ q53)))
                                            have q125 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ he he'
                                            have q126 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q124 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q5 _ _ _ q117) q125
                                            have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Nat.cast n)
                                            have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ q130
                                            have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q131
                                            have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast n) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _
                                              (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
                                            have q134 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q132 q133
                                            have q141 := fun (q127 : q2 = q2) (q128 : @LE.le ℝ _ 0 (Nat.cast n)) => have q135 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q134 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2
                                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q127) :); have q139 := (fun
                                              (q129 : q2 < 1) => have q136 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2))) q133 q129 :); have q137 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ _
                                              (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q130)) q128) q136 :);
                                              have q138 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q135 q137 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q138 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q139 :)
                                            have q142 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q141 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q82
                                            have q143 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _
                                              (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q142
                                            have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q90 + (q52 + q9)) _ q117
                                            have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q75
                                            have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q52 + q9) _ q145
                                            have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q5 _ q146
                                            have q148 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q147 q143
                                            have q149 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q126 q148
                                            have q153 := fun (q1 : ¬δ < 1) => have q69 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q68 q1 :); have q70 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q69 :);
                                              have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q70 :); have q72 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q71 :);
                                              have q73 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q72 :); have q74 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q51 q58 q73 :);
                                              have q87 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q74 q86 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q45 q87 :);
                                              have q89 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q28 q88 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q118 q122
                                              (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q70) :); have q150 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q123 q149 :);
                                              have q151 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q114 q150 :); have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q89 q151 :);
                                              (OAI.NumberTheory.HeckeWeil.Money.crash _ q152 :)
                                            exact byContradiction q153)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                              have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                              have q5 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 R
                                                                              have q9 := fun (q3 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * R ≤ 0) => have q8 := (fun (q4 : 0 < R) =>
                                                                                have q6 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q5 q4 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q6 q3 :) :);
                                                                                (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q8 :)
                                                                              have q10 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv R 2
                                                                              have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                                              have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q11
                                                                              have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                                                              have q14 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13
                                                                              have q15 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R) q14
                                                                              have q16 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm R (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                                              have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16
                                                                              have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q10 q17
                                                                              have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q18
                                                                              have q24 := fun (q1 : ¬0 < R / 2) => have q20 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q19 q1 :);
                                                                                have q21 := (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q20 :); have q22 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q9 q21 :);
                                                                                (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ hR q22 :)
                                                                              exact byContradiction q24)) (by 
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q3 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * R
                                            let q4 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 R + OAI.NumberTheory.HeckeWeil.Money.scale 0 q3)
                                            have q5 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 q4
                                              (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 R + OAI.NumberTheory.HeckeWeil.Money.scale 2 q3)) q3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _
                                              (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 _)))
                                            have q6 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q4
                                              (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 R + OAI.NumberTheory.HeckeWeil.Money.scale 0 q3)) R (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ R
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ R (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 R)))
                                            have q7 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 0 1 R
                                            have q8 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q5 q6 (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q7)
                                            have q9 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _)
                                              (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 _)) OAI.NumberTheory.HeckeWeil.Money.DB.onePos)
                                            have q10 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv R 2
                                            have q11 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                            have q12 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q11
                                            have q13 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                            have q14 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q12 q13
                                            have q15 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R) q14
                                            have q16 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm R (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                            have q17 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q15 q16
                                            have q18 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q10 q17
                                            have q19 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q18 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
                                            have q22 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 R + OAI.NumberTheory.HeckeWeil.Money.scale 0 q3) _
                                              (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 2 1)
                                            have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 R) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q3)
                                            have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q23
                                            have q26 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q3) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 R)
                                            have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q26
                                            have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 R + OAI.NumberTheory.HeckeWeil.Money.scale 2 q3) _
                                              (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
                                            have q29 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q28 hR'
                                            have q32 := fun (q1 : ¬R / 2 ≤ 1) => have q20 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q19 q1 :); have q21 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q20 :);
                                              have q25 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q22 q24 q21 :); have q30 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q25 q29 :);
                                              have q31 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q9 q30 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q31 :)
                                            exact byContradiction q32))
  let addr s k := code k (embed (pos s k))
  let label s := Function.invFun addr (addr s)
  refine ⟨label, univ.biUnion B, ?_, ?_, ?_⟩
  · intro s
    rw [dist_pi_le_iff hR.le]
    intro k
    rw [← dist_embed]
    have heq : addr (label s) = addr s := Function.invFun_eq (by exact ⟨s,rfl⟩)
    have hn a : dist (embed (pos a k)).val (addr a k).val ≤ R / 2 := hnear ..
    have h := hn (label s)
    rw [heq] at h
    exact (dist_triangle_right ..).trans (by linarith [hn s])
  · calc
      _ ≤ ∑ k, (#(B k) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := (sum_le_sum fun k _ => hcard k).trans (by
        (set_option backward.isDefEq.respectTransparency false in
         rename_i qi1 _
         have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
         let q2 : ℝ := Nat.cast (Fintype.card ι)
         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         have q4 := @sum_const (Fin n) ℝ univ Real.instAddCommMonoid (δ / 2 * q2)
         have q5 := @congrArg _ Prop _ _ (fun _a => _a ≤ ε / 8 * q2) q4
         have q6 := @congrArg _ Prop _ _ (fun _a => _a • (δ / 2 * q2) ≤ ε / 8 * q2) (@card_univ (Fin n) (Fin.fintype n))
         have q7 := @congrArg _ Prop _ _ (fun _a => _a • (δ / 2 * q2) ≤ ε / 8 * q2) (Fintype.card_fin n)
         have q8 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring n (δ / 2 * q2)
         have q9 := @congrArg _ Prop _ _ (fun _a => _a ≤ ε / 8 * q2) q8
         let q11 : ℝ := Nat.cast n + 1
         let q12 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q11)⁻¹
         let q13 := ε * Nat.cast n
         let q14 := q12 * q13
         let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q14)
         let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (Nat.cast n)) + q15
         let q17 := q2 * q14
         let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q17)
         let q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1 * q17
         let q20 := Real.log q19
         let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q20
         let q22 := q16 + (q18 + (q21 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))))
         let q23 := Real.log q11
         let q24 := Real.log q12
         have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q13)) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)
         have q26 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q23) _ q25
         have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q26
         let q28 := q2 * ε
         let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q28) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q2)
         let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + q29
         let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7 * q28))
         let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log ε) + q31
         let q33 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q11)
         let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q33
         let q35 := q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)) + q34)
         let q36 := q30 + q35
         have q37 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q27
         have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33)
         have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q38
         have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ q39
         let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q13)
         have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q23 + q41 + q22) _ q40
         have q43 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q42
         have q44 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q43 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q24 _ (@Real.log_inv _))
         let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q33
         let q46 := q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)) + q45)
         have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log 1)
         have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q47
         have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q48
         have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q49
         let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q23 + q41
         let q52 := q51 + q22
         have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q52 _ q50
         have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
         have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q23) _ q54
         have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q55
         have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q56
         have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q30 + q46) _ q57
         have q59 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q58
         have q60 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q53 q59
         let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log 1) + q29
         have q62 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7))
         have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q62
         have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q63
         have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q64
         have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q52 _ q65
         have q67 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q60 q66 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 7))
         have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))
         have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q68
         have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q69
         have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q70
         have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q71
         let q73 := q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)) + q45)
         have q74 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q61 + q73) _ q72
         have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q75
         have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q76
         have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q73 _ q77
         let q79 := q16 + (q18 + (q21 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))))
         let q80 := q51 + q79
         have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q78
         have q82 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q81
         have q83 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q61 q30 q73 _ q49)) q82
         have q84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q83 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1))
         have q85 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q67 q84
         have q86 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q44 q85
         let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + q29
         let q88 := q87 + q73
         have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q23) _ q54
         have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q89
         have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q90
         have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q91
         have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q23)
         have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q93
         have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q94
         have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q95
         have q97 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q96
         let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
         let q99 := q98 + q41
         have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q99 + q79) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q73 _ q87 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q32 q33
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q45 q34 _ q33 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q33))))
         have q101 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 7 0 q11
         have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n)
         have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q102
         have q104 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q103 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
         have q105 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q101 q104
         have q106 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q105
         have q107 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q97 q100 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q106)
         have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20)
         have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q108
         have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q109
         have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q110
         let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)) + q34
         let q113 := q32 + q112
         let q114 := q87 + q113
         have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q114 _ q111
         have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20) _ q68
         have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q116
         have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q117
         have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q118
         have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q114 _ q119
         have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q17)
         have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1))) _ q121
         have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q122
         have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ q123
         have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q114 _ q124
         have q126 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q120 q125
         have q127 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 7 q28
         have q128 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
         have q129 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q128 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ he)
         have q130 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q127 q129
         have q131 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv ε (8 * q11)
         have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
         have q133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11
         have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q132 q133
         have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q134
         have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ε) q135
         have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε q12
         have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q136 q137
         have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q131 q138
         have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
         have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q140
         have q142 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
         have q143 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q141 q142
         have q144 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q139 q143
         have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q144 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)
         have q146 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q145
         have q147 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q146 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
         have q148 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q147 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q2)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q2)))
         have q149 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q102 q148
         have q150 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
         have q151 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q150 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q2 _ _)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q2 q2 _ q14 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q12 ε _)))
         have q152 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ _) q151
         have q153 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) q152
         have q154 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q149 q153
         have q155 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv ε 8
         have q156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q132
         have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 7 0
         have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q156 q157
         have q159 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ε) q158
         have q160 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)
         have q161 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q159 q160
         have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q155 q161
         have q163 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q162 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
         have q164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q163 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ ε q2)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q28 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε q2)))
         have q165 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q154 q164
         have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q2)
         have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q28)) _ q172
         have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q173
         have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q174
         let q176 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q20 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)))
         let q177 := q16 + q176
         have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q99 + q177) _ q175
         have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q16 _ q176 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q15 _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
         let q180 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 1
           (Real.log q28) + OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log q2))
         let q181 := q180 + q113
         have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q181 _ q179
         have q183 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q178 q182
         have q186 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1 q17
         have q191 := fun (q184 : 0 < q19) => have q189 := (fun (q185 : q17 ≤ 0) => have q187 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q186 q185 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q187 q184 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q189 :)
         have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q13)
         have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q24) _ q199
         have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q98 _ q200
         have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q201
         have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q181 _ q202
         have q204 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q181 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q99 _ q177 q24
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q41 _ q98 q24 q25))) q203
         have q212 := fun (q205 : 0 < q17) (q206 : 0 ≤ q2) => have q210 := (fun (q207 : q14 ≤ 0) => have q208 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q206 q207 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q208 q205 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q210 :)
         have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q180 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q32 _ q112 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q31 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
         let q218 := q98 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q24 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q13))
         have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q218 + q177) _ q217
         have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q218 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q16 _ q176 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q15 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
         have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q180 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log ε) + q31 + q112)) _ q220
         have q222 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 q221
         have q230 := fun (q223 : 0 < q14) (q224 : 0 ≤ q12) => have q228 := (fun (q225 : q13 ≤ 0) => have q226 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q224 q225 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q226 q223 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q228 :)
         have q231 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (@OAI.NumberTheory.HeckeWeil.Money.DB.invSame _) (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q11 _ q101 (@OAI.NumberTheory.HeckeWeil.Money.DB.addNN _ _ q103
           (@OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos)))
         have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q28)
         have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q2)) _ q236
         have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log 1)) _ q237
         have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q113 _ q238
         let q240 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (Nat.cast n)) + q15
         let q241 := q218 + (q240 + q176)
         have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q239
         have q250 := fun (q243 : 0 < q17) (q244 : 0 ≤ q14) => have q248 := (fun (q245 : q2 ≤ 0) => have q246 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q245 q244 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q246 q243 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q248 :)
         have q251 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ (OAI.NumberTheory.HeckeWeil.Money.relax _ _ he) q103
         have q252 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q231 q251
         have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q112 q32 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q34 _ q62))
         have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q259
         have q261 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q260 q242
         have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7 * q28))
         have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log ε)) _ q262
         have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 7)) + q34) _ q263
         have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q264
         have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q241 _ q265
         have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q218 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q176 _ q240 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q18 q20
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q21 _ q20 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q20))))
         let q269 := q87 + q35
         have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q268
         have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log (Nat.cast n))
         have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q15 _ q272
         have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q18 + (q21 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)))) _ q273
         have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q218 _ q274
         have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q269 _ q275
         have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q218 _ q22 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q98 _ _ q23
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q23 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q23))))
         have q278 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q269 q36 _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q87 q30 q35 _ q77))) q277
         have q279 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast n)
         have q280 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q11
         have q281 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q280 1
         have q289 := fun (q282 : 0 < q13) (q283 : 0 ≤ ε) => have q287 := (fun (q284 : @LE.le ℝ _ (Nat.cast n) 0) => have q285 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q283 q284 :);
           (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q285 q282 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q287 :)
         let q296 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q11
         have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 (Nat.cast n)
         have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20794 1) _ q297
         have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q296 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q298
         have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20794 2 1
         have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Nat.cast n)) _ q300
         have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q296 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q301
         have q303 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q299 q302
         let q305 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         let q306 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast n) + q305
         have q307 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 6931 q306 (OAI.NumberTheory.HeckeWeil.Money.scale 20794 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast n) + q305) 1
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20793 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20793 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 20793 _)))
         have q308 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 10000 q306 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0
           (Nat.cast n) + (OAI.NumberTheory.HeckeWeil.Money.scale 4 q11 + OAI.NumberTheory.HeckeWeil.Money.scale 60000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (Real.log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 30000 q305 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30000 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30000 30000 _)))
         have q311 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 6932 q306 (OAI.NumberTheory.HeckeWeil.Money.scale 20797 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Nat.cast n) + q305) 1
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20796 _ _ q305 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 20796 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 20796 _)))
         have q314 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 20796 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast n) + (q296 + OAI.NumberTheory.HeckeWeil.Money.scale 30000 (Real.log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) (OAI.NumberTheory.HeckeWeil.Money.scale 20796 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast n) + q305) q11 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q305 _ q11
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q296 _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11)))
         have q321 := fun (q291 : q11 = q11) (q292 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
           (q293 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q294 : @LE.le ℝ _ 1 (Nat.cast n)) =>
           have q304 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q296 _ _ q11
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q11))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q291) :); have q309 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q307 q308 q292 :);
           have q310 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q304 q309 :); have q312 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q308 q311 q293 :); have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q305 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20796 1 _))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q305 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q294 :); have q319 := (fun (q295 : q296 < Nat.cast n) =>
           have q315 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q314 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q295 :); have q316 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q313 q315 :); have q317 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q312 q316 :);
           have q318 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q310 q317 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q318 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q319 :)
         have q322 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q102
         have q331 := fun (q10 : ¬Nat.cast n * (δ / 2 * q2) ≤ ε / 8 * q2) => have q166 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q165 q10 :); have q167 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q166 :);
           have q168 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q130 q167 :); have q169 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q168 :); have q170 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q169 :);
           have q171 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q115 q126 q170 :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q191 q168 :); have q193 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q192 :);
           have q194 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q193 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q125 q183 q194 :); have q196 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q171 q195 :);
           have q197 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q107 q196 :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q86 q197 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q212 q192 q128 :);
           have q214 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q213 :); have q215 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q214 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q204 q215 :);
           have q232 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q230 q213 q231 :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q232 :); have q234 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q233 :);
           have q235 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q222 q234 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q250 q192 q252 :);
           have q254 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q253 he :); have q255 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q254 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q114 q181 _ _ q175) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q181 _ _ _ q217)) q242
           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q255) :); have q257 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q235 q256 :); have q258 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q216 q257 :);
           have q267 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q261 q266 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ q28
           (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q28 _ q127 q254))) :); have q271 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q266 q270 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ q19
           (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q28 _ q127 q254) q167) :); have q290 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q289 q232 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ he) :);
           have q323 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q322 q290 :);
           have q324 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q321 q133 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q323 :);
           have q325 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q279 _ q296 _ q281 q290 q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q276 q278 q325 :);
           have q327 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q271 q326 :); have q328 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q267 q327 :); have q329 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q258 q328 :);
           have q330 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q198 q329 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q330 :)
         have q332 := Eq.mpr (id q7) (Eq.mpr (id q9) (byContradiction q331))
         exact Eq.mpr (id q5) (Eq.mpr (id q6) q332)))
  · intro i hi t hd
    apply congrArg (Function.invFun addr)
    funext k
    have hi' : i ∉ B k := fun h => hi (mem_biUnion.mpr ⟨k, mem_univ _, h⟩)
    apply hbuf k i hi'
    rw [dist_embed]
    exact (dist_le_pi_dist ..).trans (hd.trans (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 : ℝ := Nat.cast n + 1
                                                    let q4 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q3)
                                                    have q5 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q4
                                                    have q6 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q5
                                                    have q7 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q6
                                                    have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q7
                                                    let q9 := (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0 * q3)⁻¹
                                                    let q10 := Real.log q9
                                                    let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q10
                                                    let q12 := q9 * (R * ε)
                                                    let q13 := Real.log q12
                                                    let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q13
                                                    let q15 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999 * q12)
                                                    let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q15
                                                    let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (R * ε)) + (q14 + q16)
                                                    let q18 := q11 + q17
                                                    have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q8
                                                    let q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0 * q3
                                                    let q21 := Real.log q20
                                                    let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q21
                                                    let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999)) + q22
                                                    let q24 := q20⁻¹
                                                    let q25 := Real.log q24
                                                    let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q25
                                                    let q27 := Real.log (q24 * (R * ε))
                                                    let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q27
                                                    let q29 := q23 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0)) + (q26 + q28)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q19
                                                    have q31 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q30
                                                    let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q4
                                                    let q33 := q32 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
                                                    let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1) + q33)
                                                    have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q11 _ q17 q10
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q10 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q10)))
                                                    have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q35
                                                    have q37 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q36 (@OAI.NumberTheory.HeckeWeil.Money.flipEq q10 _ (@Real.log_inv _))
                                                    have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q26 q28 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q25))
                                                    have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q38
                                                    have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q39
                                                    let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q10 + q17
                                                    let q42 := q34 + q41
                                                    have q43 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q40
                                                    let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25 + q28
                                                    let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0)) + q44
                                                    have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q21
                                                    have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999))) _ q46
                                                    have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q47
                                                    have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q48
                                                    have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q49
                                                    have q51 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q50
                                                    have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q43 q51 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q25 _ (@Real.log_inv q20))
                                                    have q53 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q37 q52
                                                    have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log 1)
                                                    have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q54
                                                    have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q55
                                                    have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q56
                                                    let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
                                                    let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999)) + q58 + q45
                                                    have q60 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))) _ q57
                                                    have q61 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ Real.log_one
                                                    have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q60 (@OAI.NumberTheory.HeckeWeil.Money.payZero 40960000 _) q61
                                                    have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log 1)
                                                    have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q33 _ q63
                                                    have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q64
                                                    have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q65
                                                    have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))) _ q66
                                                    have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0))
                                                    have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0))) _ q68
                                                    have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))) _ q69
                                                    have q71 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q70
                                                    have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log 1) + q33) + q41) _ q71
                                                    have q73 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q72
                                                    have q74 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q67 q73
                                                    have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999))
                                                    have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q58 _ q75
                                                    have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q76
                                                    have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q77
                                                    let q79 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log 1) + q33
                                                    let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q79 + q41
                                                    have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q78
                                                    have q82 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q74 q81 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.ratLog 0 1999999))
                                                    have q83 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q82
                                                    have q84 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q53 q83
                                                    have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750748200000 327680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q85
                                                    have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q86
                                                    have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q87
                                                    let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999)) + q58
                                                    let q90 := q89 + q45
                                                    let q91 := q90 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    have q92 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ q88
                                                    let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 750748200000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q79 + q41
                                                    have q94 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 8 (q93 + q91) (q80 + q91) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q92
                                                    have q95 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0))
                                                    have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0))) _ q95
                                                    have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))) _ q96
                                                    have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q97
                                                    have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q98
                                                    have q100 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q94 q99
                                                    have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q45 _ q89 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q44 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                    have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q101
                                                    have q103 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q102 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 99999999 1 8 390624 rfl))
                                                    let q104 := q89 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0)) + q44)
                                                    have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0))
                                                    have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))) _ q105
                                                    have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0))) _ q106
                                                    have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q107
                                                    have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q108
                                                    have q110 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q93 + (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))))
                                                      (q93 + (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))))) (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) q109
                                                    have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
                                                    have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))) _ q111
                                                    have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0))) _ q112
                                                    have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0))) _ q113
                                                    have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q114
                                                    have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q115
                                                    have q117 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q110 q116
                                                    have q118 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q117 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q93 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q96))) (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 390624 15624 1 24 rfl))
                                                    have q119 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q103 q118
                                                    let q120 := q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                                                      (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    let q121 := q93 + q120
                                                    have q122 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 1 (q93 + (q104 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))))) q121
                                                      (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q93 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q106)))
                                                    have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))
                                                    have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q123
                                                    have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0))) _ q124
                                                    have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0))) _ q125
                                                    have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q126
                                                    have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q93 _ q127
                                                    have q129 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q122 q128
                                                    have q130 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q93 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q104 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ _ _ q69))) q129 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 1999999 15624 1 127 rfl))
                                                    have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 750748200000 286720000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q131
                                                    have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q132
                                                    have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q133
                                                    have q135 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q134
                                                    have q136 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 7 q121 (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751034920000
                                                      (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q79 + q41 + q120) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q135
                                                    have q137 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q120 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q41 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q79 _ _ _ q64)))
                                                    have q138 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q137 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 127 1 7 0 rfl))
                                                    have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))
                                                    have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q139
                                                    have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log 1)) _ q140
                                                    have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751034920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q141
                                                    have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q142
                                                    have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q143
                                                    have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 751034920000 122880000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q145
                                                    let q147 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log 1) + (q32 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)))
                                                    have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q146
                                                    have q149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q148
                                                    have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q149
                                                    have q151 := OAI.NumberTheory.HeckeWeil.Money.payScale 40960000 3 (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751034920000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q41 + q120) (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000
                                                      (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q147 + q41 + q120) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q150
                                                    have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q32 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q54
                                                    have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q152
                                                    have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q153
                                                    have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q154
                                                    have q156 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q151 q155
                                                    have q157 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q156 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl))
                                                    have q158 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q138 q157
                                                    have q159 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q130 q158
                                                    have q160 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q119 q159
                                                    have q161 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q84 q160
                                                    have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0))) _ q5
                                                    have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q162
                                                    have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q163
                                                    have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q164
                                                    have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q165
                                                    have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q4) _ q139
                                                    have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q167
                                                    have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q168
                                                    have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q169
                                                    have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q170
                                                    let q172 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 q4 + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 7 0)))
                                                    let q173 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172
                                                    have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log q3)
                                                    have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q10) _ q174
                                                    have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q175
                                                    have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q176
                                                    have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q120 _ q177
                                                    have q179 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q171 q178
                                                    have q180 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 7 0 q3
                                                    have q181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast n)
                                                    have q182 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q181
                                                    have q183 := OAI.NumberTheory.HeckeWeil.Money.DB.addNP _ _ q182 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
                                                    have q184 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q180 q183
                                                    have q185 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q184
                                                    have q186 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q185
                                                    have q187 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q179 q186
                                                    have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q45 _ q89 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ _ q44 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 _)))
                                                    let q189 := q173 + q41
                                                    have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q188
                                                    have q191 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q190 q178
                                                    have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q89 _ q45 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q58 q22 _ q21 q46))
                                                    have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q192
                                                    have q194 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99999999 0 q3
                                                    have q195 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q194 q183
                                                    have q196 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q195
                                                    have q197 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q191 q193 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q196)
                                                    have q198 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q187 q197
                                                    have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q10
                                                    have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log q3)) _ q199
                                                    have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (R * ε)) + (q14 + q16)) _ q200
                                                    have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q201
                                                    let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 81920000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1999999)) + q22
                                                    let q204 := q203 + q45 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ q202
                                                    have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 (Real.log (R * ε))
                                                    have q207 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q14 + q16) _ q206
                                                    have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log q3) + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q10) _ q207
                                                    have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q208
                                                    have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ q209
                                                    have q211 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q210
                                                    have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (R * ε))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q14 _ q16 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q13))
                                                    have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q212
                                                    have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q213
                                                    have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q204 _ q214
                                                    have q216 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ hR he
                                                    have q217 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos _ q9 (@OAI.NumberTheory.HeckeWeil.Money.DB.invSame _) q184) q216
                                                    have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q217
                                                    have q219 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q211 q215 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q218)
                                                    have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q27
                                                    have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q25) _ q220
                                                    have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0))) _ q221
                                                    have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q222
                                                    have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q223
                                                    let q225 := q173 + (q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (R * ε)) + (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q13 + q16)))
                                                    have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ q224
                                                    have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 40960000 q25
                                                    have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q27) _ q227
                                                    have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0))) _ q228
                                                    have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q229
                                                    have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q230
                                                    have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ q231
                                                    let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99999999 0)) + (q26 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q27)
                                                    let q234 := q203 + q233 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q13 + q16) _ q206
                                                    have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q235
                                                    have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q236
                                                    have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q237
                                                    have q239 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 q238
                                                    have q240 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q20) q195
                                                    have q241 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q240 q216
                                                    have q242 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q241
                                                    have q243 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q242
                                                    have q244 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q226 q239 q243
                                                    have q245 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q219 q244
                                                    have q246 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q198 q245
                                                    have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q75
                                                    have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q247
                                                    have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _ q248
                                                    have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q173 + q18) _ q249
                                                    have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (R * ε))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 q14 _ q16 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q13))
                                                    have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q251
                                                    have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q252
                                                    have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ q253
                                                    have q255 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q250 q254
                                                    have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (R * ε))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q16 _ q14 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 40960000 40960000 q15))
                                                    have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q11 _ q256
                                                    have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q173 _ q257
                                                    let q259 := q23 + q233
                                                    let q260 := q259 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000
                                                      (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0)))))
                                                    have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q258
                                                    have q262 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q12 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1999999 q12) q217)
                                                    have q263 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q255 q261 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q262)
                                                    let q264 := q11 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (R * ε)) + (q14 + OAI.NumberTheory.HeckeWeil.Money.scale 81920000 q15))
                                                    have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 520286798668 1
                                                    have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q265
                                                    have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q266
                                                    have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q267
                                                    have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q268
                                                    let q270 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751157800000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172 + q264 + q260
                                                    have q271 := OAI.NumberTheory.HeckeWeil.Money.payScale 75066628 6931 q270 (q173 + q264 + q260) 1 q269
                                                    have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 751157800000 750666280000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q272
                                                    have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q273
                                                    have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q274
                                                    have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q275
                                                    let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1501824080000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172 + q264 + q260
                                                    have q278 := OAI.NumberTheory.HeckeWeil.Money.payScale 75066628 10000 q270 q277 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q276
                                                    have q279 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q271 q278 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
                                                    have q280 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q263 q279
                                                    have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 751266090000 750557990000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q281
                                                    have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q282
                                                    have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q283
                                                    have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q284
                                                    let q286 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751266090000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172 + q264 + q260
                                                    have q287 := OAI.NumberTheory.HeckeWeil.Money.payScale 75055799 10000 q286 q277 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q285
                                                    have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 751266090000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q265
                                                    have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q288
                                                    have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q289
                                                    have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q290
                                                    let q292 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751266090000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172 + q264 + q260
                                                    have q293 := OAI.NumberTheory.HeckeWeil.Money.payScale 75055799 6932 q286 q292 1 q291
                                                    have q294 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q287 q293 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                                    have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 751075880000 190210000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                                    have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1) _ q295
                                                    have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q172 _ q296
                                                    have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q264 _ q297
                                                    have q299 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q298
                                                    let q300 := OAI.NumberTheory.HeckeWeil.Money.scale 520286798668 1 + OAI.NumberTheory.HeckeWeil.Money.scale 751075880000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q172
                                                    let q301 := q300 + q264
                                                    let q302 := q301 + q260
                                                    have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 19021 q302 q292 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q299
                                                    have q304 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 4096 q302 (q301 + (q259 + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))))) (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q260 _ q301 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ q259 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ _ q113)))
                                                    have q305 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
                                                    have q306 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q304 q305
                                                    have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1999999 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 390624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 15624 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log
                                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 40960000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 127 0))))) _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q233 _ q23 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ _ _ q27
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 _ q28 q26 q27 q220)))
                                                    have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q300 + q18) _ q307
                                                    have q309 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε R
                                                    have q310 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                    have q311 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                                    have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                                    have q313 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                                    have q314 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q312 q313
                                                    have q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                                    have q316 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                                    have q317 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q315 q316
                                                    have q318 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q314 q317
                                                    have q319 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q311 q318
                                                    have q320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q319 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
                                                    have q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q320
                                                    have q322 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q309 q321
                                                    have q323 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (R * ε) q24
                                                    have q324 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q322 q323
                                                    have q325 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q324
                                                    have q326 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                    have q327 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv ε (8 * q3)
                                                    have q328 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm ε q9
                                                    have q329 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ ε ε _ q9 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr ε)
                                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q3 q3 q313 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)))) q328
                                                    have q330 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q327 q329
                                                    have q331 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv R 2
                                                    have q332 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
                                                    have q333 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q332
                                                    have q334 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 1 0
                                                    have q335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q333 q334
                                                    have q336 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr R) q335
                                                    have q337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm R (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                    have q338 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q336 q337
                                                    have q339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q331 q338
                                                    have q340 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q330 q339
                                                    have q341 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1)
                                                    have q342 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm R _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q12
                                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q9 ε R) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q9 q9 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q9) q309))
                                                    have q343 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q341 q342
                                                    have q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ R _) q343
                                                    have q345 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _) q344
                                                    have q346 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q340 q345
                                                    have q347 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 6
                                                    have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 5
                                                    have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q312 q348
                                                    have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 5
                                                    have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
                                                    have q352 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q350 q351
                                                    have q353 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q349 q352
                                                    have q354 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q347 q353
                                                    have q355 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q354
                                                    have q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 999999 0
                                                    have q357 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q355 q356
                                                    have q358 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q346 q357
                                                    have q359 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 1) q12 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 999999)
                                                    have q360 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q341 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 _))
                                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass' _ _ q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q12 q12
                                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_mul 0 1 0 999999 0 1999999 rfl) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12)))
                                                    have q361 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q359 q360
                                                    have q362 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q358 q361
                                                    have q363 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv _ _) q362
                                                    have q364 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le (gap n ε R) (OAI.NumberTheory.ShaFiniteness.Jets.buffer (ε / (8 * q3)) (R / 2)) _ _ q325 q363
                                                    have q374 := fun (q1 : ¬gap n ε R ≤ OAI.NumberTheory.ShaFiniteness.Jets.buffer δ (R / 2)) => have q365 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q364 q1 :);
                                                      have q366 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q365 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q12 _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 0 1999999 q12) q217) q366 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 40960000 _ q301 _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 40960000 q18 q264 q300 q15 q257)) q308 q367 :);
                                                      have q369 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q306 q368 :); have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q294 q369 :);
                                                      have q371 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q280 q370 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q246 q371 :);
                                                      have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q161 q372 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q373 :)
                                                    exact byContradiction q374)))

/-- Choose labels padded for both a source and target sample. -/
lemma padding [Nonempty S] (pos : S → Fin n → UnitAddCircle)
    (src dst : ι → S) (he : 0 < ε) (he' : ε ≤ 1) (hR : 0 < R) :
    ∃ (label : S → S) (bad : Finset ι),
      (∀ s, dist (pos s) (pos (label s)) ≤ R) ∧
      (#bad : ℝ) ≤ ε / 4 * Fintype.card ι ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (src i)) ∧
      (∀ i ∉ bad, Padded pos (gap n ε R) label (dst i)) := by
  rcases le_total 1 R with h|h
  · refine ⟨fun _ => Classical.ofNonempty, ∅, ?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro s
      apply (dist_pi_le_iff hR.le).mpr
      intro k
      rw [← dist_embed, dist_eq_norm]
      exact (Pt.norm_le _).trans (by linarith)
    · rw [card_empty, Nat.cast_zero]; positivity
  obtain ⟨label, b, hnear, hc, hp⟩ := padding_aux pos (Sum.elim src dst) he he' hR h
  refine ⟨label, b.image (Sum.elim id id), hnear, ?_, fun i hi => hp (Sum.inl i) ?_,
    fun i hi => hp (Sum.inr i) ?_⟩
  · rw [Fintype.card_sum] at hc
    exact (Nat.cast_le.mpr card_image_le).trans (by push_cast at hc; linarith)
  · exact fun hb => hi (mem_image.mpr ⟨Sum.inl i, hb, rfl⟩)
  · exact fun hb => hi (mem_image.mpr ⟨Sum.inr i, hb, rfl⟩)

end SAV.MX.Loc
