-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Bridge.Timing
public import OAI.NumberTheory.ShaAV.SF.Jets.Arena
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two sums in the shifting formula

Adapted from `ShaFiniteness.Spec.{Encoding,Keys}`. Encode box coordinates
and offsets by ordinary binary rows, then append one special row whose
two horizontal events differ by the desired shift.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

/-- An ordinary row. It uses a multiple (by c) of an ordinary request (i)
and an additional vertical offset (t). -/
structure Row (u : ParamV) where
  i : Fin u.d
  c : ℤ
  bound : |c| ≤ u.W
  t : u.Γ

variable {u : ParamV}

/-- Existence of coefficients for every x and z. -/
def Encodes {I : Type} [Fintype I] (r : I → Row u) : Prop :=
  ∀ x : u.Box, ∀ z : u.Γ, ∃ β : I → ℤ,
    (∀ k, |β k| ≤ u.r) ∧
    (∀ q, ∑ k, β k • (r k).c • q (r k).i = horizV q x) ∧
    (∑ k, β k • (r k).t = z)

structure Encoding (u : ParamV) where
  row : Fin u.cap → Row u
  encodes : Encodes row

private lemma pad_encoding {I : Type} [Fintype I] (hI : Fintype.card I ≤ u.cap)
    (r : I → Row u) (h : Encodes r) : Nonempty (Encoding u) := by
  let N := Fin (u.cap - Fintype.card I)
  let e : Fin u.cap ≃ I ⊕ N := Fintype.equivOfCardEq (by simp [N, Nat.add_sub_of_le hI])
  let R : I ⊕ N → Row u := Sum.elim r (fun _ => ⟨0, 0, by simp, 0⟩)
  refine ⟨R ∘ e, ?_⟩
  intro x z
  obtain ⟨b, hb, hq, hz⟩ := h x z
  let β : I ⊕ N → ℤ := Sum.elim b (fun _ => 0)
  refine ⟨β ∘ e, fun k => ?_, fun q => ?_, ?_⟩
  · rw [Function.comp_apply]
    cases e k
    · exact hb _
    · simp [β]
  · refine (e.sum_comp (fun i => β i • (R i).c • q (R i).i)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hq q
  · refine (e.sum_comp (fun i => β i • (R i).t)).trans ?_
    simpa [Fintype.sum_sum_type, R, β] using hz


private lemma binary (u : ParamV) (m n : ℕ) (h : m < 2 ^ n) :
    ∃ b : Fin n → ℤ, (∀ i, |b i| ≤ u.r) ∧ (∑ i, b i * 2 ^ (i:ℕ)) = m := by
  obtain ⟨a, ha⟩ := finFunctionFinEquiv.surjective ⟨m, h⟩
  refine ⟨fun i => a i, fun i => ?_, ?_⟩
  · dsimp only
    rw [abs_le]
    have := u.r_pos
    omega
  · dsimp only
    exact_mod_cast (finFunctionFinEquiv_apply a).symm.trans (congrArg Fin.val ha)

set_option maxHeartbeats 4000000 in
lemma encoding (u : ParamV) : Nonempty (Encoding u) := by
  let n := 6000100 * u.big.t
  let m := u.stride * u.t
  let J := Fin (2 * u.dim)
  let I := (Fin u.d × Fin n) ⊕ (J × Fin m)
  (suffices q0 : Fintype.card I ≤ ParamV.cap u → Nonempty (Encoding u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q1 := 2 * u.dim
      have q2 := @Fintype.card_sum (Fin (ParamV.d u) × Fin n) (Fin q1 × Fin m) (instFintypeProd (Fin (ParamV.d u)) (Fin n)) (instFintypeProd J (Fin m))
      have q3 := @Fintype.card_prod (Fin (ParamV.d u)) (Fin n) (Fin.fintype (ParamV.d u)) (Fin.fintype n)
      have q4 := @congrArg _ (ℕ → ℕ) _ _ HMul.hMul (Fintype.card_fin (ParamV.d u))
      have q5 := @congrArg _ (ℕ → ℕ) _ _ HAdd.hAdd (Eq.trans q3 (congr q4 (Fintype.card_fin n)))
      have q6 := @Fintype.card_prod (Fin q1) (Fin m) (Fin.fintype q1) (Fin.fintype m)
      have q7 := Eq.trans q6 (@congr ℕ ℕ _ _ _ m (@congrArg ℕ _ _ q1 _ (@Fintype.card_fin q1)) (@Fintype.card_fin m))
      have q8 := @congrArg _ (ℕ → Prop) _ _ LE.le (Eq.trans q2 (congr q5 q7))
      have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 999994999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      let q11 := Real.log (ParamV.P u)
      let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 10000000 q11
      let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q12
      have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q10
      let q15 : ℝ := Nat.cast (Param.r u.base)
      let q16 := Real.log q15
      let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 1000000000 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q18 : ℝ := Nat.cast u.dim
      let q19 := Real.log q18
      let q20 : ℝ := Nat.cast u.base.t
      let q21 := Real.log q20
      let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 1000000000 q21
      let q23 := q17 + q22
      have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q14
      let q25 : ℝ := Nat.cast (ParamV.stride u)
      let q26 := Real.log (q25 * q18)
      let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q26
      let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 (Real.log q25) + q27
      let q29 := q20 * (q25 * q18)
      let q30 := Real.log q29
      let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q30
      let q32 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q29
      let q33 := Real.log q32
      let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q33
      let q35 := q31 + q34
      let q36 := q28 + q35
      let q37 := ParamV.P u ^ 2000
      let q38 := Real.log q37
      let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q38
      let q40 := Real.log (q15 ^ 100)
      let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 10000000 q40
      let q42 := q20 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
      let q43 := Real.log q42
      let q44 := OAI.NumberTheory.HeckeWeil.Money.scale 99999500000000000 q43
      let q45 := q41 + q44
      let q46 := q36 + (q39 + q45)
      have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q24
      let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + q13 + q23
      let q49 := q48 + q46
      let q50 := OAI.NumberTheory.HeckeWeil.Money.scale 6931965339999306799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + q13
      let q51 := q50 + q23
      have q52 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999499999990000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q49 (q51 + q46) 1 q47
      have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 99999499999990000 99999499999990000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q53
      have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q54
      have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q55
      have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q46 _ q56
      have q58 := OAI.NumberTheory.HeckeWeil.Money.payScale 99999499999990000 1 q49
        (OAI.NumberTheory.HeckeWeil.Money.scale 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 199998999999980000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q12) + q23 + q46)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q57
      have q59 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q52 q58 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
        (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99999499999990000 q39 _ q45 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 99999499999990000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99999499999990000 99999499999990000 _)))
      have q61 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q48 _ q60
      have q62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q61 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
      have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q59 q62
      have q64 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000000 q11
      have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q64
      have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q65
      have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q66
      let q68 := q36 + (OAI.NumberTheory.HeckeWeil.Money.scale 199998999999980000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q38 + q45)
      have q69 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q68 _ q67
      let q70 := OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q11
      let q71 := OAI.NumberTheory.HeckeWeil.Money.scale 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + q70
      let q72 := q71 + q23
      have q73 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2000 (q72 + q68) (q48 + q68) q11 q69
      have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q38
      have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 199998999999980000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q74
      have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q75
      have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q76
      have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q72 _ q77
      have q79 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 2000
      have q80 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q78 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q79)
      have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000000 _ q17 q22 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1000000000 _ _ _ q16
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000000000 q16)))
      let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q38
      let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 199998999999980000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q82
      let q84 := q36 + (q83 + q45)
      have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q84 _ q81
      let q86 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q16
      let q87 := q86 + OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q88 := q71 + (q87 + q22)
      have q89 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000000 100 (q88 + q84) (q72 + q84) q16 q85
      have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000000 q45 _ q83 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000000 q41 _ q44 q40
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000000 10000000 q40)))
      have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q90
      have q92 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q15 100
      have q93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q91 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q92)
      have q94 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q80 q93
      have q95 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q63 q94
      have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 99999500000000000 q43
      let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 20000000 q40
      have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q96
      have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q83 _ q98
      have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q99
      have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q100
      let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q43
      let q103 := q83 + (q97 + q102)
      let q104 := q36 + q103
      let q105 := q88 + q104
      have q106 := OAI.NumberTheory.HeckeWeil.Money.payScale 999995000 100000000 q105 (q88 + (q36 + (q83 + (q97 + q44)))) q43 q101
      have q107 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 999995000 q22 _ q87 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 999995000 _ _ _ q21
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000000000 999995000 q21)))
      have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q104 _ q107
      let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 1999995000 q21
      let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q19 + q109
      let q111 := q71 + (q87 + q110)
      have q112 := OAI.NumberTheory.HeckeWeil.Money.payScale 999995000 1 q105 (q111 + q104) q21 q108
      have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20
      have q114 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q113
      have q115 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q114
      have q116 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q115
      have q117 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q106 q112 q116
      have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q28 q35 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q27 _ q26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q26)))
      have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q118
      have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 (Real.log q25)
      let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
      have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q121 _ q120
      have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q122
      have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q123
      have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q124
      have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q19
      have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _ q126
      let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q19
      let q129 := q128 + q109
      have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q110 q129 q87 q19 q127
      have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q130
      let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log q25)
      let q133 := q132 + q121
      have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q133 + q35 + q103) _ q131
      have q135 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q125 q134
      have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q25
      have q138 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q136 q137
      have q139 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q138 (And.left (ParamV.stride_bounds u))
      have q140 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q139
      have q141 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q18
      have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q136 q141
      have q143 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q142 (And.left (ParamV.dim_bounds u))
      have q144 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q143
      have q145 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q140 q144
      have q146 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q145
      have q147 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q146
      have q148 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q135 q147
      have q149 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q117 q148
      have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q35 q133 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q31 q34 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q30)))
      have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q71 + (q87 + q129)) _ q150
      have q152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q129 _ q87 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q109 _ q128 q21
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1999995000 5000 q21)))
      let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q30
      let q154 := q153 + q34
      have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q133 + q154 + q103) _ q152
      have q156 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q26
      have q157 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q156
      let q158 := q132 + q27
      have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q133 q158 q154 q26 q157
      have q160 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q159
      let q161 := q128 + OAI.NumberTheory.HeckeWeil.Money.scale 2000000000 q21
      let q162 := q71 + (q87 + q161)
      have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ q160
      have q164 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q155 q163
      have q165 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have q166 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q167 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q167 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q136 q168
      have q170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q169 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q165 q170
      have q172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q171
      have q173 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q172 q113
      have q174 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q173 (Param.t_big u.base)
      have q175 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q174
      have q176 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q175 q145
      have q177 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q176
      have q178 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q177
      have q179 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q164 q178
      have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q34 q153 q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q33))
      have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ q180
      have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q162 _ q181
      have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q87 _ q161 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q86 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 5000 _)))
      let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q33
      have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q158 + (q153 + q184) + q103) _ q183
      have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q158 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q153 q31 q184 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q30)))
      let q187 := q86 + OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930695000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q161
      let q188 := q71 + q187
      have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q186
      have q190 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q185 q189
      have q191 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q29
      have q192 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q191 q176
      have q193 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q192
      have q194 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q193
      have q195 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q190 q194
      have q196 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q179 q195
      have q197 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q149 q196
      have q198 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q197
      let q199 := q31 + q184
      let q200 := q158 + q199
      let q201 := q200 + q103
      have q202 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 _ q71 q187 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 _ _ q70 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6930965344999306899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 _)))
      let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q70
      let q204 := q203 + q187 + q201
      have q205 := OAI.NumberTheory.HeckeWeil.Money.payScale 999994999999899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 6931 q204 (q188 + q201) 1 q202
      have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930695000 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q206
      have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _ q207
      have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q208
      have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q209
      let q211 := q203 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 19999899999997999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999861375000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q161) + q201
      have q212 := OAI.NumberTheory.HeckeWeil.Money.payScale 999994999999899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 10000 q204 q211 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q210
      have q213 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q205 q212 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
      have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930685000 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q214
      have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _ q215
      have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q216
      have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q217
      let q219 := q86 + OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930685000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q220 := q219 + q161
      let q221 := q203 + q220 + q201
      have q222 := OAI.NumberTheory.HeckeWeil.Money.payScale 999994999999899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 10000 q221 q211 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q218
      have q223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931965339999306799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 q203 _ q220 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931965339999306799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 _ _ q70 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931965339999306799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 _)))
      let q224 := OAI.NumberTheory.HeckeWeil.Money.scale 6931965339999306799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + q70
      have q225 := OAI.NumberTheory.HeckeWeil.Money.payScale 999994999999899999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 6932 q221 (q224 + q220 + q201) 1 q223
      have q226 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q222 q225 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q227 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q213 q226
      have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q219 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1000000000 _ _ q128 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1000000000 1000000000 q21))
      have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q228
      have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q229
      have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1000000000 q16
      have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930685000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q231
      let q233 := q128 + OAI.NumberTheory.HeckeWeil.Money.scale 1000000000 q21
      have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q232
      have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ q234
      have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q201 _ q235
      have q237 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q15
      have q238 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q113 q237
      have q239 := @congrArg _ Prop _ _ (fun _a => ParamV.t u ≤ _a) (ParamV.r_eq u)
      have q240 := Eq.mpr (id q239) (LT.lt.le (@Nat.lt_two_pow_self (ParamV.t u)))
      have q241 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q238 q240
      have q242 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q175 q241
      have q243 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q230 q236 q242
      have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000000 _ _ q83 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000000 q41 q97 q102 q40
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000000 10000000 q40)))
      let q245 := OAI.NumberTheory.HeckeWeil.Money.scale 1000000000 q16 + OAI.NumberTheory.HeckeWeil.Money.scale 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930685000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q233
      have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q224 + q245) _ q244
      have q247 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q175 q241
      have q248 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q247
      have q249 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have q250 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q15 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q249 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ q237 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q15 99))
      have q251 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have q252 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q250 q251
      have q253 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q252 (@And.left _ _ (@ParamV.P_bounds u))
      have q254 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q248 q253
      have q255 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q246 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000000 _ _ _ q11 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000000 q224 q50 q245 q11
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000000 q70 q13 _ q11 q65))) q254
      have q256 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q243 q255
      have q257 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q227 q256
      have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 99999499999990000 99999499999990000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q258
      have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q41 + q102) _ q259
      have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q260
      let q262 := q50 + q245
      have q263 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q261
      let q264 := OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q82
      have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 99999499999990000 q102 _ q41 q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 99999499999990000 q43))
      have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q265
      have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q266
      have q268 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q42
      let q270 : ℝ := Nat.cast u.Y
      have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q270
      let q274 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q42
      have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q273
      have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q275
      have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q270) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42)
      have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ q277
      have q284 := fun (q269 : q270 ≤ q42) (q271 : Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q270) =>
        have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q276 q278 q269 :); have q282 := (fun (q272 : q42 < Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) => have q280 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q42 _ q278 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q272) (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q270
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)) q276 q271) :); have q281 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q279 q280 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q281 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q282 :)
      have q285 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q270
      have q286 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
      have q287 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
      have q288 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
      have q289 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
      have q290 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
      have q291 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q289 q290
      have q292 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
      have q293 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
      have q294 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q292 q293
      have q295 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q291 q294
      have q296 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q288 q295
      have q297 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q296
      have q298 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
      have q299 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q297 q298
      have q300 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q136 q299
      have q301 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
      have q302 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q300 q301
      have q303 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q287 q302
      have q304 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q286 q303
      have q305 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q113 q304
      have q306 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q285 q305
      have q307 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q306 (ParamV.y_small u)
      have q308 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q284 q307 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q270 _ q270 q172 q285) (@ParamV.y_big u))
      have q309 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ q268 (@Real.exp_pos _) q308
      have q310 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q263 q267 q309
      have q311 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q120
      have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q199 _ q311
      have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q264 + (q41 + OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000 q43)) _ q312
      have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q313
      have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q41 q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99999499999990000 5000 q43))
      let q316 := q28 + q199
      have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q316 _ q315
      have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q317
      have q319 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q25
      have q327 := fun (q320 : q270 ≤ q42) (q321 : q25 ≤ q270) => have q325 := (fun (q322 : q42 < q25) => have q323 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q42 q25
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q42 q277) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25)) q322)
        (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q25 q270 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25))
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q270 q275) q321) :); have q324 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q270 q42
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q270 q275) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q42 q277) q320) q323 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q324 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q325 :)
      have q328 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q137 q285
      have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q328 (And.right (ParamV.stride_bounds u))
      have q330 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q327 q307 q329
      have q331 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q319 _ _ _ q268 q140 q330
      have q332 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q318 q331
      have q333 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q310 q332
      have q334 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 99999499999990000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q74
      let q335 := q41 + OAI.NumberTheory.HeckeWeil.Money.scale 99999499999995000 q43
      have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q335 _ q334
      have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q316 _ q336
      have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q337
      have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q17 q233 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 9999949999998999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930685000 5000 _)))
      let q340 := q39 + q335
      let q341 := q316 + q340
      have q342 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q341 _ q339
      let q343 := q50 + (q17 + q233)
      have q344 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 (q262 + q341) (q343 + q341) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q342
      have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q33
      have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q345
      have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q346
      have q348 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q347
      have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q343 _ q348
      have q350 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q344 q349
      have q351 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q37
      have q352 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q248 q253
      have q353 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 2000 q352
      let q355 : ℝ := Nat.cast (ParamV.big u).t
      let q356 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0 * (q355 * Nat.cast (ParamV.d u))
      let q357 := q356 + q32
      let q359 : ℝ := Nat.cast (ParamV.cap u)
      let q364 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q356
      let q366 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q32
      have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q357
      let q368 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q359
      have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q368 _ q367
      let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q37 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q370 _ q369
      let q372 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (q364 + q366)
      have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q371
      have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q364 _ q366 q356 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q356))
      let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q357
      let q376 := q375 + q368
      let q377 := q376 + q370
      have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q377 _ q374
      let q379 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q356
      have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q379 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q32)
      have q381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ q380
      have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q377 _ q381
      have q383 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q378 q382
      have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q37)
      have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q376 _ q386
      let q388 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q32
      let q389 := q379 + q388
      let q390 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q389
      have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q390 _ q387
      have q392 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q359
      have q393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q392
      let q394 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q394 _ q393
      have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q390 _ q395
      let q398 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q389
      let q399 := q375 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q359
      let q400 := q399 + q394
      let q401 := q398 + q400
      have q402 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6931 q401 (q390 + q400) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ q390 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13862 _ _ q389 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 13862 _)))
      have q403 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q398 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 q394 _ q399 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 20000 _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 20000 20000 _)))
      have q404 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 10000 q401 (q398 + (q399 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q37 + OAI.NumberTheory.HeckeWeil.Money.scale 40000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q403
      have q408 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 6932 q401 (OAI.NumberTheory.HeckeWeil.Money.scale 13866 1 + q389 + q400) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 q398 _ q400 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13864 _ _ q389 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 13864 _)))
      have q410 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q396 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q390 _ q400 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q389 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13864 2 _)))
      have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q356
      have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q388 _ q413
      have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ q414
      let q416 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q357 + q368
      let q417 := q416 + q394
      have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q417 _ q415
      let q419 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (q364 + q388)
      have q420 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q419 + q417) (q390 + q417) q356 q418
      have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q419 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q394 _ q416 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q37
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q37)))
      let q423 := q416 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q37 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have q424 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q372 + q423) (q419 + q423) q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q372 q419 _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q32
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q366 q388 q364 q32 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q32))))
      have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 20000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q37)
      have q426 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q416 _ q425
      have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q372 _ q426
      have q434 := fun (q354 : q357 = q357) (q358 : q359 = q37) (q360 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
        (q361 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q362 : q359 + 1 ≤ q357) (q363 : q364 < q37) =>
        have q384 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q354 :); have q385 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q373 q383 q384 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q391 q396
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q358) :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q402 q404 q360 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q397 q405 :);
        have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q385 q406 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q404 q408 q361 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q410
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q390 q357 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q376 _ q394 q357 q369)) q362 :); have q412 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q409 q411 :);
        have q422 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q420 q421 q363 :); have q432 := (fun (q365 : q366 < q37) => have q428 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q424 q427 q365 :);
        have q429 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q422 q428 :); have q430 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q412 q429 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q407 q430 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q431 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q432 :)
      have q435 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q357
      have q436 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q359
      have q437 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.A
      have q438 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1999
      have q439 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q251 q438
      have q440 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1999
      have q441 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q439 q440
      have q442 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ q437 q441
      have q443 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q436 q442
      have q444 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q443 (ParamV.cap_real u)
      have q445 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (ParamV.d u) (6000100 * (ParamV.big u).t)
      have q446 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (ParamV.d u))
      have q447 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q446 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.nmul _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q355 q355 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 6000099) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q355)))
      have q448 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q447 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q356 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q355 _))
      have q449 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q445 q448
      have q450 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul q1 (ParamV.stride u * ParamV.t u)
      have q451 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 u.dim
      have q452 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have q453 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q452 q141
      have q454 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q451 q453
      have q455 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q454 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.nmul _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q25 q20))
      have q456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) q18 (q20 * q25)
      have q457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
      have q458 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q457 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q29 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q18 _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q20 q25 q18))
      have q459 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q456 q458
      have q460 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q455 q459
      have q461 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q450 q460
      have q462 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q449 q461
      have q463 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.nadd _ _) q462
      let q467 := Real.log q356
      let q468 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q467
      have q474 := fun (q466 : q468 < q38) (q469 : 0 < q37) => have q472 := (fun (q470 : q37 ≤ q364) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q37 q38 q351 _ q364 q468
        (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q356 q467 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q356) 1) q469 q470) q466 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q472 :)
      let q477 := 1 + q18
      let q478 := Real.log q477
      let q481 := Real.log (q355 * Nat.cast (ParamV.d u))
      let q483 := Real.log q355
      let q484 := Real.log (Nat.cast (ParamV.d u))
      let q486 := Real.log (ParamV.P u ^ 100)
      let q489 := Real.log (q477 * q20)
      have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 q486
      have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q505
      let q507 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q478
      have q508 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q507 _ q506
      let q509 := OAI.NumberTheory.HeckeWeil.Money.scale 5186969600000000 q21
      let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q489
      let q511 := q509 + q510
      have q512 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q508
      let q513 := OAI.NumberTheory.HeckeWeil.Money.scale 51869696000000 q40
      let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 518694230016000000000000 q43
      let q515 := q513 + q514
      let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q38 + q515
      let q517 := q516 + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))
      have q518 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q517 _ q512
      let q519 := OAI.NumberTheory.HeckeWeil.Money.scale 54599680000000 q11
      let q520 := OAI.NumberTheory.HeckeWeil.Money.scale 5186969600000000 q16
      let q521 := q520 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361032697830000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q522 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q481
      let q523 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q483 + q522
      let q524 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) + q523
      let q525 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q484
      let q526 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q19
      let q527 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q467 + q526
      let q528 := q525 + q527
      let q529 := q524 + q528
      let q530 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q519 + q521) + q529
      have q531 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q530 _ q518
      have q532 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 54599680000000 2729984000000 q11
      have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q521 _ q532
      have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q533
      have q535 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q534
      let q536 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q486
      let q537 := q511 + (q507 + (q536 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) + q517
      have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q535
      let q539 := OAI.NumberTheory.HeckeWeil.Money.scale 57329664000000 q11 + q521
      let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q539 + q529 + q537
      have q541 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 100 (q530 + q537) q540 q11 q538
      have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 5186942300159727001600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q544
      have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q545
      have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q546
      have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q547
      let q549 := OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q539 + q529
      let q550 := q549 + q537
      have q551 := OAI.NumberTheory.HeckeWeil.Money.payScale 518694230015972700160000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q550 q540 1 q548
      have q552 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 518694230015972700160000 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q553 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1) _ q552
      have q554 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q553
      have q555 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q554
      have q556 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q555
      have q557 := OAI.NumberTheory.HeckeWeil.Money.payScale 518694230015972700160000 1 q550
        (OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1037388460031945400320000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q539 + q529 + q537)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q556
      have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 518694230015972700160000 518694230015972700160000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q536 _ q560
      have q562 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q507 _ q561
      have q563 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q562
      have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q517 _ q563
      have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q549 _ q564
      have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2729984000000 54599680000000 q11
      have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q521 _ q567
      have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q568
      have q570 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q569
      let q571 := q536 + OAI.NumberTheory.HeckeWeil.Money.scale 1037388460031945400320000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      let q572 := q507 + q571
      let q573 := q511 + q572
      let q574 := q573 + q517
      have q575 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q570
      let q576 := OAI.NumberTheory.HeckeWeil.Money.scale 2729984000000 q11
      let q577 := OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q576 + q521) + q529
      have q578 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 2000 (q577 + q574) (q549 + q574) q11 q575
      have q579 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q38
      have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q515 _ q579
      have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _ q580
      have q582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q581
      have q583 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q577 _ q582
      have q585 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5186969600000000 _ q521 q576 q16
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5186969600000000 q86 q520 _ q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5186969600000000 q16)))
      have q586 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q585
      let q587 := OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 q38
      let q588 := q573 + (q587 + q515 + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))))
      have q589 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q588 _ q586
      let q590 := OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q576 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361032697830000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
      let q591 := q590 + q529
      have q592 := OAI.NumberTheory.HeckeWeil.Money.payScale 51869696000000 100 (q591 + q588) (q577 + q588) q16 q589
      have q593 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 51869696000000 q515 _ q587 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51869696000000 q513 _ q514 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869696000000 51869696000000 q40)))
      have q594 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q593
      have q595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q591 _ q594
      have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q590 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ q524 q528 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ _ q523 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 _)))
      let q601 := OAI.NumberTheory.HeckeWeil.Money.scale 103739392000000 q40
      let q602 := q587 + (q601 + q514)
      let q603 := q573 + (q602 + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))))
      have q604 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q603 _ q600
      have q605 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
      have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))) _ q605
      have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q602 _ q606
      have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q607
      let q609 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) + q523 + q528
      let q610 := q590 + q609
      have q611 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q610 _ q608
      let q612 := q573 + (q602 + (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))))
      let q613 := q610 + q612
      have q614 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 1 (q610 + q603) q613 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q611
      have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0))
      have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))) _ q615
      have q617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q616
      have q618 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q602 _ q617
      have q619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q618
      have q620 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q610 _ q619
      have q621 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q614 q620
      have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361032697830000 54599680000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q624 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q623
      have q625 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q624
      have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q625
      have q627 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q609 _ q626
      have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q612 _ q627
      let q629 := q576 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361087297510000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q629
      let q631 := q630 + q609
      have q632 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 2 q613 (q631 + q612) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q628
      have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))
      have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0))) _ q633
      have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q634
      have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q602 _ q635
      have q637 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q636
      have q638 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q637
      have q639 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q632 q638
      have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 518694230016000000000000 _ _ q587 q43 (@OAI.NumberTheory.HeckeWeil.Money.payRight 518694230016000000000000 q102 q514 q601 q43
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 518694230016000000000000 q43)))
      have q642 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q573 _ q641
      have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q642
      let q644 := q587 + (q601 + q102)
      let q645 := q644 + (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))
      let q646 := q631 + (q573 + q645)
      have q647 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300160000 100000000 q646 (q631 + (q573 + (q602 + (OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))))) q43 q643
      have q648 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5186942300160000 q511 _ q572 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5186942300160000 q509 _ q510 q21
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5186969600000000 5186942300160000 q21)))
      have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q648
      let q650 := OAI.NumberTheory.HeckeWeil.Money.scale 10373911900160000 q21
      have q651 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300160000 1 q646 (q631 + (q650 + q510 + q572 + q645)) q21 q649
      have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 q489
      have q656 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q650 _ q655
      have q657 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q572 _ q656
      have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q657
      have q659 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q658
      let q660 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q489
      have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q650 + q660) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q507 _ q571 q478 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q478))
      have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q661
      have q663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q662
      let q664 := OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 q478
      let q665 := q664 + q571
      have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q665 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q650 _ q660 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10373911900160000 27299840000 q21))
      have q667 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q666
      have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q631 _ q667
      have q669 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q663 q668
      have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 q481
      have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q483) _ q671
      have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0))) _ q672
      have q674 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q528 _ q673
      have q675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q674
      let q676 := OAI.NumberTheory.HeckeWeil.Money.scale 10373939200000000 q21 + q660 + q665
      let q677 := q676 + q645
      have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q675
      have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q483
      let q680 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q481
      have q681 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q680 _ q679
      have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0))) _ q681
      have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q528 _ q682
      have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q683
      have q685 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q684
      have q686 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q484
      have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q527 _ q686
      let q688 := OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 q484
      let q689 := OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 q483
      let q690 := q689 + q680
      let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) + q690
      have q692 := OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q528 (q688 + q527) q691 q484 q687
      have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q692
      have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q693
      have q695 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q685 q694
      have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 q467
      have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q526 _ q697
      have q699 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q688 _ q698
      have q700 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q691 _ q699
      have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q700
      have q702 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q701
      have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0))
      have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q690 _ q703
      let q705 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q467
      let q706 := q705 + q526
      let q707 := q688 + q706
      have q708 := OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q691 (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) + q690) q707 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) q704
      have q709 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q708
      have q710 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q709
      have q711 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q689 _ q671
      let q712 := q689 + q522
      have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q690 q712 (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0))) q481 q711
      have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q713
      have q715 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q630 _ q714
      have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q715
      have q717 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q710 q716
      have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35950697082407067848089599999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1
      have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q723
      have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q629 _ q724
      let q726 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0)) + q712 + q707
      have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q725
      have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q727
      let q729 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q629 + q726 + q677
      have q730 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300159727001599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999536036339076 6931 q729 (q630 + q726 + q677) 1 q728
      have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361087297510000 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360363390760000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q732 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q731
      have q733 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q732
      have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q733
      have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q734
      have q736 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q735
      let q737 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q576 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 103738846003194540031999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999990721450688270000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q726 + q677
      have q738 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300159727001599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999536036339076 10000 q729 q737 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q736
      have q740 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360417990440000 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995361032697830000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q741 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q740
      have q742 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q741
      have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q742
      have q744 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q743
      have q745 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q744
      let q746 := q576 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360417990440000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      let q747 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q746 + q726 + q677
      have q748 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300159727001599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999536103269783 10000 q747 q737 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q745
      have q749 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1
      have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q749
      have q751 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q746 _ q750
      have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q751
      have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q752
      let q754 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q746 + q726
      let q755 := q754 + q677
      have q756 := OAI.NumberTheory.HeckeWeil.Money.payScale 5186942300159727001599999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999536103269783 6932 q747 q755 1 q753
      have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q754 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ q645 q676 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q644 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ _ _ _ q605)))
      let q759 := q644 + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))
      let q760 := q676 + q759
      let q761 := q754 + q760
      have q762 := OAI.NumberTheory.HeckeWeil.Money.payScale 6665000 4096 q761 q755 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q758
      have q763 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360417990440000 126781630000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q86 _ q763
      have q765 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q764
      have q766 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q765
      have q767 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q766
      have q768 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q760 _ q767
      let q769 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q576 + (q86 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360544772070000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q726
      have q770 := OAI.NumberTheory.HeckeWeil.Money.payScale 6665000 19022 q761 (q769 + q760) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q768
      have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q759 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5186969600000000 _ _ q665 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5186969600000000 q509 _ q660 q21
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5186969600000000 5186969600000000 q21)))
      have q775 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q769 _ q774
      have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5186969600000000 q16
      have q777 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360544772070000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q776
      have q778 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q576 _ q777
      have q779 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q778
      have q780 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q726 _ q779
      let q781 := q509 + q660 + q665 + q759
      have q782 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q781 _ q780
      let q784 := q520 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360544772070000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      let q785 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q576 + q784)
      have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q785 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q524 _ q707 q483 (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q523 q712 _ q483
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ q689 q522 q483 q679)))
      have q787 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q781 _ q786
      let q788 := q524 + q707
      let q789 := q785 + q788
      have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q789 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ _ q759 q489 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 _ q511 q665 q489
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q660 q510 q509 q489 q655)))
      have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 51869696000000 _ _ q587 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51869696000000 q513 q601 q102 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869696000000 51869696000000 q40)))
      let q793 := q511 + q665
      have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q792
      have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q789 _ q794
      have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2729984000000 51869696000000 q11
      have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q784 _ q796
      have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q797
      have q799 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q788 _ q798
      let q800 := q587 + (q513 + q102) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))
      let q801 := q793 + q800
      have q802 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q801 _ q799
      let q807 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q519 + q784)
      have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q807 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ q707 q524 q484 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q525 q688 q706 q484 q686))
      have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q801 _ q808
      have q810 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q665 _ q511 q486 (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q571 _ q664 q486
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q536 _ _ q486 q505)))
      let q811 := q524 + (q525 + q706)
      let q812 := q807 + q811
      have q813 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q812 _ q810
      have q815 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q486) _ q560
      have q816 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q664 _ q815
      have q817 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q816
      have q818 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q800 _ q817
      have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q812 _ q818
      have q820 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 518694230015972700160000 _ _ q587 q43 (@OAI.NumberTheory.HeckeWeil.Money.payRight 518694230015972700160000 q102 _ q513 q43
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 518694230015972700160000 q43)))
      let q821 := OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 q486 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000 (Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q511 + (q664 + q821)) _ q820
      have q823 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q812 _ q822
      let q825 := q587 + (q513 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000 q43) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))))
      have q826 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q825 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q511 q478 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q507 q664 q821 q478
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q478)))
      have q827 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q812 _ q826
      have q828 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q784 _ q519 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q520 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360544772070000 27299840000 _)))
      have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q828
      let q830 := q511 + (q507 + q821)
      let q831 := q830 + q825
      have q832 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q831 _ q829
      let q833 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q519 + (q520 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360572071910000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
      let q834 := q833 + q811
      have q835 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 1 (q812 + q831) (q834 + q831) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q832
      have q836 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27299840000 27299840000 q19
      have q837 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ q836
      have q838 := OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q706 (q705 + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 q19) q525 q19 q837
      have q839 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q524 _ q838
      have q840 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q839
      have q841 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q831 _ q840
      have q842 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q835 q841
      have q846 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ q515 q587 q43 (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ q514 q513 q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 518694230015972700160000 27299840000 q43)))
      have q847 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q830 _ q846
      have q848 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q834 _ q847
      have q850 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360572071910000 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q851 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q520 _ q850
      have q852 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q519 _ q851
      have q853 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q852
      have q854 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q853
      let q855 := q830 + (q516 + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 27299840000 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 54599680000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)))))
      have q856 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q855 _ q854
      let q857 := OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (q519 + (q520 + OAI.NumberTheory.HeckeWeil.Money.scale 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360599371750000
        (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
      have q858 := OAI.NumberTheory.HeckeWeil.Money.payScale 27299840000 1 (q834 + q855) (q857 + q811 + q855) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q856
      have q859 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q857 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ q528 q524 q467 (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q706 q527 q525 q467 q698))
      have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q855 _ q859
      have q861 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q858 q860
      let q863 := q857 + q529
      have q864 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q863 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 q517 _ q830 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q516 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ _ _ q634)))
      let q865 := q830 + q517
      let q866 := q863 + q865
      have q867 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 2666 q866 (q863 + q855) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)) q864
      have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 35955884024707227575091199999999999999999999999999999999999999999999999999999999999999999999999999999999999999996784267866135756 1 + OAI.NumberTheory.HeckeWeil.Money.scale 518694230015972700160000
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 433326080000 _ q521 q519 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 433326080000 _ _ q520 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 51869423001597270015999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995360599371750000 433326080000 _)))
      have q869 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q868
      have q870 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q865 _ q869
      have q871 := OAI.NumberTheory.HeckeWeil.Money.payScale 10240000 42317 q866 (q530 + q865) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q870
      have q880 := fun (q475 : q19 ≤ q43) (q476 : q478 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q19) (q479 : Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q43) (q480 : q467 = Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0) + q481) (q482 : q481 = q483 + q484) (q485 : q484 ≤ q486) (q487 : q40 ≤ q11) (q488 : q489 = q478 + q21) (q490 : q483 ≤ q489) (q491 : q21 ≤ q16)
        (q492 : OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q43 = OAI.NumberTheory.HeckeWeil.Money.scale 1 q21) (q493 : OAI.NumberTheory.HeckeWeil.Money.scale 4096 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 19022 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q494 : OAI.NumberTheory.HeckeWeil.Money.scale 2666 (Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0)) ≤ OAI.NumberTheory.HeckeWeil.Money.scale 42317 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q495 : Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0) = OAI.NumberTheory.HeckeWeil.Money.scale 2 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 60000 0))
        (q496 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 6000099 0) = OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 240003 0)) (q497 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
        (q498 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q499 : q40 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q16)
        (q500 : q38 = OAI.NumberTheory.HeckeWeil.Money.scale 2000 q11) (q501 : Real.log (Real.exp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
        (q502 : OAI.NumberTheory.HeckeWeil.Money.scale 1
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
        (q503 : q486 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q11) => have q542 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q503 :); have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q531 q541 q542 :);
        have q558 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q551 q557 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q502) :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q543 q558 :);
        have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q556 q565 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q501) :); have q584 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q578 q583
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q500) :); have q596 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q592 q595 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q499) :);
        have q597 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q584 q596 :); have q598 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q566 q597 :); have q599 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q559 q598 :);
        have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q621 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q496) :); have q640 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q620 q639
        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q495) :); have q652 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q647 q651 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q492) :);
        have q653 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q640 q652 :); have q654 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q622 q653 :); have q670 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q659 q669
        (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q489 _ q488) :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q678 q695 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q481 _ q482) :);
        have q718 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q702 q717 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q467 _ q480) :); have q719 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q696 q718 :);
        have q720 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q670 q719 :); have q721 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q654 q720 :); have q722 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q599 q721 :);
        have q739 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q730 q738 q498 :); have q757 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q748 q756 q497 :);
        have q771 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q762 q770 q493 :); have q772 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q757 q771 :); have q773 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q739 q772 :);
        have q783 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q775 q782 q491 :); have q791 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q787 q790 q490 :);
        have q803 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q795 q802 q487 :); have q804 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q791 q803 :); have q805 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q783 q804 :);
        have q806 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q773 q805 :); have q814 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q809 q813 q485 :);
        have q824 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q819 q823 q479 :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q827 q842 q476 :);
        have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q824 q843 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q814 q844 :); have q849 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q841 q848 q475 :);
        have q872 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867 q871 q494 :); have q878 := (fun (q504 : q38 ≤ q468) => have q862 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q834 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 27299840000 _ _ q830 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27299840000 q516 _ _ q38 q580))) q861 q504 :);
        have q873 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q862 q872 :); have q874 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q849 q873 :); have q875 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q845 q874 :);
        have q876 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q806 q875 :); have q877 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q722 q876 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q877 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q878 :)
      have q881 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
      let q885 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q270 + q274
      have q886 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q885 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18)
      have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q270
      have q888 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q887
      have q889 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q885 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q270 + q274) (OAI.NumberTheory.HeckeWeil.Money.scale 0 q18) q270 q888
      have q895 := fun (q882 : q18 ≤ q270) (q883 : q270 ≤ q42) => have q890 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q886 q889 q882 :); have q893 := (fun (q884 : q42 < q18) =>
        have q891 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q270 q42 q889 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q885 _ _ q42
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q274 _ _ q42 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42))) q883) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q42 q18
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q885 _ _ q42 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q274 _ _ q42 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42))) q886 q884) :);
        have q892 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q890 q891 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q892 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q893 :)
      have q896 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q141 q285
      have q897 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q896 (And.right (ParamV.dim_bounds u))
      have q898 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q895 q897 q307
      have q899 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q881 _ _ _ q268 q144 q898
      have q900 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q477
      have q901 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q881 1
      have q902 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q141
      have q903 := OAI.NumberTheory.HeckeWeil.Money.DB.addPN _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q902
      let q907 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q18
      let q908 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q477
      let q909 := q907 + q908
      have q910 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q909 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
      have q911 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q18)
      let q912 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q18 + q908
      have q913 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q909 q912 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) q18 q911
      have q914 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q910 q913
      have q917 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q912 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
      have q918 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q18)
      let q919 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q18 + q908
      have q920 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q912 q919 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) q18 q918
      have q922 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q908 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q18)
      have q923 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q922
      have q924 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q909) (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q919) q18 q923
      have q930 := fun (q904 : q477 = q477) (q905 : 1 ≤ q18) => have q915 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q904 :); have q916 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q477 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q907 q477 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q477))) q914 q915 :);
        have q921 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q917 q920 q905 :); have q928 := (fun (q906 : q907 < q477) => have q925 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q924
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q909 _ _ q477 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q908 _ q907 q477 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q477))) q906 :);
        have q926 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q921 q925 :); have q927 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q916 q926 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q927 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q928 :)
      have q931 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q477
      have q932 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q930 q931 q143
      have q933 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q900 _ q907 _ q901 q903 q932
      have q934 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q355 _ q355 q172
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q355)) (@Param.t_big _))
      have q935 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q352
      have q936 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
      have q937 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
      have q938 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q251 q937
      have q939 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
      have q940 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q938 q939
      have q941 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q936 q940
      have q942 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q446 q941
      have q943 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q942 (ParamV.d_real u)
      have q944 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q935 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q943)
      have q945 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q934 q944
      have q946 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 6000099 0 _) q945
      have q947 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q946
      have q948 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q945
      have q949 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q943
      have q950 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q944 q949
      have q951 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q903 q175
      have q952 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q951
      have q953 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q355
      have q954 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul (ParamV.t u) (1 + u.dim)
      have q955 := OAI.NumberTheory.HeckeWeil.Money.Translate.nadd 1 u.dim
      have q956 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ 1 _ _ q136 q141
      have q957 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q955 q956
      have q958 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q113 q957
      have q959 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q20 q477
      have q960 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q958 q959
      have q961 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q954 q960
      have q962 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q953 q961
      have q963 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q962 (@rfl ℕ ((ParamV.big u).t))
      have q964 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q963
      have q965 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q934 q964
      have q966 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have q967 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 60000 1 2666 42317 rfl
      have q968 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 240003 1 2 60000 rfl
      have q969 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 6000099 24 1 240003 rfl
      have q970 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
      have q971 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
      have q972 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q880 q899 q933 q309 q947 q948 q950 q254 q952 q965 q242 q115 q966 q967 q968 q969 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q92 q79
        (@Real.log_exp _) q970 q971
      have q973 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q474 q972 q353
      have q977 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q36 + q340) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q23 _ q50 q19 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q22 q233 q17 q19
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q128 _ q19 q126)))
      have q978 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q44 q41 q43 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 99999499999995000 5000 q43))
      have q979 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q978
      have q980 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q979
      have q981 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q977 q980 q899
      have q986 := fun (q9 : ¬ParamV.d u * n + q1 * m ≤ ParamV.cap u) => have q464 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _
        (@OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ q357 q359 q463 q436) q9) :); have q465 := (OAI.NumberTheory.HeckeWeil.Money.Translate.n_gap _ _ _ _ q436 q463 q464 :);
        have q974 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q434 q435 q444 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q465 q973 :);
        have q975 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q351 _ q366 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q32 q33 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32) 1) q353 q974 :);
        have q976 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q338 q350 q975 :); have q982 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q976 q981 :); have q983 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q333 q982 :);
        have q984 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q257 q983 :); have q985 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q198 q984 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q985 :)
      have q987 := Eq.mpr (id (congrFun' q8 (ParamV.cap u))) (Classical.byContradiction q986)
      exact q0 q987); intro hI)
  let xbox (i : Fin u.d × Fin n) : Row u :=
    ⟨i.1, 2 ^ (i.2 : ℕ), by
      rw [abs_of_pos (by positivity)]
      have : 2 ^ (i.2 : ℕ) ≤ u.W := (Nat.pow_le_pow_right (by decide) i.2.isLt.le).trans
        (le_of_eq u.W_dyadic.symm)
      exact_mod_cast this, 0⟩
  let basis (j : J) : u.Γ := Pi.single j 1
  let off (i : J × Fin m) : Row u := ⟨0, 0, by simp, (2 ^ (i.2 : ℕ) : ℤ) • basis i.1⟩
  apply pad_encoding hI (Sum.elim xbox off)
  intro x z
  choose a ha hx using fun i => binary u (x i) n ((x i).isLt.trans_eq u.W_dyadic)
  choose b hb hz using fun j => binary u (z j).val m ((z j).val_lt.trans_eq u.D_dyadic)
  refine ⟨Sum.elim (fun i => a i.1 i.2) (fun i => b i.1 i.2),
    fun | .inl i => ha .. | .inr i => hb .., fun q => ?_, ?_⟩
  · simp only [I, Sum.elim_inl, Sum.elim_inr, zero_smul, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.sum_sum_type, Fintype.sum_prod_type, xbox, off, ← mul_smul,
      ← Finset.sum_smul, hx, horizV]
  · simp only [I, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      xbox, off, ← mul_smul, smul_zero, Finset.sum_const_zero, zero_add, ← Finset.sum_smul, hz]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    simp [basis, Pi.single_apply]

def Job.shift (j : Job u) (ℓ : Bool) : u.Γ := if ℓ then j.τ else 0

namespace Encoding

variable (R : Encoding u) (j : Job u)

def hor (q : Fin u.d → u.Γ) (ℓ : Bool) : u.Index → u.Γ
  | none => j.shift ℓ
  | some k => (R.row k).c • q (R.row k).i

def ver (q : Fin u.d → u.Γ) : u.Index → u.Γ
  | none => ∑ i, j.edge i • q i
  | some k => (R.row k).c • q (R.row k).i + (R.row k).t

lemma keys {M : Type} (x : M → u.Box) (z : M → u.Γ) (b : M → Fin u.r) :
    ∃ β : u.Index → M → ℤ,
      (∀ i m, |β i m| ≤ u.r) ∧
      (∀ q ℓ m, horizV q (x m) + (if ℓ = true then (b m : ℕ) • j.τ else 0) =
        ∑ i, β i m • R.hor j q ℓ i) ∧
      (∀ q m, tagV q j.edge (x m) (z m) (b m) = ∑ i, β i m • R.ver j q i) := by
  choose c hc hx hz using fun m => R.encodes (x m) (z m)
  refine ⟨fun i m => Option.elim i (b m) (c m), ?_, ?_, ?_⟩
  · rintro (_|k) m
    · change |(b m : ℤ)| ≤ _
      rw [abs_le]
      omega
    · exact hc m k
  · intro q ℓ m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, hor, hx, Job.shift, natCast_zsmul]
    rw [apply_ite (_ • ·), smul_zero, add_comm]
  · intro q m
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, ver, smul_add, Finset.sum_add_distrib, hx, hz]
    simp only [tagV, horizV, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    abel

end Encoding

end SAV.Bridge
