-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Stages
public import OAI.NumberTheory.ShaAV.Seed.SecBasic

/-!
# Paying in full for disk precision

The ordinary request's reduction frequency is very high, but we have
headroom in the height budget to scale all generators at the marked prime.
This is why ordinary requests don't intrinsically need the large-period (hardness) condition.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

variable [NNData] {X : AV} {u : ParamV} {K : Amb} {p : Nat.Primes} {ι : Type} {m : ℕ} {C : ℝ}

lemma span_paid
    (z : Pad p → ι → X)
    (hs : X.sec 1 (ell u) ≤ Submodule.span ℂ
      {f | X.SmallSec 1 (ell u) X.act K (C * ell u) f})
    (hc : C ≤ u.Y) (he : X.e ≤ u.Y)
    (hp : log p.val ≤ 2 * u.P) (hm : m ≤ ell u) :
    X.sec 1 (ell u) ≤ Submodule.span ℂ (family u K m z u.P) := by
  have hpn := p.prop.pos
  let c : ℂ := (p.val : ℂ) ^ (m * X.e)
  have cn : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpn.ne')
  let cost := ((m * X.e : ℕ) : ℝ) * log p.val
  have hv (w : World) : w.v c ≤ exp (winf cost w) := by
    dsimp [c]
    rw [map_pow]
    cases w with
    | inf =>
      rw [World.inf_nat]
      change _ ≤ exp cost
      dsimp [cost]
      rw [exp_nat_mul, exp_log (by positivity)]
    | fin =>
      change _ ≤ exp 0
      rw [exp_zero]
      exact pow_le_one₀ (by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2
                             have q2 := fun (q1 : ¬0 ≤ DFunLike.coe (World.v (World.fin qi2)) (Nat.cast p.val)) => q1 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                             exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 qi2
                                                                       let q2 := DFunLike.coe (World.v (World.fin qi2)) (Nat.cast p.val)
                                                                       have q3 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                                                                       have q4 := @Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q3 (@Iff.mp _ _ q3 (@Mist.Ultra.nat _ _ _
                                                                         (@World.instUltraComplexVFin qi1 qi2) _))
                                                                       exact Classical.byContradiction (fun (q1 : ¬q2 ≤ 1) => q1 q4)))
  refine hs.trans (Submodule.span_le.mpr fun f hf => ?_)
  change X.SmallSec _ _ _ _ _ _ at hf
  rw [← inv_smul_smul₀ cn f]
  apply Submodule.smul_mem
  refine Submodule.subset_span ⟨(hf.smul (pow_mem (natCast_mem _ _) _) hv).mono ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 : ℝ := Nat.cast (ell u)
     let q3 := ParamV.X u * ParamV.P u * q2
     let q5 : ℝ := Nat.cast (AV.e X)
     let q6 := q5 * Nat.cast m
     let q8 := log (Nat.cast p.val)
     let q9 := q8 * q6
     have q18 := fun (q11 : 0 < q9) (q12 : 0 ≤ q8) => have q16 := (fun (q13 : q6 ≤ 0) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q12 q13 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q14 q11 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q16 :)
     have q23 := fun (q4 : q6 ≤ 0) (q7 : 0 < q9) => have q21 := (fun (q10 : 0 ≤ q8) => have q19 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q18 q7 q10 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q19 q4 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q21 :)
     let q25 : ℝ := Nat.cast (Param.r u.base)
     let q26 := ParamV.P u * (q25 * q2)
     let q27 := log q26
     let q28 := log q9
     let q30 := log q8
     let q31 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u)
     let q33 := log q6
     let q36 : ℝ := Nat.cast u.base.t
     let q37 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q36
     let q38 := log q37
     let q39 := q38 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q39
     let q42 := log q36
     let q43 := log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q42
     let q45 := log (ParamV.P u)
     let q46 := log (q25 * q2)
     let q47 := q45 + q46
     let q49 := log q25
     let q50 := log q2
     let q51 := q49 + q50
     let q54 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q36)
     let q57 : ℝ := Nat.cast u.Y
     let q58 := log q57
     let q59 := log (q36 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
     let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q59
     let q62 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q42
     let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q37
     let q75 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q33)
     let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q46
     let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (Nat.cast m)) + q76
     let q78 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log q5) + q77
     let q79 := q75 + q78
     let q80 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q49
     let q81 := q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732290000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1701411834604692317316873037158841057279999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q45
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q83 _ q82
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q81 _ q84
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q85
     let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q27 + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q30
     let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q50 + q87
     let q89 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q28
     let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q54
     let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q31 + q90
     let q92 := q88 + (q89 + q91)
     let q93 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q38
     let q94 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 q42
     let q95 := q93 + q94
     let q96 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q95
     let q97 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105728000000000000 q59
     let q98 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105728000000000000 q58
     let q99 := q96 + (q97 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q98))
     let q100 := q92 + q99
     have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q86
     let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1 + q83
     let q103 := q102 + q81
     let q104 := q103 + q79
     let q105 := q104 + q100
     let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1 + q83
     let q107 := q106 + q81 + q79
     have q108 := OAI.NumberTheory.HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999995000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q105 (q107 + q100) 1 q101
     have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732290000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q109
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q110
     have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q102 _ q111
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q112
     have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q100 _ q113
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999995000 1 q105 (q102 + (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732290000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q79 + q100) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q114
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q98 _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q119
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q120
     have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q104 _ q121
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 (log 1)
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q33) _ q125
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ q128
     let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q98
     let q131 := q92 + (q96 + (q97 + q130))
     have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q131 _ q129
     have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105728000000000000 _ _ q96 q59
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 170141183460469231731687303715884105728000000000000 _ q97 q130 q59 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105728000000000000 q59)))
     let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q33
     let q136 := q103 + (q74 + q135 + q78)
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q134
     let q138 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q59
     let q139 := q138 + q130
     let q140 := q136 + (q92 + (q96 + q139))
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 100000000 q140 (q136 + q131) q59 q137
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 q94 _ q93 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q42))
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q142
     have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q144
     let q146 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 (log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q93 + OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q42) + q139
     let q147 := q92 + q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 1 q140 (q136 + q147) q42 q145
     have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q78 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q74 q135 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q37)))
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q147 _ q151
     have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q91 _ q89 q54 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q90 _ _ q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q54)))
     have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q153
     let q155 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37
     let q156 := q155 + q135
     let q157 := q156 + q78
     let q158 := q103 + q157
     have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q154
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q31
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q54) _ q164
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q89 _ q165
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q166
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q168
     have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732290000 5000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q170
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q171
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q102 _ q172
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q173
     let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q31 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q54
     let q176 := q89 + q175
     let q177 := q88 + q176 + q146
     have q178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q174
     have q179 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q45
     have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1) _ q179
     have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732295000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q180
     have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q181
     have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q178 q183
     let q187 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q45
     let q188 := OAI.NumberTheory.HeckeWeil.Money.scale 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1 + q187
     have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q49
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732295000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q189
     have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q188 _ q190
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q191
     let q193 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q50
     let q194 := q193 + q87 + q176 + q146
     have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q192
     have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q88 q176 q50 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q193 _ q87 q50
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q50)))
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q188 + (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732295000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q157) _ q196
     have q198 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q195 q197
     have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q46
     have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log (Nat.cast m))) _ q199
     have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 (log q5)) _ q200
     have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q201
     let q203 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q49
     let q204 := q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732295000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q188 + q204) _ q202
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q205
     have q208 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q194 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q157 q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q102 q188 q204 q45 q180))) q206
     have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q176 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q87 _ q193 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ _ q27
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q27)))
     have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q146 _ q209
     let q211 := q102 + q204
     let q212 := q211 + q157
     have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q210
     let q217 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q27
     let q218 := q217 + OAI.NumberTheory.HeckeWeil.Money.scale 5000 q30
     let q219 := q193 + q218
     let q220 := q219 + q176
     have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q220 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ q96 q139 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ _ q95 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057280000 _)))
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q221
     have q223 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q222 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ _ q212 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ q146 q220 q42 q143))
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q93 _ q94 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 1701411834604692317316873037158841057280000 q38))
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q224
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q220 _ q225
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q226
     let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (OAI.NumberTheory.HeckeWeil.Money.scale 3402823669209384634633746074317682114560000 q38 + q94)
     let q230 := q229 + q139
     have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q176 q219 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q89 q175 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q28)))
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q231
     let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
     let q234 := q233 + q175
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q234 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q218 _ q193 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q217 q30
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q30)))
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q230 _ q235
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q212 _ q236
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q78 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q135 _ q155 q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ _ q33
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q33)))
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q238
     let q240 := q193 + (q217 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q30)
     let q241 := q240 + q234
     let q242 := q241 + q230
     have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q239
     have q244 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q237 q243
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q78 _ q156 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q77 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 _)))
     have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q246
     have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 (log (Nat.cast m))
     have q249 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q76 _ q248
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q5)) _ q249
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q156 _ q250
     have q252 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q211 _ q251
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q252
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q247 q253
     let q262 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q5) + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (Nat.cast m)) + q76)
     let q263 := q156 + q262
     have q264 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949100868808209267627877518516850904672579543428 _ q102 q204 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949100868808209267627877518516850904672579543428 _ _ q83 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 11792485425645122451323247020547927368007679999653449999999999999999999999999999999999999999999999999999998949100868808209267627877518516850904672579543428 _)))
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q264
     let q266 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057280000 1 + q83
     let q267 := q266 + q204 + q263 + q242
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339428588 6931 q267
       (q211 + q263 + q242) 1 q265
     have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732295000 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394285880000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q269
     have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q270
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q271
     have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q272
     have q274 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q273
     let q275 := q266 + (q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 34028236692093846346337460743176821145599999998999999999999999999999999999999999999999999999999999999999996967760842485863399001042041905885056126018175000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q263 + q242
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339428588 10000 q267 q275 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q274
     have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394285885000 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732290000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q278
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q279
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q266 _ q280
     have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q281
     have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q282
     let q284 := q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394285885000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q285 := q266 + q284 + q263 + q242
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273173229 10000 q285 q275 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q283
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 q266 _ q284 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 _ _ q83 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057280000 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 _)))
     have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q242 _ q287
     let q289 := OAI.NumberTheory.HeckeWeil.Money.scale 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949104271631878477012512152262925222354694103428 1 + q83
     let q290 := q289 + q284 + q263
     have q291 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999848399101301218100450114661770035785273173229 6932 q285
       (q290 + q242) 1 q288
     have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999995000 _ q230 q241 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999995000 _ q139 q229 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999995000 _ q130 q138 _ q118)))
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105728000000000000 170141183460469231731687303715884105727999999995000 q58
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q295
     have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q296
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q297
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q298
     have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q299
     have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 170141183460469231731687303715884105728000000000000 q58
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q302
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q303
     have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q304
     have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q305
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105728000000000000 q59
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 q58) _ q308
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q229 _ q309
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q241 _ q310
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q311
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q175 q233 q54 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q90 _ _ q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q54)))
     let q315 := q97 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 q58)
     let q316 := q229 + q315
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q316 _ q314
     have q318 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q290 _ q317
     let q319 := q233 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q31 + q90)
     let q320 := q240 + q319
     let q321 := q320 + q316
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q321 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q263 q49 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q284 _ q289 q49
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q203 q80 _ q49 q189)))
     let q327 := q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483987610188511795116511983954283535049617725000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11794186837479727143640563893585086209064959999653399999999999999999999999999999999999999999999999999999998949102570220043872320194835389888063513636823428 1701411834604692317316873037158841057280000 1
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q83 _ q328
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q327 _ q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q330
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q321 _ q331
     have q333 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ q321 _ q38
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ q316 q320 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ q229 q315 q38 q224))) q332
     have q334 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394285885000 217780714829400616616559748756331655331840000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q335 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q334
     have q336 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q335
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q289 _ q336
     have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q263 _ q337
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q321 _ q338
     let q340 := q289 + (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394285885000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q263 + q321
     have q341 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 128 q340 (q289 + q327 + q263 + q321) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q339
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q341
     have q343 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q333 q342
     let q344 := q106 + q327
     let q345 := q344 + q263
     let q346 := q320 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q95 + q315)
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 340282366920938463463374607431768211456 (q345 + q346) q340 q39 q343
     have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q344 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q156 _ q262 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q155 q74 q135 q37
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q37)))
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q348
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483987610188511795116511983954283535049617725000 3402823669209384634633746074317682114560000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q351
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q352
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q353
     let q355 := q75 + q262
     have q356 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q355 _ q354
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q356
     let q358 := q106 + (q80 + (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732285000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     let q359 := q358 + q355
     have q360 := OAI.NumberTheory.HeckeWeil.Money.payScale 1701411834604692317316873037158841057280000 2 (q344 + q355 + q346) (q359 + q346) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q357
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q320 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ q96 q315 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ _ q95 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057280000 _)))
     have q362 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q361
     have q363 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q360 q362
     have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q218 _ q193 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ _ q217 q30
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q30)))
     let q366 := q96 + q315
     have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q365
     have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q367
     have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q319 _ q219 q31 (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q91 q233 q31
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q90 q31 q164)))
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q359 _ q369
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q50
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q218 _ q374
     let q376 := q233 + q91
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q375
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q366 _ q377
     have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q358 + (q75 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log q5) + q77))) _ q378
     have q387 := fun (q380 : 0 < q6) (q381 : 0 ≤ q5) => have q385 := (fun (q382 : @LE.le ℝ _ (Nat.cast m) 0) => have q383 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q381 q382 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q383 q380 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q385 :)
     have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q358 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q78 _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ _ q77 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 _)))
     let q392 := OAI.NumberTheory.HeckeWeil.Money.scale 5000 q50 + q218 + q376
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q392 + q366) _ q391
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999995000 5000 q58
     have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q394
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q97 _ q395
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q96 _ q396
     have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ q397
     let q399 := q358 + q79
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q399 _ q398
     have q408 := fun (q401 : 0 < q6) (q402 : @LE.le ℝ _ 0 (Nat.cast m)) => have q406 := (fun (q403 : q5 ≤ 0) => have q404 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q403 q402 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q404 q401 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q406 :)
     have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5000 5000 q27
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q30) _ q412
     have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 5000 q50) _ q413
     have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q414
     have q416 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ q415
     have q417 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q399 _ q416
     have q418 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999499999999999999999999999999999999999999999999999999999999998483991013012181004501146617700357852731732285000 5000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999995000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q418
     have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q80 _ q419
     have q421 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q420
     have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q79 _ q421
     let q423 := q88 + q376 + q99
     have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ q422
     have q425 := OAI.NumberTheory.HeckeWeil.Money.payScale 5000 1 (q399 + q423) (q107 + q423) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q424
     have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q99 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 q376 _ q88 q28 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 q233 q89 q91 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5000 q28)))
     have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q426
     have q428 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q425 q427
     have q437 := fun (q24 : q27 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q28) (q29 : q30 ≤ q31) (q32 : q28 = q30 + q33) (q34 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q35 : q40 ≤ q37) (q41 : q38 = q43) (q44 : q27 = q47) (q48 : q46 = q51) (q52 : q31 = log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q45) (q53 : q54 ≤ q49) (q55 : q54 = q37) (q56 : q58 ≤ q59) (q60 : q61 = q62) (q63 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) (q64 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q65 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q66 : log 1 = 0) (q67 : Nat.cast m ≤ q2) (q68 : q5 ≤ q57) (q69 : 0 ≤ q5) (q70 : @LE.le ℝ _ 0 (Nat.cast m)) (q71 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q72 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) =>
       have q116 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q115 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q72) :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q114 q122
       (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q71) :); have q124 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q116 q123 :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1701411834604692317316873037158841057280000 _) q132 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q66) :); have q149 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q60 :);
       have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q141 q148 q149 :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q152 q159 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q55) :);
       have q161 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q150 q160 :); have q162 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q133 q161 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q124 q162 :);
       have q185 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q52 :); have q186 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q184 q185 :); have q207 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q206
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q48) :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q213 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q44) :);
       have q215 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q207 q214 :); have q216 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q186 q215 :); have q228 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q223 q227
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q41) :); have q245 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q232 q244 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q28 _ q32) :);
       have q277 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q268 q276 q65 :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q286 q291 q64 :);
       have q293 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q277 q292 :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q294 q300 q63 :);
       have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q307 q312 q56 :); have q323 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q322 q53 :);
       have q324 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q313 q323 :); have q325 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q301 q324 :); have q326 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q293 q325 :);
       have q350 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q347 q349 q35 :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 _ _ q346 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1701411834604692317316873037158841057280000 _ _ q344 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1701411834604692317316873037158841057280000 q75 _ q262 _ q127))) q363 q34 :); have q371 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q370 q29 :);
       have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q364 q371 :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q350 q372 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q417 q428 q24 :);
       have q435 := (fun (q73 : 0 < q6) => have q255 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q73 :); have q256 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q255 :);
       have q257 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q243 q254 q256 :); have q258 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q245 q257 :); have q259 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q228 q258 :);
       have q260 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q216 q259 :); have q261 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q163 q260 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q387 q73 q69 :);
       have q389 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q388 q67 :); have q390 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5000 _ q359 _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q355 q358 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 5000 _ q262 q75 _ q250))) q379 q389 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q408 q73 q70 :);
       have q410 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q409 q68 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q400 q410 :); have q430 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q411 q429 :);
       have q431 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q390 q430 :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q373 q431 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q326 q432 :);
       have q434 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q261 q433 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q434 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q435 :)
     have q438 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q26
     have q439 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q440 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q36 q439
     have q441 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q25
     have q442 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q443 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q442 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q36 q36 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q36)))
     have q444 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q441 q443
     have q445 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q444 (Param.r_eq u.base)
     have q446 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q440 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q445)
     have q447 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q446
     have q448 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q449 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q25 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q448 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q25 q25 _ _ q441 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q25 99))
     have q450 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q451 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q449 q450
     have q452 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q451 (@And.left _ _ (@ParamV.P_bounds u))
     have q453 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q447 q452
     have q454 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 q453
     have q455 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
     have q456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
     have q457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q450 q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
     have q459 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q457 q458
     have q460 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q455 q459
     have q461 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q460
     have q462 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q461 (ell_eq u)
     have q463 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q454 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q462)
     have q464 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q446 q463
     have q465 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q453 q464
     let q467 := q2 * C
     let q468 := q9 + q467
     let q473 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q9
     let q474 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q467
     have q475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q474 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q9)
     have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q26) _ q475
     have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q467
     let q478 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q9
     have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q478 _ q477
     have q480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q26) _ q479
     have q481 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q476 q480
     have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q26)
     have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q478 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q467) _ q484
     have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q468
     let q487 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
     have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q487 _ q486
     have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q478 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q467) _ q488
     let q492 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q468
     let q493 := q492 + q487
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q478 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q467 + q493)
     have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q478 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q467) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q487 _ q492 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26))
     have q503 := fun (q466 : q468 = q468) (q469 : q26 < q468) (q470 : 0 < q26) (q471 : q467 ≤ 0) => have q482 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q466 :); have q483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q468))) q481 q482 :);
       have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q485 q489 q469 :); have q491 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q483 q490 :);
       have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q494 q495 q470 :); have q501 := (fun (q472 : q473 < q26) => have q497 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q9 q475)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q492 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))) q472 :); have q498 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q467 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q467 q479) (@OAI.NumberTheory.HeckeWeil.Money.payZero 2 _) q471) q497 :); have q499 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q496 q498 :);
       have q500 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q491 q499 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q500 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q501 :)
     have q504 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q468
     have q505 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul m (AV.e X)
     have q506 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm (Nat.cast m) q5
     have q507 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q505 q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q507 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
     have q509 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q6 q8
     have q510 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q508 q509
     have q511 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm C q2
     have q512 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q510 q511
     have q513 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q3 _ _ q512 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q2 q2
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q25 _) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q25 q2))
     let q517 := log q467
     let q518 := log (q25 ^ 100)
     let q519 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q517
     have q560 := fun (q553 : 0 < q9) (q554 : q6 ≤ 0) => have q558 := (fun (q555 : 0 ≤ q8) => have q556 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q555 q554 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q556 q553 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q558 :)
     have q567 := fun (q561 : q519 < q27) (q562 : 0 < q26) => have q565 := (fun (q563 : q26 ≤ q474) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q26 q27 q438 _ q474 q519
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q467 q517 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q467) 1) q562 q563) q561 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q565 :)
     have q575 := fun (q568 : 0 < q467) (q569 : 0 ≤ q2) => have q573 := (fun (q570 : C ≤ 0) => have q571 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q569 q570 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q571 q568 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q573 :)
     have q589 := fun (q582 : 0 < q9) (q583 : 0 ≤ q6) => have q587 := (fun (q584 : q8 ≤ 0) => have q585 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q584 q583 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q585 q582 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q587 :)
     have q598 := fun (q516 : log C ≤ q58 → q517 = q50 + log C → log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q40 ≤ q37 → q38 = q43 → q27 = q47 → q46 = q51 → q518 ≤ q45 → q54 ≤ q49 → q54 = q37 → q58 ≤ q59 → q61 = q62 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58 → OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → log 1 = 0 → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q518 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q49 → q519 < q27)
       (q520 : q468 = q468 → q26 < q468 → 0 < q467 → q474 < q26 → 0 < q9) (q521 : q468 = q468 → q26 < q468 → q474 < q26 → q26 ≤ q473) (q522 : (q27 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q28) → (q30 ≤ q31) → (q28 = q30 + q33) → (log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) → (q40 ≤ q37) → (q38 = q43) → (q27 = q47) → (q46 = q51) → (q31 = log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q45) → (q54 ≤ q49) → (q54 = q37) → (q58 ≤ q59) → (q61 = q62) → (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) → (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) → (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) → (log 1 = 0) → (Nat.cast m ≤ q2) → (q5 ≤ q57) → (0 ≤ q5) → (@LE.le ℝ _ 0 (Nat.cast m)) → log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 → OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 → q6 ≤ 0)
       (q523 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q524 : q40 ≤ q37) (q525 : q38 = q43)
       (q526 : q27 = q47) (q527 : 0 < q26) (q528 : q46 = q51) (q529 : q31 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q45) (q530 : q518 ≤ q45) (q531 : q54 ≤ q49) (q532 : q54 = q37) (q533 : q58 ≤ q59) (q534 : q61 = q62)
       (q535 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) (q536 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q537 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q538 : log 1 = 0) (q539 : Nat.cast m ≤ q2) (q540 : q8 ≤ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u) (q541 : q5 ≤ q57) (q542 : C ≤ q57) (q543 : q26 < q468)
       (q544 : 0 ≤ q2) (q545 : 0 ≤ q6) (q546 : 0 ≤ q5) (q547 : @LE.le ℝ _ 0 (Nat.cast m)) (q548 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q549 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q550 : q518 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q49) (q551 : q468 = q468) => have q596 := (fun (q552 : 0 < q467) => have q576 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q575 q552 q544 :);
       have q577 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q576 q542 :); have q578 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q552 :);
       have q579 := (q516 q577 q578 q523 q524 q525 q526 q528 q530 q531 q532 q533 q534 q535 q536 q537 q538 q548 q549 q550 :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q567 q579 q527 :);
       have q581 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q438 _ q473 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q9 q28 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) 1) q527 (q521 q551 q543 q580) :);
       have q590 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q589 (q520 q551 q543 q552 q580) q545 :); have q591 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q590 q540 :);
       have q592 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q520 q551 q543 q552 q580) :); have q593 := (q522 q581 q591 q592 q523 q524 q525 q526 q528 q529 q531 q532 q533 q534 q535 q536 q537 q538 q539 q541 q546 q547 q548 q549 :);
       have q594 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q560 (q520 q551 q543 q552 q580) q593 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q594 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q590) :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q596 :)
     let q619 := OAI.NumberTheory.HeckeWeil.Money.scale 1010000 q37
     let q620 := q619 + OAI.NumberTheory.HeckeWeil.Money.scale 343685190590147848098008353506085893570560000 (log 1)
     let q621 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q46
     let q622 := q621 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q50 + q217)
     let q623 := q620 + q622
     let q624 := OAI.NumberTheory.HeckeWeil.Money.scale 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 1 + q187
     have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 1000000 q49
     have q626 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q625
     have q627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q626
     have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q623 _ q627
     let q629 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q517 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)
     let q630 := OAI.NumberTheory.HeckeWeil.Money.scale 1010000 q54
     let q631 := OAI.NumberTheory.HeckeWeil.Money.scale 343685190590147848098008353506085893570560000 q38
     let q632 := OAI.NumberTheory.HeckeWeil.Money.scale 343685190590147848098008353506085893570560000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q631
     let q633 := q630 + q632
     let q634 := q629 + q633
     let q635 := OAI.NumberTheory.HeckeWeil.Money.scale 343685190590147848098008353506085893570560000 q42
     let q636 := q635 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 q518
     let q637 := OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357056000000000000 q59
     let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357056000000000000 q58
     let q639 := q637 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q638)
     let q640 := q636 + q639
     let q641 := q634 + q640
     have q642 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q641 _ q628
     let q643 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q49 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q644 := q624 + q643 + q623
     let q645 := OAI.NumberTheory.HeckeWeil.Money.scale 1010000 q49
     let q646 := q624 + (q645 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q623
     have q647 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 100 (q644 + q641) (q646 + q641) q49 q642
     have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q636 _ q639 q518 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q635 q518
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q518)))
     have q649 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q644 _ q648
     have q651 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q623 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570559999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q624 q643 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570559999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q187 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2382082055980314735167295898150681328337551359999306899999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 343685190590147848098008353506085893570559999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q652 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q518
     let q653 := q635 + q652
     let q654 := q634 + (q653 + q639)
     have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q651
     let q656 := OAI.NumberTheory.HeckeWeil.Money.scale 2382082055980314735167295898150681328337551359999306899999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 1 + q187
     let q657 := q656 + q643
     let q658 := q657 + q623
     let q659 := q658 + q654
     have q660 := OAI.NumberTheory.HeckeWeil.Money.payScale 34368519059014784809800835350608589357055999999990000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q659
       (q644 + q654) 1 q655
     have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34368519059014784809800835350608589357055999999990000 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q662 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q661
     have q663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q49) _ q662
     have q664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q656 _ q663
     have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q623 _ q664
     have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q654 _ q665
     have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 34368519059014784809800835350608589357055999999990000 1 q659
       (q656 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q49 + (OAI.NumberTheory.HeckeWeil.Money.scale 68737038118029569619601670701217178714111999999980000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q623 + q654) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q666
     have q670 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34368519059014784809800835350608589357055999999990000 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q638 _ q670
     have q672 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q671
     have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q653 _ q672
     have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ q673
     have q675 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q658 _ q674
     have q677 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q657 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q620 _ q622 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ _ q619 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 343685190590147848098008353506085893570560000 _)))
     let q678 := OAI.NumberTheory.HeckeWeil.Money.scale 68737038118029569619601670701217178714111999999980000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q638
     let q679 := q634 + (q653 + (q637 + q678))
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q679 _ q677
     have q682 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34368519059014784809800835350608589357056000000000000 _ _ q653 q59
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 34368519059014784809800835350608589357056000000000000 q138 q637 q678 q59 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34368519059014784809800835350608589357056000000000000 q59)))
     let q683 := q657 + (q619 + OAI.NumberTheory.HeckeWeil.Money.scale 687370381180295696196016707012171787141120000 (log 1) + q622)
     have q684 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q683 _ q682
     let q685 := q138 + q678
     let q686 := q653 + q685
     let q687 := q683 + (q634 + q686)
     have q688 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570560000 100000000 q687 (q683 + q679) q59 q684
     have q689 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q634 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q653 _ q685 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q635 _ q652 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 343685190590147848098008353506085893570560000 q42)))
     have q690 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q683 _ q689
     let q691 := OAI.NumberTheory.HeckeWeil.Money.scale 687370381180295696196016707012171787141120000 q42 + q652 + q685
     let q692 := q634 + q691
     have q693 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570560000 1 q687 (q683 + q692) q42 q690
     have q699 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1010000 q37
     have q700 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 687370381180295696196016707012171787141120000 (log 1)) _ q699
     have q701 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q622 _ q700
     have q702 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q657 _ q701
     have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q692 _ q702
     have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q691 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1010000 q633 _ q629 q54 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1010000 q630 _ q632 q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1010000 1010000 q54)))
     let q705 := q155 + OAI.NumberTheory.HeckeWeil.Money.scale 687370381180295696196016707012171787141120000 (log 1)
     have q706 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q657 + (q705 + q622)) _ q704
     let q708 := q705 + (q621 + (q193 + q217))
     have q709 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q708 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q643 q656 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q203 _ _ q49
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q49)))
     let q710 := OAI.NumberTheory.HeckeWeil.Money.scale 2020000 q54
     let q711 := q629 + (q710 + q632)
     let q712 := q711 + q691
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q709
     have q714 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q621 q50 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q193 _ q217 q50
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q50)))
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q657 _ q714
     have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q715
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q713 q716
     let q718 := q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q719 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q46
     have q720 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q193 + q217) _ q719
     have q721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ q720
     have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q656 + q718) _ q721
     have q723 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q722
     have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q708 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ q656 q718 q45 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q187 _ q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q45)))
     have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q726
     have q728 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q727 q723
     have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q621 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q217 _ q193 q27
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q27)))
     let q730 := OAI.NumberTheory.HeckeWeil.Money.scale 2382082055980314735167295898150681328337551359999306899999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q45 + q718
     have q731 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q730 _ q729
     have q732 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q731
     have q734 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q629 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ q632 q710 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 _ _ q631 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 343685190590147848098008353506085893570560000 _)))
     have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q734
     let q736 := OAI.NumberTheory.HeckeWeil.Money.scale 20000 q27
     let q737 := q730 + (q705 + (q621 + (q193 + q736)))
     have q738 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q735
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q711 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q653 _ q685 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q635 _ q652 q42
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 343685190590147848098008353506085893570560000 q42)))
     have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q739
     have q741 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q738 q740
     have q742 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 343685190590147848098008353506085893570560000 q38
     have q743 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q742
     have q744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q710 _ q743
     have q745 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q629 _ q744
     have q746 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q745
     have q747 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q746
     let q749 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 687370381180295696196016707012171787141120000 q38
     let q750 := q710 + q749
     have q751 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q517
     have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)) _ q751
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q750 _ q752
     have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q753
     have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q737 _ q754
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q705 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q621 q50 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q193 _ q736 q50
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q50)))
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q730 _ q756
     let q758 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q517 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log C)
     have q759 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q758 + q750 + q686) _ q757
     have q760 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q758 _ q750 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
     let q761 := q621 + (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q50 + q736)
     let q762 := q705 + q761
     let q763 := q730 + q762
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q763 _ q760
     have q765 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q759 q764
     have q772 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 2382082055980314735167295898150681328337551359999306899999999999999999999999999999999999999999999999999999787718375499258272060831258740403882743870724956548 1
     have q773 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q45) _ q772
     have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q718 _ q773
     have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ q774
     let q776 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q517 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log C)
     let q777 := q776 + q750
     let q778 := q777 + q686
     have q779 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q778 _ q775
     let q780 := OAI.NumberTheory.HeckeWeil.Money.scale 343685190590147848098008353506085893570560000 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q45
     let q781 := q780 + q718 + q762 + q778
     have q782 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570559999999899999999999999999999999999999999999999999999999999999999969372150555368384368897887568951649508565968108 6931 q781
       (q763 + q778) 1 q779
     have q783 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693721505553683843688978875689516495085659681080000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q784 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q783
     have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q784
     have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q785
     have q787 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ q786
     have q788 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q778 _ q787
     let q789 := q780 + (q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 6873703811802956961960167070121717871411199999997999999999999999999999999999999999999999999999999999999999387487690182144406598210492464988781337483534970000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q762 + q778
     have q790 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570559999999899999999999999999999999999999999999999999999999999999999969372150555368384368897887568951649508565968108 10000 q781 q789 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q788
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693721505553683843688978875689516495085659681080000 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853890000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q793 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q792
     have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q203 _ q793
     have q795 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q780 _ q794
     have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ q795
     have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q778 _ q796
     let q798 := q203 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693721505553683843688978875689516495085659681080000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q799 := q780 + q798 + q762 + q778
     have q800 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570559999999899999999999999999999999999999999999999999999999999999999969376618462846056290923161677547228625182385389 10000 q799 q789 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q797
     have q801 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 q780 _ q798 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 _)))
     have q802 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q778 _ q801
     let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787719062869639452356527454757110894915657866076548 1 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q45
     let q804 := q803 + q798 + q762
     have q805 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570559999999899999999999999999999999999999999999999999999999999999999969376618462846056290923161677547228625182385389 6932 q799
       (q804 + q778) 1 q802
     have q808 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34368519059014784809800835350608589357055999999990000 _ q686 q777 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 34368519059014784809800835350608589357055999999990000 _ q685 q653 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 34368519059014784809800835350608589357055999999990000 _ q678 q138 _ q671)))
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34368519059014784809800835350608589357056000000000000 34368519059014784809800835350608589357055999999990000 q58
     have q810 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q809
     have q811 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q810
     have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q653 _ q811
     have q813 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q812
     have q814 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q813
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34368519059014784809800835350608589357055999999990000 34368519059014784809800835350608589357056000000000000 q58
     have q817 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q816
     have q818 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q138 _ q817
     have q819 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q653 _ q818
     have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q819
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q820
     have q822 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 34368519059014784809800835350608589357056000000000000 q59
     have q823 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 q58) _ q822
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q653 _ q823
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q777 _ q824
     have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q825
     let q828 := q637 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 q58)
     let q829 := q653 + q828
     have q830 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q829 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1010000 _ q750 q776 q54 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1010000 q630 q710 q749 q54
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1010000 1010000 q54)))
     have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q804 _ q830
     have q832 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1010000 q798 _ q803 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1010000 q203 q645 _ q49
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1010000 q49)))
     let q833 := q776 + (q630 + q749)
     have q834 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q833 + q829) _ q832
     have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q828 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q652 q635 q518 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q518))
     have q840 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q839
     let q841 := q645 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693721505553683843688978875689516495085659681080000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q842 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q803 + q841 + q762) _ q840
     have q843 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q803 _ q841 q45 (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ q187 _ q45
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q45)))
     let q844 := q636 + q828
     let q845 := q833 + q844
     have q846 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q845 _ q843
     let q848 := q645 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693765497258079382613535420758765274080036712760000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q849 := q624 + q848
     let q850 := q849 + q762
     have q851 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q850 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 _ q833 q844 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ _ q776 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ q749 q630 q38 q743)))
     have q852 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q624 _ q848 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 _ _ q187 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787718719184448862208679356748757388829764295516548 343685190590147848098008353506085893570560000 _)))
     have q853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q845 _ q852
     have q854 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q851 q853
     let q855 := OAI.NumberTheory.HeckeWeil.Money.scale 2382425741170904883015393906504187414231121919999306799999999999999999999999999999999999999999999999999999787719062869639452356527454757110894915657866076548 1 + q187
     have q856 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693721505553683843688978875689516495085659681080000 43991704395538924556545069248778994377031680000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q857 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q856
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q645 _ q857
     have q859 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q855 _ q858
     have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q762 _ q859
     have q861 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q845 _ q860
     let q862 := q855 + q841 + q762 + q845
     have q863 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570560000 128 q862 (q855 + q848 + q762 + q845) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q861
     have q864 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q863
     have q865 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q854 q864
     let q866 := q776 + (q630 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q631)) + q844
     have q867 := OAI.NumberTheory.HeckeWeil.Money.payScale 1010000 340282366920938463463374607431768211456 (q850 + q866) q862 q39 q865
     have q870 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q849 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 q620 _ q761 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ _ q619 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 343685190590147848098008353506085893570560000 343685190590147848098008353506085893570560000 _)))
     have q871 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q870
     have q872 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693765497258079382613535420758765274080036712760000 687370381180295696196016707012171787141120000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q873 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q872
     have q874 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q645 _ q873
     have q875 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q874
     let q876 := q620 + q761
     have q877 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q876 _ q875
     have q878 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q866 _ q877
     let q879 := q624 + (q645 + (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853880000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     let q880 := q879 + q876
     have q881 := OAI.NumberTheory.HeckeWeil.Money.payScale 343685190590147848098008353506085893570560000 2 (q849 + q876 + q866) (q880 + q866) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q878
     have q882 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q776 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 343685190590147848098008353506085893570560000 _ q632 q630 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 343685190590147848098008353506085893570560000 _ _ q631 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 343685190590147848098008353506085893570560000 _)))
     have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q844 _ q882
     have q884 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q880 _ q883
     have q885 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q881 q884
     have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log C)
     have q888 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q517) _ q887
     have q889 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q633 _ q888
     have q890 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q844 _ q889
     have q891 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q880 _ q890
     have q892 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 34368519059014784809800835350608589357055999999990000 10000 q58
     have q893 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q892
     have q894 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q637 _ q893
     have q895 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q636 _ q894
     let q896 := q758 + q633
     have q897 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q896 _ q895
     have q898 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q880 _ q897
     have q900 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 q27
     have q901 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 q50) _ q900
     have q902 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q621 _ q901
     have q903 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q620 _ q902
     have q904 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q879 _ q903
     let q905 := q896 + q640
     have q906 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q905 _ q904
     have q907 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3436851905901478480980083535060858935705599999998999999999999999999999999999999999999999999999999999999999693766184628460562909231616775472286251823853880000 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q908 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 34368519059014784809800835350608589357055999999990000
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q907
     have q909 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q645 _ q908
     have q910 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q624 _ q909
     have q911 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q623 _ q910
     have q912 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q905 _ q911
     have q913 := OAI.NumberTheory.HeckeWeil.Money.payScale 10000 1 (q879 + q623 + q905) (q646 + q905) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q912
     have q914 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q633 _ q752
     have q915 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q640 _ q914
     have q916 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q646 _ q915
     have q917 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q913 q916
     have q926 := fun (q599 : log C ≤ q58) (q600 : q517 = q50 + log C) (q601 : log 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q602 : q40 ≤ q37) (q603 : q38 = q43) (q604 : q27 = q47) (q605 : q46 = q51) (q606 : q518 ≤ q45) (q607 : q54 ≤ q49) (q608 : q54 = q37) (q609 : q58 ≤ q59) (q610 : q61 = q62)
       (q611 : log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q58) (q612 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q613 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q614 : log 1 = 0) (q615 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q616 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q617 : q518 = OAI.NumberTheory.HeckeWeil.Money.scale 100 q49) => have q650 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q647 q649 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q617) :);
       have q668 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q660 q667 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q616) :); have q669 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q650 q668 :);
       have q676 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q666 q675 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q615) :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 343685190590147848098008353506085893570560000 _) q680 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q614) :); have q694 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q610 :);
       have q695 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q688 q693 q694 :); have q696 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q681 q695 :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q676 q696 :);
       have q698 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q669 q697 :); have q707 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q703 q706 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q608) :);
       have q724 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q717 q723 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q605) :); have q725 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q707 q724 :);
       have q733 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q728 q732 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q604) :); have q748 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q741 q747
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q603) :); have q766 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q600 :); have q767 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q755 q765 q766 :);
       have q768 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q748 q767 :); have q769 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q733 q768 :); have q770 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q725 q769 :);
       have q771 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q698 q770 :); have q791 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q782 q790 q613 :);
       have q806 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q800 q805 q612 :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q791 q806 :);
       have q815 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q808 q814 q611 :); have q827 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q821 q826 q609 :);
       have q835 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q831 q834 q607 :); have q836 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q827 q835 :); have q837 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q815 q836 :);
       have q838 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q807 q837 :); have q847 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q842 q846 q606 :); have q868 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q867
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1010000 q850 _ q866 q37 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1010000 q762 _ q849 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1010000 q705 _ q761 q37 q700))) q602 :);
       have q869 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q847 q868 :); have q886 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q871 q885 q601 :);
       have q899 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q891 q898 q599 :); have q924 := (fun (q618 : q27 ≤ q519) => have q918 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q906 q917 q618 :);
       have q919 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q899 q918 :); have q920 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q886 q919 :); have q921 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q869 q920 :);
       have q922 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q838 q921 :); have q923 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q771 q922 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q923 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q924 :)
     have q927 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q926
     have q933 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q473 q474 q9
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))
     have q934 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q467
     have q935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q934
     have q936 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ q935
     have q937 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q933 q936
     have q940 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)
     have q941 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q473 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q467) _ q940
     have q942 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q473 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q467) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q487 q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q468))
     let q945 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q468 + q487
     have q946 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q473 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q467 + q945)
     have q947 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q467
     have q948 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q947
     have q949 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q945 _ q948
     have q952 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q473 q474 q9
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))
     have q953 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (OAI.NumberTheory.HeckeWeil.Money.scale 1 q9 + q474 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26))
     have q960 := fun (q928 : q468 = q468) (q929 : q26 < q468) (q930 : 0 < q467) (q931 : q474 < q26) => have q938 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q928 :); have q939 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q468))) q937 q938 :);
       have q943 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q941 q942 q929 :); have q944 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q939 q943 :);
       have q950 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q946 q949 q930 :); have q951 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q467
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q945 q467 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q474 _ q473 q467 q477))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q945 _ _ q26
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q487 _ _ q26 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26))) q931 :); have q958 := (fun (q932 : q9 ≤ 0) =>
       have q954 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q952 q953 q932 :); have q955 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q951 q954 :); have q956 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q950 q955 :);
       have q957 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q944 q956 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q957 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q958 :)
     have q961 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q960
     have q972 := fun (q962 : q468 = q468) (q963 : q26 < q468) (q964 : q474 < q26) => have q966 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 2 _ _ _ q468 q468
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q492 _ q468 q486)) q481 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q468 q468 q962))
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 1 _ _ _ q26 q468 q485 q489 q963) :); have q970 := (fun (q965 : q473 < q26) => have q967 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q9 q475)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q492 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))) q965 :); have q968 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q474 q26
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q467 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q493 q467 q479)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q493 _ _ q26
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q487 _ q492 q26 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26))) q964) q967 :); have q969 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q966 q968 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q969 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q970 :)
     have q973 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q972
     have q974 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q975 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q974 2
     have q981 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30715692 2500 1
     have q982 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 44320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q981
     have q988 := fun (q976 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q977 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q979 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30718192 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 4432 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 44320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 44320000 _))) q976 :); have q980 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 44310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44330000 44310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 4431 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 30715692 _))) q977 :); have q986 := (fun
       (q978 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q983 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 2500 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 44320000 10000 _))) q982 q978 :);
       have q984 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q980 q983 :); have q985 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q979 q984 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q985 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q986 :)
     have q989 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q988 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q990 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q975 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q989
     have q991 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q37
     have q1001 := fun (q992 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q993 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q995 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q992 :); have q996 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q993 :); have q999 := (fun (q994 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q997 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q996 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q994) :);
       have q998 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q995 q997 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q998 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q999 :)
     have q1002 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1001 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q1003 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q1004 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q1005 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q1006 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q1007 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1006 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q1008 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q1004 q1007
     have q1009 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1008 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q1010 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1003 q1009
     have q1011 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q1010
     have q1012 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q36
     have q1013 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1011 q1012
     have q1014 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1013 (Param.t_big u.base)
     have q1015 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q1014
     have q1016 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q1002 q1015
     have q1017 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q991 128 q1016
     have q1018 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1016
     have q1019 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q464
     have q1020 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)
     have q1021 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q1020 q453
     have q1022 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1021
     have q1023 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q447 q452
     have q1024 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q440 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q445)
     have q1025 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q36 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1026 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q1025 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q439)
     have q1027 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q57 _ q57 q1011
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q57)) (@ParamV.y_big u))
     have q1028 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q57
     have q1029 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
     have q1030 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have q1031 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
     have q1032 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
     have q1033 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
     have q1034 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1032 q1033
     have q1035 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q1036 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q1037 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1035 q1036
     have q1038 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1034 q1037
     have q1039 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1031 q1038
     have q1040 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1039
     have q1041 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
     have q1042 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1040 q1041
     have q1043 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q1004 q1042
     have q1044 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q1045 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1043 q1044
     have q1046 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1030 q1045
     have q1047 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q1029 q1046
     have q1048 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q1012 q1047
     have q1049 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q1028 q1048
     have q1050 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1049 (ParamV.y_small u)
     have q1051 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1027 q1050
     have q1052 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q1012
     have q1053 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q1052
     have q1054 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
     have q1055 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q1054 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1055 hm
     have q1057 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q1058 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1057 q450
     have q1059 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q1058
     have q1060 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1059 hp
     have q1061 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) q1028
     have q1062 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q1061 he
     have q1063 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
     have q1064 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q507
     have q1065 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5)
     have q1066 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q1054
     have q1067 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q1068 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q25 100
     have q1077 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q467) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
     have q1078 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ q1077
     have q1079 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q467
     have q1080 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ q1079
     have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q468 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q26) _ q1080
     have q1082 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1078 q1081
     let q1085 := q473 + q474
     have q1086 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1085 _ q940
     have q1087 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1085 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q487 q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q468))
     have q1094 := fun (q1072 : q468 = q468) (q1073 : q26 < q468) (q1074 : 0 < q26) (q1075 : q467 ≤ 0) => have q1083 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1072 :);
       have q1084 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q468 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q468
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q468))) q1082 q1083 :); have q1088 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1086 q1087 q1073 :);
       have q1089 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1084 q1088 :); have q1092 := (fun (q1076 : q9 ≤ 0) => have q1090 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q26
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q945 _ q1085 q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q487 _ _ q26 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26))) q1074)
       (@OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q467 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q1085 _ q467 q1080) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q1075)
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q9 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q9 q1077) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q1076)) :);
       have q1091 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1089 q1090 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1091 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1092 :)
     have q1102 := fun (q1 : ¬cost + C * q2 ≤ q3) => have q514 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q513 q1 :); have q515 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q514 :);
       have q1069 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q598 q927 q961 q973 (@OAI.NumberTheory.HeckeWeil.Money.protectCut _ q437) q990 q1017 q1018
       (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q465) q465 q1019 q1022 q1023 q1024 q1026 q1051 q1053 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q57 (@exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q57 _ q57 q1011 q1028)
       (@ParamV.y_big u))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q1056 q1060 q1062 hc q515 q1063 q1064 q1065 q1066 (@log_exp _) q1067 q1068 q504 :);
       have q1070 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q503 q504 q515 q465 q1069 :); have q1071 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q438 _ q473 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q9 q28
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) 1) q465 q1070 :); have q1095 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1094 q504 q515 q465 q1069 :);
       have q1096 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q589 q1095 q1064 :); have q1097 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q1096 q1060 :);
       have q1098 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q1095 :); have q1099 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q437 q1071 q1097 q1098 q990 q1017 q1018
       (@OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q465) q1019 q1022 q1024 q1026 q1051 q1053 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q57 (@exp_pos _) (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q57 _ q57 q1011 q1028) (@ParamV.y_big u))) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q1056 q1062 q1065 q1066
       (@log_exp _) q1067 :); have q1100 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q23 q1099 q1095 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q1100 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q1096) :)
     exact Classical.byContradiction q1102)
  · intro e _ x _
    rw [X.fee_smul]
    have t : (World.fin e).v c = (p.val : ℝ)⁻¹ ^ (m * X.e) := by
      dsimp [c]
      rw [map_pow, World.v_p]
    rw [t]
    exact mul_le_of_le_one_right (by positivity) (hf.fin _ _)

end SAV.Approx
