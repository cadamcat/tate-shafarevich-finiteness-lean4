-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Limit
public import OAI.NumberTheory.ShaFiniteness.Thermal.Shear.Compare
public import OAI.NumberTheory.ShaFiniteness.Thermal.Path.Box

/-!
## Coherence across scales

Train a track at each scale by sampling exact minimum routes.
Shear all of them (fixed loom, independent of scale), telescope once,
then unshear paying just two interleaving errors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ)

lemma Q_out {X} (bx : Boxed p X) {c} (hc : 0 < c) {z} (hz : z ∉ strip p) :
    r.Q n c 1 z (X z) = 0 := by
  rcases outside hz with h|h
  · rw [bx.lo h, r.Q_low n hc (by linarith [M_pos p])]
  · rw [bx.hi h, r.Q_high n _ (by linarith [M_pos p])]

/-- Trained at the k-th scale. -/
def model (k : ℕ) := train p (r.route_anti n (scale_pos k))

lemma model_box (k) : Boxed p (r.model n k) := train_box ..

lemma model_in (k) {z} (hz : z ∈ strip p) :
    r.Q n (scale k) 1 z (r.model n k z) ≤ r.q n (scale k) z + 4 * δ p := by
  rw [model, train_in _ _ hz]
  apply (r.Q_lip n _ _ _ (snap p z * δ p) _).trans
  rw [← q_route]
  have h := r.q_lip n (scale_pos k) (snap p z * δ p) z
  rw [abs_sub_comm] at h
  linarith [snap_err p z]

lemma model_loss {k} (hk : k ≤ steps p) :
    r.loss n (r.model n k) (scale k) 1 ≤ 1/p.P^800 := by
  have hc := scale_pos k
  have iq : IntegrableOn (r.q n (scale k)) (strip p) :=
    (r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc
  have ic : IntegrableOn (fun _ => 4 * δ p) (strip p) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  rw [loss, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ => r.Q_out n (r.model_box n k) hc)]
  apply (setIntegral_mono_on
    ((r.Q_sorts n hc one_pos).integrable _).integrableOn
    (iq.add ic) measurableSet_Icc (fun _ hz => r.model_in n k hz)).trans
  rw [integral_add' iq ic, strip_const]
  change r.bill n _ + _ ≤ _
  refine (add_le_add_left (r.bill_small n ⟨k,Nat.lt_succ_of_le hk⟩) _).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q3 := 1 / Param.P p ^ 850 + 4 * M p * (4 * δ p)
   let q4 : ℝ := Nat.cast p.t
   let q5 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q4
   let q6 := HeckeWeil.Money.scale 5200 q5
   let q7 := HeckeWeil.Money.scale 5 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6
   let q8 : ℝ := Nat.cast (Param.r p)
   let q9 := q8 ^ 100
   let q10 := log q9
   let q11 := HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 4252 q10
   let q12 := q7 + q11
   let q13 := q9 ^ 800
   let q14 := q13⁻¹
   let q15 := log q14
   let q16 := q9 ^ 850
   let q17 := HeckeWeil.Money.scale 5 (log q16)
   let q18 := HeckeWeil.Money.scale 5 q15 + q17
   let q19 := log q8
   let q20 := log q13
   let q21 := HeckeWeil.Money.scale 4 q20
   have q22 := HeckeWeil.Money.payLeft _ _ _ q21 _ (HeckeWeil.Money.payLeaf 0 5200 q19)
   have q23 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q22)
   let q24 := q16⁻¹
   let q25 := q9 ^ 1000
   let q26 := log q25
   let q27 := HeckeWeil.Money.scale 1 q26
   let q28 := q25⁻¹
   let q29 := log q28
   let q30 := log (q9 ^ 2)
   let q31 := HeckeWeil.Money.scale 1 q30
   let q32 := HeckeWeil.Money.scale 1 q29 + q31
   let q33 := HeckeWeil.Money.scale 5 (log q24) + q27 + q32
   let q34 := q28 * q9 ^ 2
   let q35 := log q34
   let q36 := HeckeWeil.Money.scale 1 q35
   let q37 := HeckeWeil.Money.NormLemma.qp 15 0 * q34
   let q38 := log q37
   let q39 := q36 + HeckeWeil.Money.scale 1 q38
   let q40 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q4)
   let q41 := HeckeWeil.Money.scale 5200 q40
   let q42 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q41
   let q43 := q39 + q42
   let q44 := q33 + q43
   let q45 := HeckeWeil.Money.scale 0 q19
   let q46 := q45 + q21
   let q47 := q46 + q18
   let q48 := HeckeWeil.Money.scale 5200 q19 + q21
   have q49 := HeckeWeil.Money.payScale 52 100 (q12 + q47 + q44) (q12 + (q48 + q18) + q44) q19 (HeckeWeil.Money.payLeft _ _ _ q44 _ q23)
   have q50 := HeckeWeil.Money.payLeft _ _ _ q47 _ (@HeckeWeil.Money.payRight 52 q11 _ q7 q10 (@HeckeWeil.Money.payRight 52 _ _ _ q10 (@HeckeWeil.Money.payLeaf 4252 52 q10)))
   have q51 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 100)
   have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ q49 (HeckeWeil.Money.payLeft _ _ _ q44 _ q50) q51
   let q53 := q7 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 4304 q10)
   have q54 := HeckeWeil.Money.payRight _ _ _ q53 _ (@HeckeWeil.Money.payLeft 4 _ q46 q18 q20 (@HeckeWeil.Money.payRight 4 _ q21 q45 q20 (@HeckeWeil.Money.payLeaf 0 4 q20)))
   let q55 := HeckeWeil.Money.scale 0 q20
   let q56 := q45 + q55
   let q57 := q56 + q18
   have q58 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 4304 3200 q10)
   have q59 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q58)
   let q60 := q7 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 7504 q10)
   have q61 := HeckeWeil.Money.payScale 4 800 (q53 + q57 + q44) (q60 + q57 + q44) q10 (HeckeWeil.Money.payLeft _ _ _ q44 _ q59)
   have q62 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q9 800)
   have q63 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q54) q61 q62
   have q64 := HeckeWeil.Money.payRight _ _ _ q45 _ (HeckeWeil.Money.payLeaf 0 4 q20)
   have q65 := HeckeWeil.Money.payRight _ _ _ q60 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q64)
   have q66 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q65)
   have q67 := HeckeWeil.Money.payRight _ _ _ q60 _ (@HeckeWeil.Money.payRight 4 q18 _ q46 q15 (@HeckeWeil.Money.payLeft 4 _ _ q17 q15 (@HeckeWeil.Money.payLeaf 5 4 q15)))
   have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ q66 (HeckeWeil.Money.payLeft _ _ _ q44 _ q67) (@HeckeWeil.Money.flipEq q15 _ (@log_inv q13))
   let q69 := HeckeWeil.Money.scale 9 q15
   let q70 := q69 + q17
   let q71 := q46 + q70
   have q72 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 3254 4250 q10)
   have q73 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q72)
   let q74 := q7 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 3254 q10)
   let q75 := q74 + q71
   have q76 := HeckeWeil.Money.payScale 5 850 (q75 + q44) (q60 + q71 + q44) q10 (HeckeWeil.Money.payLeft _ _ _ q44 _ q73)
   have q77 := HeckeWeil.Money.payRight _ _ _ q74 _ (@HeckeWeil.Money.payRight 5 q70 _ q46 _ (@HeckeWeil.Money.payRight 5 q17 _ q69 _ (@HeckeWeil.Money.payLeaf 5 5 _)))
   have q78 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q9 850)
   have q79 := HeckeWeil.Money.payLe _ _ _ _ _ _ q76 (HeckeWeil.Money.payLeft _ _ _ q44 _ q77) q78
   have q80 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q52 q63) (HeckeWeil.Money.stepLL _ _ _ q68 q79)
   have q81 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeaf 0 5 (log q24))
   have q82 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q81)
   have q83 := HeckeWeil.Money.payRight _ _ _ (q74 + (q46 + (q69 + HeckeWeil.Money.scale 10 (log q16)))) _ q82
   have q84 := HeckeWeil.Money.payLe _ _ _ _ _ _ q83 (@HeckeWeil.Money.payNeg 5 _ _ _ (@HeckeWeil.Money.payLeft 5 q75 _ _ _ q77)) (@HeckeWeil.Money.weakenEq _ _ (@log_inv q16))
   let q85 := HeckeWeil.Money.scale 0 (log q24)
   have q86 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeaf 0 1 q26)
   have q87 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q86)
   have q88 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 3254 1000 q10)
   have q89 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payRight _ _ _ q7 _ q88)
   let q90 := q85 + HeckeWeil.Money.scale 0 q26 + q32 + q43
   let q91 := q7 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 4254 q10) + q71
   have q92 := HeckeWeil.Money.payScale 1 1000 (q75 + q90) (q91 + q90) q10 (HeckeWeil.Money.payLeft _ _ _ q90 _ q89)
   have q93 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q9 1000)
   have q94 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q75 _ q87) q92 q93
   let q95 := q85 + q27
   have q96 := HeckeWeil.Money.payRight _ _ _ q95 _ (@HeckeWeil.Money.payLeft 1 _ _ q31 q29 (@HeckeWeil.Money.payLeaf 1 1 q29))
   have q97 := HeckeWeil.Money.payRight _ _ _ q91 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q96)
   have q98 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1 _ _ q26 (@HeckeWeil.Money.payRight 1 q90 _ q91 q26 q87)) q97 (@HeckeWeil.Money.flipEq q29 _ (@log_inv q25))
   have q99 := HeckeWeil.Money.payLeft _ _ _ q71 _ (@HeckeWeil.Money.payRight 2 q11 _ q7 q10 (@HeckeWeil.Money.payRight 2 _ _ _ q10 (@HeckeWeil.Money.payLeaf 4252 2 q10)))
   let q100 := HeckeWeil.Money.scale 2 q29
   let q101 := q95 + (q100 + q31) + q43
   let q102 := q12 + q71
   have q103 := HeckeWeil.Money.payScale 1 2 (q102 + q101) (q91 + q101) q10 (HeckeWeil.Money.payLeft _ _ _ q101 _ q99)
   have q104 := HeckeWeil.Money.payLeft _ _ _ q43 _ (@HeckeWeil.Money.payRight 1 _ _ q95 q30 (@HeckeWeil.Money.payRight 1 q31 _ q100 q30 (@HeckeWeil.Money.payLeaf 1 1 q30)))
   have q105 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q9 2)
   have q106 := HeckeWeil.Money.payLe _ _ _ _ _ _ q103 (HeckeWeil.Money.payRight _ _ _ q102 _ q104) q105
   have q107 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q84 q94) (HeckeWeil.Money.stepLL _ _ _ q98 q106)
   have q108 := HeckeWeil.Money.payLeft _ _ _ q71 _ (@HeckeWeil.Money.payRight 1 q11 _ q7 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   let q109 := q95 + (q100 + HeckeWeil.Money.scale 2 q30)
   let q110 := q109 + q43
   have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.payLeft _ _ _ q110 _ q108) (HeckeWeil.Money.flipEq _ _ log_one)
   have q112 := HeckeWeil.Money.payLeft _ _ _ q71 _ (@HeckeWeil.Money.payLeft 4 _ q7 q11 _ (@HeckeWeil.Money.payLeft 4 _ _ q6 _ (@HeckeWeil.Money.payLeaf 1 4 _)))
   let q113 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6 + q11
   let q114 := q113 + q71
   have q115 := HeckeWeil.Money.payScale 1 4 (q114 + q110) (q102 + q110) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q110 _ q112)
   have q116 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q115 (HeckeWeil.Money.payLeft _ _ _ q110 _ q108)
   have q117 := HeckeWeil.Money.payRight _ _ _ q109 _ (@HeckeWeil.Money.payRight 1 q42 _ q39 _ (@HeckeWeil.Money.payLeft 1 _ _ q41 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q118 := HeckeWeil.Money.payLe _ _ _ _ _ _ q116 (HeckeWeil.Money.payRight _ _ _ q114 _ q117) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl))
   have q119 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 5200 q5)
   have q120 := HeckeWeil.Money.payLeft _ _ _ q71 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q119)
   have q121 := HeckeWeil.Money.payLeft _ _ _ (q109 + (q39 + (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q41))) _ q120
   have q122 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 5200 5200 q40)
   have q123 := HeckeWeil.Money.payRight _ _ _ q109 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q122)
   let q124 := HeckeWeil.Money.scale 0 q5
   let q125 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q124 + q11
   let q126 := q125 + q71
   have q127 := HeckeWeil.Money.NormLemma.ticomm q4 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q128 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q129 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128)
   have q130 := HeckeWeil.Money.payLe _ _ _ _ _ _ q121 (HeckeWeil.Money.payRight _ _ _ q126 _ q123) q129
   let q131 := q39 + (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 10400 q40)
   have q132 := HeckeWeil.Money.payLeft _ _ _ q131 _ (@HeckeWeil.Money.payRight 1 _ _ q95 q30 (@HeckeWeil.Money.payRight 1 q31 _ q100 q30 (@HeckeWeil.Money.payLeaf 1 1 q30)))
   have q133 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q126 q29 (@HeckeWeil.Money.payLeft 1 _ _ _ q29 q96)) (HeckeWeil.Money.payRight _ _ _ q126 _ q132)
   let q134 := q95 + q32
   have q135 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q38) _ (HeckeWeil.Money.payLeaf 1 1 q35)
   have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 10400 q40) _ q135
   have q137 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q136)
   have q138 := HeckeWeil.Money.DB.rpPos _ q4 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q139 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q4)
   have q140 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q139
   have q141 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q140
   have q142 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q141
   have q143 := HeckeWeil.Money.Translate.yes _ _ q142 (Param.r_eq p)
   have q144 := HeckeWeil.Money.stepTL _ _ _ q138 (HeckeWeil.Money.flipEq _ _ q143)
   have q145 := HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.DB.evenPos _ 100 q144)
   have q146 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q25) q145
   have q147 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.evenPos _ 100 q144)
   have q148 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q146 q147)
   have q149 := HeckeWeil.Money.payLe _ _ _ _ _ _ q133 q137 (HeckeWeil.Money.flipEq _ _ q148)
   have q150 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q111 q118) (HeckeWeil.Money.stepLL _ _ _ q130 q149)
   have q151 := HeckeWeil.Money.payLeaf 1 1 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   have q152 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10400 q40) _ q151
   have q153 := HeckeWeil.Money.payRight _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q152)
   have q154 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q126 _ q153) q137
   have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 10400 q40) _ (@HeckeWeil.Money.payRight 1 _ _ q36 q38 (@HeckeWeil.Money.payLeaf 1 1 q38))
   have q156 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q155)
   have q157 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q34) (HeckeWeil.Money.DB.mulPP _ _ q146 q147)
   have q158 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q157)
   have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 5200 5200 q40)
   have q160 := HeckeWeil.Money.payRight _ _ _ (q36 + HeckeWeil.Money.scale 2 q38) _ q159
   have q161 := HeckeWeil.Money.payRight _ _ _ q126 _ (HeckeWeil.Money.payRight _ _ _ q134 _ q160)
   have q162 := HeckeWeil.Money.DB.logPosLe _ _ q138 (HeckeWeil.Money.flipEq _ _ q143)
   have q163 := HeckeWeil.Money.payLe _ _ _ _ _ _ q161 (@HeckeWeil.Money.payLeft 5200 q126 _ _ q19 (@HeckeWeil.Money.payRight 5200 q71 _ q125 q19 (@HeckeWeil.Money.payLeft 5200 q46 q48 q70 q19 q22))) q162
   have q164 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q154 q156 q158) q163
   have q173 := fun (q165 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q166 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q168 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q165 :); have q169 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q166 :);
     have q172 := (fun (q167 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q170 := (HeckeWeil.Money.stepTL _ _ _ q169 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q167) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q168 q170) :) :); (HeckeWeil.Money.refuteLe _ _ q172 :)
   have q174 := HeckeWeil.Money.protectCut _ q173 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q175 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q176 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q177 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q176
   have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ q177 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q179 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q178
   have q180 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q179) (HeckeWeil.Money.NormLemma.rr q4)
   have q181 := HeckeWeil.Money.Translate.yes _ _ q180 (Param.t_big p)
   have q182 := HeckeWeil.Money.DB.mulPP _ _ q174 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q181)
   let q183 := q36 + HeckeWeil.Money.scale 2 q38 + q42
   let q184 := q134 + q183
   have q185 := HeckeWeil.Money.payZero 5200 (q125 + (q48 + q70) + q184)
   have q186 := HeckeWeil.Money.payLeft _ _ _ (q48 + q70) _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q119)
   have q187 := HeckeWeil.Money.payLt _ _ _ _ _ _ q185 (HeckeWeil.Money.payLeft _ _ _ q184 _ q186) q182
   have q188 := HeckeWeil.Money.payRight _ _ _ q113 _ (@HeckeWeil.Money.payRight 5 _ q70 q48 q15 (@HeckeWeil.Money.payLeft 5 _ q69 q17 q15 (@HeckeWeil.Money.payLeaf 4 5 q15)))
   let q189 := q48 + (HeckeWeil.Money.scale 4 q15 + q17)
   have q190 := HeckeWeil.Money.payLeaf 1 5 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q191 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q190)
   have q192 := HeckeWeil.Money.payLeft _ _ _ q184 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q191)
   let q193 := HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6 + q11 + q189
   have q194 := HeckeWeil.Money.payScale 5 1 (q113 + q189 + q184) (q193 + q184) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q192
   have q195 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q194 (@HeckeWeil.Money.payRight 5 q184 _ q193 _ (@HeckeWeil.Money.payLeft 5 q134 q33 q183 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q81)))
   have q196 := HeckeWeil.Money.DB.evenPos _ 800 (HeckeWeil.Money.DB.evenPos _ 100 q144)
   have q197 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q13) q196
   let q199 := q24 + q37
   let q202 := HeckeWeil.Money.scale 2 q37
   let q204 := HeckeWeil.Money.scale 2 q24
   have q205 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q199 + HeckeWeil.Money.scale 2 q14) _ (@HeckeWeil.Money.payLeft 2 q204 _ q202 q24 (@HeckeWeil.Money.payLeaf 2 2 q24))
   let q206 := HeckeWeil.Money.scale 4 q24
   have q207 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeaf 2 2 q37)
   have q208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q199 + HeckeWeil.Money.scale 2 q14) _ q207
   have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q199) _ (HeckeWeil.Money.payLeaf 0 2 q14)
   have q211 := HeckeWeil.Money.payRight _ _ _ (q206 + HeckeWeil.Money.scale 4 q37) _ q210
   have q212 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q14) _ (HeckeWeil.Money.payLeaf 0 2 q199)
   have q213 := HeckeWeil.Money.payRight _ _ _ (q206 + HeckeWeil.Money.scale 4 q37) _ q212
   let q215 := q206 + q202
   let q216 := HeckeWeil.Money.scale 2 q199
   let q217 := q216 + HeckeWeil.Money.scale 0 q14
   have q218 := HeckeWeil.Money.payScale 1 2 (q215 + q217) (q206 + HeckeWeil.Money.scale 4 q37 + q217) q37 (@HeckeWeil.Money.payLeft 2 _ _ _ q37 q207)
   have q219 := HeckeWeil.Money.payRight _ _ _ q215 _ (@HeckeWeil.Money.payRight 1 _ _ q216 q14 (@HeckeWeil.Money.payLeaf 0 1 q14))
   let q220 := q216 + HeckeWeil.Money.scale 1 q14
   have q221 := HeckeWeil.Money.payScale 1 2 (q204 + q202 + q220) (q215 + q220) q24 (@HeckeWeil.Money.payLeft 2 _ q215 _ q24 (@HeckeWeil.Money.payLeft 2 q204 q206 q202 q24 (@HeckeWeil.Money.payLeaf 2 2 q24)))
   have q226 := fun (q198 : q199 = q199) (q200 : q14 < q199) (q201 : q202 ≤ q14) => have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q199 (@HeckeWeil.Money.payLeft 2 _ _ _ q199
     (@HeckeWeil.Money.payLeaf 0 2 q199))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q208) (HeckeWeil.Money.weakenEq _ _ q198) :); have q214 := (HeckeWeil.Money.stepLT _ _ _ q209 (HeckeWeil.Money.payLt _ _ _ _ _ _ q211 q213 q200) :);
     have q225 := (fun (q203 : q204 < q14) => have q222 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q221 (@HeckeWeil.Money.payRight 1 q220 _ _ q14 (@HeckeWeil.Money.payRight 1 _ _ q216 q14 (@HeckeWeil.Money.payLeaf 1 1 q14))) q203 :);
     have q223 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q218 q219 q201) q222 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q214 q223) :) :); (HeckeWeil.Money.refuteLt _ _ q225 :)
   have q227 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 850 :)
   have q228 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q229 := HeckeWeil.Money.NormLemma.tr _ _ _ q228 (HeckeWeil.Money.NormLemma.rpnat q8 99)
   have q230 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q8 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q229
   have q231 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q230 (HeckeWeil.Money.NormLemma.qp_nat 849)
   have q232 := HeckeWeil.Money.NormLemma.tr _ _ _ q231 (HeckeWeil.Money.NormLemma.rpnat q9 849)
   let q233 := Param.X p ^ 100
   have q234 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q233 (Nat.cast (OfNat.ofNat (nat_lit 850)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 850) q232
   have q235 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q234)
   have q236 := HeckeWeil.Money.NormLemma.tr _ _ _ q235 (HeckeWeil.Money.NormLemma.ti1' q24)
   have q237 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q233 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q233 q9 _ _ q230 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q9 1))
   have q238 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q237
   have q239 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000 :)
   have q240 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q233 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000) (@HeckeWeil.Money.NormLemma.tr _ _ q25
     (@HeckeWeil.Money.NormLemma.co₂ _ q233 q9 _ _ q230 (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat q9 999))
   have q241 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q240)
   have q242 := HeckeWeil.Money.NormLemma.tr _ _ _ q241 (HeckeWeil.Money.NormLemma.ti1' q28)
   have q243 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q239 q242)
   have q244 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q238 q243
   have q245 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _)
     (@HeckeWeil.Money.NormLemma.tiass _ q28 _))) (@HeckeWeil.Money.NormLemma.tr _ _ q37 (@HeckeWeil.Money.NormLemma.tiass' _ _ q34) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q34 q34 (@HeckeWeil.Money.NormLemma.qp_mul 3 0 3 0 15 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q34)))
   have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ _) q245
   have q247 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q227 q236) (HeckeWeil.Money.NormLemma.tr _ _ _ q244 q246)
   have q248 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 800 :)
   have q249 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q233 (Nat.cast (OfNat.ofNat (nat_lit 800)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 800) (@HeckeWeil.Money.NormLemma.tr _ _ q13
     (@HeckeWeil.Money.NormLemma.co₂ _ q233 q9 _ _ q230 (@HeckeWeil.Money.NormLemma.qp_nat 799)) (@HeckeWeil.Money.NormLemma.rpnat q9 799))
   have q250 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q249)
   have q251 := HeckeWeil.Money.NormLemma.tr _ _ _ q250 (HeckeWeil.Money.NormLemma.ti1' q14)
   have q252 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q247 (HeckeWeil.Money.NormLemma.tr _ _ _ q248 q251)
   let q255 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q38
   have q260 := fun (q254 : q255 ≤ q15) (q256 : 0 < q14) => have q259 := (fun (q257 : q14 < q202) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q14 q15 (HeckeWeil.Money.Bridge.right q14) _ q202 q255
     (@HeckeWeil.Money.Bridge.dyadic _ q37 q38 (@HeckeWeil.Money.Bridge.right q37) 1) q256 q257) q254 :); (HeckeWeil.Money.refuteLt _ _ q259 :)
   let q262 := q29 + q30
   let q263 := log (HeckeWeil.Money.NormLemma.qp 15 0) + q35
   let q265 := log q5
   let q266 := q265 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q268 := log q4
   let q289 := HeckeWeil.Money.scale 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q5
   let q290 := q289 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log 1)
   let q291 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q290
   let q292 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q291
   let q293 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q20
   let q294 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q26
   let q295 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q15 + q294
   let q296 := q293 + q295
   have q297 := HeckeWeil.Money.payLeaf 0 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q19
   let q298 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q10
   have q299 := HeckeWeil.Money.payLeft _ _ _ q296 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q297)
   let q300 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q29 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q30
   let q301 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q35
   let q302 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q38
   let q303 := q301 + (q302 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log (HeckeWeil.Money.NormLemma.qp 15 0)))
   let q304 := q300 + q303
   let q305 := HeckeWeil.Money.scale 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q40
   let q306 := q305 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q307 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q265
   let q308 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q268
   let q309 := q308 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q310 := q307 + q309
   let q311 := q306 + q310
   let q312 := q304 + q311
   have q313 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q299)
   let q314 := q298 + q45
   let q315 := q298 + HeckeWeil.Money.scale 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q19
   let q316 := q315 + q296
   let q317 := q292 + q316
   have q318 := HeckeWeil.Money.payScale 336879543251729078828740861357450529341439999999999999999999999999999999999999999999999999999999996997864262357891141109792939926943862720823296 100 (q292 + (q314 + q296) + q312)
     (q317 + q312) q19 q313
   have q319 := HeckeWeil.Money.payRight _ _ _ q292 _ (@HeckeWeil.Money.payLeft 336879543251729078828740861357450529341439999999999999999999999999999999999999999999999999999999996997864262357891141109792939926943862720823296 q314 _ q296 q10
     (@HeckeWeil.Money.payLeft 336879543251729078828740861357450529341439999999999999999999999999999999999999999999999999999999996997864262357891141109792939926943862720823296 q298 _ q45 q10
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 336879543251729078828740861357450529341439999999999999999999999999999999999999999999999999999999996997864262357891141109792939926943862720823296 q10)))
   have q321 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q20
   have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2038291377856421396145613898516291586621439999999999999999999999999999999999999999999999999999999981835562557094715086108747181982215896664375296 q10 + q45) _
     (HeckeWeil.Money.payLeft _ _ _ q295 _ q321)
   have q323 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q322)
   let q324 := q55 + q295
   have q325 := HeckeWeil.Money.payLeft _ _ _ q324 _ (@HeckeWeil.Money.payLeft 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987870158635789459155999163393644217627154841600 _ _ q45 q10
     (@HeckeWeil.Money.payLeaf 2038291377856421396145613898516291586621439999999999999999999999999999999999999999999999999999999981835562557094715086108747181982215896664375296 1361129467683753853853498429727072845823999999999999999999999999999999999999999999999999999999999987870158635789459155999163393644217627154841600 q10))
   have q326 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q325)
   let q327 := HeckeWeil.Money.scale 3399420845540175249999112328243364432445439999999999999999999999999999999999999999999999999999999969705721192884174242107910575626433523819216896 q10 + q45
   have q328 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 800
     (q292 + (HeckeWeil.Money.scale 2038291377856421396145613898516291586621439999999999999999999999999999999999999999999999999999999981835562557094715086108747181982215896664375296 q10 + q45 + q324) + q312)
     (q292 + (q327 + q324) + q312) q10 q326
   have q330 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q312 q20
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q292 q20
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q324 q296 q327 q20 (HeckeWeil.Money.payLeft _ _ _ q295 _ q321))))
   have q331 := HeckeWeil.Money.payRight _ _ _ q327 _ (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q295 _ q293 q15
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q294 q15
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q15)))
   have q332 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q331)
   let q334 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104 q15
   let q335 := q293 + (q334 + q294)
   have q336 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 _ _ q45 q10
     (@HeckeWeil.Money.payLeaf 1698009010935482932682239291084523375165439999999999999999999999999999999999999999999999999999999984868022898147350297108956333571161489875664896 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q10))
   have q337 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q336)
   let q338 := HeckeWeil.Money.scale 1698009010935482932682239291084523375165439999999999999999999999999999999999999999999999999999999984868022898147350297108956333571161489875664896 q10 + q45
   let q339 := q292 + (q338 + q335)
   have q340 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 1000 (q339 + q312)
     (q292 + (q327 + q335) + q312) q10 q337
   have q341 := HeckeWeil.Money.payRight _ _ _ q338 _ (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q293 q26
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q294 _ q334 q26
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q26)))
   have q342 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q341)
   have q344 := HeckeWeil.Money.payLeft _ _ _ q311 _ (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ q300 q303 q29
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ _ q29
     (@HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q29)))
   have q345 := HeckeWeil.Money.payRight _ _ _
     (q292 + (q338 + (q293 + (q334 + HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104 q26)))) _ q344
   have q349 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q30
   have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q29) _ q349
   have q351 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payLeft _ _ _ q303 _ q350)
   have q352 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104 _ q298 q45 q10
     (@HeckeWeil.Money.payLeaf 1698009010935482932682239291084523375165439999999999999999999999999999999999999999999999999999999984868022898147350297108956333571161489875664896 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104 q10))
   let q353 := HeckeWeil.Money.scale 0 q29 + HeckeWeil.Money.scale 0 q30
   let q354 := q353 + q303
   let q355 := q354 + q311
   have q356 := HeckeWeil.Money.payLeft _ _ _ q355 _ (HeckeWeil.Money.payRight _ _ _ q292 _ q352)
   let q357 := q314 + q335
   let q358 := q292 + q357 + q355
   have q359 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 2 (q339 + q355) q358 q10 q356
   have q361 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q362 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q361
   have q363 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q362)
   let q364 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q291 + q357
   let q365 := q364 + q355
   have q366 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q365 q358 1
     (HeckeWeil.Money.payLeft _ _ _ q355 _ q363)
   have q367 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q368 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q367
   have q369 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payLeft _ _ _ q291 _ q368)
   have q370 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q365 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q291 + q357 + q355)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q355 _ q369)
   have q372 := HeckeWeil.Money.payRight _ _ _ q306 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q309 _ q307 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q308 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q373 := HeckeWeil.Money.payRight _ _ _ q364 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q372)
   have q375 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984247988952862837587816926047376017723490304 (log 1)
   have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q289 _ q375)
   have q377 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q376
   let q378 := q307 + (q308 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q379 := q306 + q378
   have q380 := HeckeWeil.Money.payLeft _ _ _ (q354 + q379) _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q377)
   have q382 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   have q383 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payRight _ _ _ q302 _ q382)
   have q384 := HeckeWeil.Money.payLeft _ _ _ q379 _ (HeckeWeil.Money.payRight _ _ _ q353 _ q383)
   let q385 := q289 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)
   let q386 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q385) + q357
   have q387 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q387)
   let q389 := q353 + (q301 + (q302 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))))
   let q390 := q389 + q379
   have q391 := HeckeWeil.Money.payLeft _ _ _ q390 _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q388)
   have q392 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 4 (q386 + q390)
     (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 15312706511442230855851857334429569515519999999999999999999999999999999999999999999999999999999999940201499096249641938654253486800508664414208
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q385) + q357 + q390) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q391
   have q393 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log 1)
   have q394 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15312706511442230855851857334429569515519999999999999999999999999999999999999999999999999999999999940201499096249641938654253486800508664414208 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q289 _ q393)
   have q395 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q394
   have q396 := HeckeWeil.Money.payLeft _ _ _ q390 _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q395)
   have q400 := HeckeWeil.Money.payLeaf 0 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q5
   have q401 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800 (log 1)) _ q400
   have q402 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15312706511442230855851857334429569515519999999999999999999999999999999999999999999999999999999999940201499096249641938654253486800508664414208 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q401
   have q403 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q402
   have q404 := HeckeWeil.Money.payLeft _ _ _ q390 _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q403)
   have q405 := HeckeWeil.Money.payRight _ _ _ q389 _
     (@HeckeWeil.Money.payLeft 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q306 _ q378 q40
     (@HeckeWeil.Money.payLeft 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q305 _ _ q40
     (@HeckeWeil.Money.payLeaf 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q40)))
   let q406 := q124 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800 (log 1)
   let q407 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 15312706511442230855851857334429569515519999999999999999999999999999999999999999999999999999999999940201499096249641938654253486800508664414208
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q406) + q357
   let q409 := HeckeWeil.Money.scale 67375908650345815765748172271490105868287999999999999999999999999999999999999999999999999999999999399572852471578228221958587985388772544164659200 q40
   let q410 := q409 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q411 := q410 + q378
   have q412 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q35
   have q413 := HeckeWeil.Money.payLeft _ _ _ (q302 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q412
   have q414 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q353 _ q413)
   have q415 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q29
   have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q30) _ q415
   have q417 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q35 + (q302 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q416
   have q418 := HeckeWeil.Money.payRight _ _ _ q407 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q417)
   have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q29) _ q349
   have q420 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q35 + (q302 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)))) _ q419
   have q421 := HeckeWeil.Money.payRight _ _ _ q407 _ (HeckeWeil.Money.payLeft _ _ _ q411 _ q420)
   have q423 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q38
   have q424 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q423
   have q425 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q35) _ q424
   have q426 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q300 _ q425)
   let q427 := HeckeWeil.Money.scale 0 q38
   have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q35) _ (HeckeWeil.Money.payRight _ _ _ q427 _ q382)
   have q429 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q300 _ q428)
   have q430 := HeckeWeil.Money.payLeft _ _ _ (q427 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log
     (HeckeWeil.Money.NormLemma.qp 15 0))) _ q412
   have q431 := HeckeWeil.Money.payLeft _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q300 _ q430)
   have q432 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q407 _ q429) (HeckeWeil.Money.payRight _ _ _ q407 _ q431)
   let q434 := q300 + (q301 + (q427 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 (log
     (HeckeWeil.Money.NormLemma.qp 15 0))))
   have q435 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q436 := HeckeWeil.Money.payLeft _ _ _ (q307 + (HeckeWeil.Money.scale 0 q268 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ q409 _ q435)
   have q437 := HeckeWeil.Money.payRight _ _ _ q407 _ (HeckeWeil.Money.payRight _ _ _ q434 _ q436)
   have q438 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q268
   have q439 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q438
   have q440 := HeckeWeil.Money.payRight _ _ _ q410 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q439)
   have q441 := HeckeWeil.Money.payRight _ _ _ q407 _ (HeckeWeil.Money.payRight _ _ _ q434 _ q440)
   let q442 := q409 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q443 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q265
   have q444 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q268 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q443
   have q445 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payRight _ _ _ q442 _ q444)
   have q447 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q448 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q447)
   let q449 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q265
   let q450 := q434 + (q442 + (q449 + (HeckeWeil.Money.scale 0 q268 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
   have q451 := HeckeWeil.Money.payLeft _ _ _ q450 _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q448)
   let q452 := HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q406
   let q453 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q452 + q357 + q450
   have q454 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q453 (q407 + q450) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q451
   have q455 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q456 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q455
   have q457 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payLeft _ _ _ q452 _ q456)
   let q458 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q452
   let q459 := q458 + q357
   have q460 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q453 (q459 + q450) 1
     (HeckeWeil.Money.payLeft _ _ _ q450 _ q457)
   have q463 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q268) _ q463
   have q465 := HeckeWeil.Money.payRight _ _ _ q442 _ (HeckeWeil.Money.payRight _ _ _ q449 _ q464)
   have q466 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payRight _ _ _ q434 _ q465)
   have q467 := HeckeWeil.Money.payRight _ _ _ q434 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q442 q268 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q309 q449 q268
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q308 _ q268 q438)))
   have q469 := HeckeWeil.Money.payLeaf 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q40
   have q470 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q469
   have q471 := HeckeWeil.Money.payLeft _ _ _ (q449 + q309) _ q470
   have q472 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payRight _ _ _ q434 _ q471)
   have q474 := HeckeWeil.Money.payLeaf 0 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082327867 q5
   have q475 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800 (log 1)) _ q474
   have q476 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q475
   have q477 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q476
   let q478 := q315 + q335
   let q479 := q305 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q480 := q434 + (q479 + (q449 + q309))
   have q481 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q477)
   let q484 := HeckeWeil.Money.scale 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082327867 q5 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800
     (log 1)
   let q485 := HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000000000000000000000000000000000000000000000000000000014833588938817549499295425887165639873789952 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q484
   let q486 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q485 + q478
   have q487 := HeckeWeil.Money.payRight _ _ _ q486 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q434 q265 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q310 _ q479 q265
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q307 q449 q309 q265 q443)))
   have q488 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q488
   have q490 := HeckeWeil.Money.payLeft _ _ _ q478 _ (HeckeWeil.Money.payLeft _ _ _ q485 _ q489)
   have q491 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q487 (HeckeWeil.Money.payLeft _ _ _ q480 _ q490)
   have q492 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q493 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q492)
   have q494 := HeckeWeil.Money.payLeft _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q493)
   let q495 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999939350793178947295779995816968221088135774208
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q484) + q478 + q480
   have q496 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q495
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q485 + q478 + q480) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q494
   have q497 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q491 (HeckeWeil.Money.payNeg _ _ _ _ q496)
   let q498 := q479 + q310
   let q499 := q434 + q498
   have q500 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q486 + q499) q495 q266 q497
   have q501 := HeckeWeil.Money.payLeaf 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082327867 1733 q5
   have q502 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800 (log 1)) _ q501
   have q503 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000000000000000000000000000000000000000000000000000000014833588938817549499295425887165639873789952 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q502
   have q504 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q503
   have q505 := HeckeWeil.Money.payLeft _ _ _ q499 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q504)
   have q506 := HeckeWeil.Money.payRight _ _ _ q315 _ (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q295 _ q293 q15
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ q334 q294 q15
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q15)))
   let q507 := q289 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985427407636610810302180982436734526344396800 (log 1)
   let q508 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6805647338418769269267492148635364229120000000000000000000000000000000000000000000000000000000000014833588938817549499295425887165639873789952
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q507)
   have q509 := HeckeWeil.Money.payLeft _ _ _ q499 _ (HeckeWeil.Money.payRight _ _ _ q508 _ q506)
   have q510 := HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229120000000000000000000000000000000000000000000000000000000000014833588938817549499295425887165639873789952 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q511 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q507 _ q510)
   have q512 := HeckeWeil.Money.payLeft _ _ _ q499 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q511)
   let q513 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q507) + q316
   have q514 := HeckeWeil.Money.payScale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 1 (q508 + q316 + q499) (q513 + q499) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q512
   have q515 := HeckeWeil.Money.payLeft _ _ _ q498 _ (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ q303 q300 q38
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q301 q38
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q427 q302 _ q38 q423)))
   have q516 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q514 (HeckeWeil.Money.payRight _ _ _ q513 _ q515)
   have q517 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 589709341873986357182028194679254310453248 (log 1)
   have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q289 _ q517)
   have q519 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q518
   let q520 := q304 + q498
   have q521 := HeckeWeil.Money.payLeft _ _ _ q520 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q519)
   have q522 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q523 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q290 _ q522)
   have q524 := HeckeWeil.Money.payLeft _ _ _ q520 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q523)
   have q525 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q290) + q316 + q520) (q317 + q520) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q524
   have q526 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q305 _ q435)
   have q527 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payRight _ _ _ q304 _ q526)
   have q528 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q537 := fun (q261 : q10 = HeckeWeil.Money.scale 100 q19 → q20 = HeckeWeil.Money.scale 800 q10 → q15 = -q20 → q26 = HeckeWeil.Money.scale 1000 q10 → q29 = -q26 → q30 = HeckeWeil.Money.scale 2 q10 → log 1 = 0 → log
     (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → q40 = q5 → q35 = q262 → q38 = q263 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q40 ≤ q19 → 0 < q5 → q15 < q255 → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q264 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q266 ≤ q5)
     (q267 : q265 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q268) (q269 : 0 < q5) (q270 : q38 = q263) (q271 : q35 = q262) (q272 : q40 ≤ q19) (q273 : q40 = q5) (q274 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q268) (q275 : log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q276 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q277 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q278 : log 1 = 0) (q279 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q280 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q281 : q30 = HeckeWeil.Money.scale 2 q10) (q282 : q29 = -q26) (q283 : q26 = HeckeWeil.Money.scale 1000 q10) (q284 : q15 = -q20) (q285 : q20 = HeckeWeil.Money.scale 800 q10) (q286 : q10 = HeckeWeil.Money.scale 100 q19)
     (q287 : @LT.lt ℝ _ 0 1) => have q320 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 (HeckeWeil.Money.payLeft _ _ _ q312 _ q319) (HeckeWeil.Money.flipEq _ _ q286) :); have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q323 q328
     (HeckeWeil.Money.weakenEq _ _ q285) :); have q333 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q330 q332 (@HeckeWeil.Money.flipEq q15 _ q284) :); have q343 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q342 (HeckeWeil.Money.flipEq _ _ q283) :);
     have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q345 (@HeckeWeil.Money.payNeg 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 _ _ q26
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552 q339 _ _ q26 (HeckeWeil.Money.payRight _ _ _ q292 _ q341)))
     (@HeckeWeil.Money.weakenEq q29 _ q282) :); have q347 := (HeckeWeil.Money.stepLL _ _ _ q333 (HeckeWeil.Money.stepLL _ _ _ q343 q346) :); have q348 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q320 q329) q347 :);
     have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q339 _ q351) q359 (HeckeWeil.Money.weakenEq _ _ q281) :); have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q366 q370 (@HeckeWeil.Money.flipEq _ _ q280) :);
     have q374 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q355 _ q369) q373 (@HeckeWeil.Money.flipEq _ _ q279) :); have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q380
     (@HeckeWeil.Money.payZero 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984247988952862837587816926047376017723490304 _) (HeckeWeil.Money.weakenEq _ _ q278) :);
     have q397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q386 _ q384) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q392 q396) (@HeckeWeil.Money.weakenEq _ _ q275) :); have q398 := (HeckeWeil.Money.stepLL _ _ _ q374
     (HeckeWeil.Money.stepLL _ _ _ q381 q397) :); have q399 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q360 q371) q398 :); have q408 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q404 (HeckeWeil.Money.payRight _ _ _ q407 _ q405)
     (HeckeWeil.Money.flipEq _ _ q273) :); have q422 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q407 _ q414) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q418 q421) (HeckeWeil.Money.weakenEq _ _ q271) :);
     have q433 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q407 _ q426) q432 (HeckeWeil.Money.weakenEq _ _ q270) :); have q446 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q437 q441)
     (HeckeWeil.Money.payRight _ _ _ q407 _ q445) (@HeckeWeil.Money.flipEq q265 _ q267) :); have q461 := (HeckeWeil.Money.stepLT _ _ _ q446 (HeckeWeil.Money.payLt _ _ _ _ _ _ q454 q460 q276) :); have q462 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q408 q422) (HeckeWeil.Money.stepLT _ _ _ q433 q461) :); have q468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q466 (HeckeWeil.Money.payRight _ _ _ q459 _ q467) q274 :);
     have q473 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q472
     (@HeckeWeil.Money.payLeft 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q459 _ _ q19
     (@HeckeWeil.Money.payRight 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q357 _ q458 q19
     (@HeckeWeil.Money.payLeft 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082329600 q314 q315 q335 q19
     (HeckeWeil.Money.payRight _ _ _ q298 _ q297)))) q272 :); have q482 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 33687954325172907882874086135745052934143999999999999999999999999999999999999999999999999999999999699786426235789114110979293992694386272082327867 _) q481 q269 :);
     have q483 := (HeckeWeil.Money.stepLT _ _ _ q468 (HeckeWeil.Money.stepLT _ _ _ q473 q482) :); have q536 := (fun (q288 : q15 < q255) => have q529 := (q261 q286 q285 q284 q283 q282 q281 q278 q275 q273 q271 q270 q277 q272 q269 q288 :);
     have q530 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q528 2) q287 q529 :);
     have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q521 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q525 q527) q530 :); have q532 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q509 q516 q288) q531 :);
     have q533 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q505 q264) q532 :); have q534 := (HeckeWeil.Money.stepTT _ _ _ q462 (HeckeWeil.Money.stepTT _ _ _ q483 q533) :);
     have q535 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q348 q399) q534 :); (HeckeWeil.Money.crash _ q535 :) :); (HeckeWeil.Money.refuteLt _ _ q536 :)
   let q554 := HeckeWeil.Money.scale 350935200 q5
   let q555 := HeckeWeil.Money.scale 138620 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q554
   let q556 := HeckeWeil.Money.scale 34655 1 + q555
   let q557 := HeckeWeil.Money.scale 17724 (log 1) + HeckeWeil.Money.scale 17724000 q10
   let q558 := HeckeWeil.Money.scale 17724 q20
   have q559 := HeckeWeil.Money.payLeft _ _ _ q558 _ (HeckeWeil.Money.payLeaf 0 350935200 q19)
   have q560 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payRight _ _ _ q557 _ q559)
   let q561 := HeckeWeil.Money.scale 17724 q26
   let q562 := HeckeWeil.Money.scale 17724 q29 + HeckeWeil.Money.scale 17724 q30
   let q563 := HeckeWeil.Money.scale 17724 q15 + q561 + q562
   let q564 := HeckeWeil.Money.scale 17724 q35
   let q565 := HeckeWeil.Money.scale 17724 q38
   let q566 := q564 + q565
   let q567 := HeckeWeil.Money.scale 350935200 q40
   let q568 := HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q567
   let q569 := q566 + q568
   let q570 := q563 + q569
   let q571 := q45 + q558
   let q572 := q557 + q571
   let q573 := q556 + q572
   let q574 := q557 + (HeckeWeil.Money.scale 350935200 q19 + q558)
   have q575 := HeckeWeil.Money.payScale 3509352 100 (q573 + q570) (q556 + q574 + q570) q19 (HeckeWeil.Money.payLeft _ _ _ q570 _ q560)
   have q576 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payLeft 3509352 q557 _ q571 q10 (@HeckeWeil.Money.payRight 3509352 _ _ _ q10 (@HeckeWeil.Money.payLeaf 17724000 3509352 q10)))
   have q578 := HeckeWeil.Money.payRight _ _ _ q45 _ (HeckeWeil.Money.payLeaf 0 17724 q20)
   have q579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log 1) + HeckeWeil.Money.scale 21233352 q10) _ q578
   have q580 := HeckeWeil.Money.payLeft _ _ _ q570 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q579)
   have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log 1)) _ (HeckeWeil.Money.payLeaf 21233352 14179200 q10)
   have q582 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q581)
   let q583 := HeckeWeil.Money.scale 17724 (log 1) + HeckeWeil.Money.scale 35412552 q10
   have q584 := HeckeWeil.Money.payScale 17724 800 (q556 + (HeckeWeil.Money.scale 17724 (log 1) + HeckeWeil.Money.scale 21233352 q10 + q56) + q570) (q556 + (q583 + q56) + q570) q10 (HeckeWeil.Money.payLeft _ _ _ q570 _ q582)
   have q586 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 17724 _ _ q570 q20 (@HeckeWeil.Money.payRight 17724 _ _ q556 q20 (@HeckeWeil.Money.payRight 17724 q56 q571 q583 q20 q578)))
   have q587 := HeckeWeil.Money.payLeft _ _ _ q569 _ (@HeckeWeil.Money.payLeft 17724 _ _ q562 q15 (@HeckeWeil.Money.payLeft 17724 _ _ q561 q15 (@HeckeWeil.Money.payLeaf 17724 17724 q15)))
   let q588 := q556 + (q583 + q571)
   have q590 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payLeft 17724000 _ q583 q571 q10 (@HeckeWeil.Money.payRight 17724000 _ _ _ q10 (@HeckeWeil.Money.payLeaf 17688552 17724000 q10)))
   let q591 := HeckeWeil.Money.scale 35448 q15 + q561
   let q592 := q591 + q562
   let q593 := q592 + q569
   let q594 := q556 + (HeckeWeil.Money.scale 17724 (log 1) + HeckeWeil.Money.scale 17688552 q10 + q571)
   have q595 := HeckeWeil.Money.payScale 17724 1000 (q594 + q593) (q588 + q593) q10 (HeckeWeil.Money.payLeft _ _ _ q593 _ q590)
   have q596 := HeckeWeil.Money.payLeft _ _ _ q569 _ (@HeckeWeil.Money.payLeft 17724 q591 _ q562 q26 (@HeckeWeil.Money.payRight 17724 q561 _ _ q26 (@HeckeWeil.Money.payLeaf 17724 17724 q26)))
   have q599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 q30) _ (HeckeWeil.Money.payLeaf 0 17724 q29)
   have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q15 + HeckeWeil.Money.scale 35448 q26) _ q599
   have q601 := HeckeWeil.Money.payRight _ _ _ q594 _ (HeckeWeil.Money.payLeft _ _ _ q569 _ q600)
   have q602 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q15) _ (HeckeWeil.Money.payLeaf 17724 17724 q26)
   have q603 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q29 + HeckeWeil.Money.scale 17724 q30) _ q602
   have q604 := HeckeWeil.Money.payRight _ _ _ q594 _ (HeckeWeil.Money.payLeft _ _ _ q569 _ q603)
   have q606 := HeckeWeil.Money.payLeft _ _ _ q569 _ (@HeckeWeil.Money.payRight 17724 q353 _ q591 q30 (@HeckeWeil.Money.payRight 17724 _ _ _ q30 (@HeckeWeil.Money.payLeaf 0 17724 q30)))
   have q607 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payLeft 35448 _ q557 q571 q10 (@HeckeWeil.Money.payRight 35448 _ _ _ q10 (@HeckeWeil.Money.payLeaf 17688552 35448 q10)))
   let q608 := q591 + q353
   let q609 := q608 + q569
   have q610 := HeckeWeil.Money.payScale 17724 2 (q594 + q609) (q573 + q609) q10 (HeckeWeil.Money.payLeft _ _ _ q609 _ q607)
   have q612 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payLeft 17724 _ q557 q571 _ (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 17724 _)))
   have q614 := HeckeWeil.Money.payRight _ _ _ q608 _ (@HeckeWeil.Money.payRight 17724 _ q568 q566 _ (@HeckeWeil.Money.payLeft 17724 _ _ q567 _ (@HeckeWeil.Money.payLeaf 0 17724 _)))
   let q615 := HeckeWeil.Money.scale 0 (log 1) + HeckeWeil.Money.scale 17724000 q10 + q571
   let q616 := q556 + q615
   have q617 := HeckeWeil.Money.payLeaf 138620 70896 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q618 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34655 1) _ (HeckeWeil.Money.payLeft _ _ _ q554 _ q617)
   let q619 := q608 + (q566 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q567))
   have q620 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q618)
   let q621 := HeckeWeil.Money.scale 34655 1 + (HeckeWeil.Money.scale 209516 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q554)
   have q622 := HeckeWeil.Money.payScale 17724 4 (q616 + q619) (q621 + q615 + q619) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q620
   have q623 := HeckeWeil.Money.payRight _ _ _ q621 _ (@HeckeWeil.Money.payLeft 17724 _ q557 q571 _ (@HeckeWeil.Money.payLeft 17724 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 17724 _)))
   have q624 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q622 (HeckeWeil.Money.payLeft _ _ _ q619 _ q623)
   have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209516 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 350935200 q5)
   have q628 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 34655 1) _ q627
   have q629 := HeckeWeil.Money.payLeft _ _ _ q619 _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q628)
   have q630 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 350935200 350935200 q40)
   have q631 := HeckeWeil.Money.payRight _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q566 _ q630)
   let q632 := HeckeWeil.Money.scale 209516 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q124
   let q633 := HeckeWeil.Money.scale 34655 1 + q632 + q572
   let q635 := HeckeWeil.Money.scale 701870400 q40
   have q636 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q635) _ (@HeckeWeil.Money.payLeft 17724 _ q564 q565 q35 (@HeckeWeil.Money.payLeaf 0 17724 q35))
   have q637 := HeckeWeil.Money.payRight _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q608 _ q636)
   let q638 := HeckeWeil.Money.scale 0 q35 + q565 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q635)
   have q639 := HeckeWeil.Money.payLeft _ _ _ q638 _ (@HeckeWeil.Money.payRight 17724 q353 _ q591 q29 (@HeckeWeil.Money.payLeft 17724 _ _ _ q29 (HeckeWeil.Money.payLeaf 0 17724 q29)))
   have q640 := HeckeWeil.Money.payLeft _ _ _ q638 _ (@HeckeWeil.Money.payRight 17724 _ q562 q591 q30 (@HeckeWeil.Money.payRight 17724 _ _ _ q30 (@HeckeWeil.Money.payLeaf 0 17724 q30)))
   have q641 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q633 _ q639) (HeckeWeil.Money.payRight _ _ _ q633 _ q640)
   have q643 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q35) _ (HeckeWeil.Money.payLeaf 0 17724 q38)
   have q644 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q635) _ q643
   have q645 := HeckeWeil.Money.payRight _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q644)
   have q646 := HeckeWeil.Money.payLeaf 0 17724 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   have q647 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q35 + q427) _ (HeckeWeil.Money.payLeft _ _ _ q635 _ q646)
   have q648 := HeckeWeil.Money.payRight _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q647)
   have q649 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q635) _ (@HeckeWeil.Money.payLeft 17724 _ q564 q427 q35 (@HeckeWeil.Money.payLeaf 0 17724 q35))
   have q650 := HeckeWeil.Money.payRight _ _ _ q633 _ (HeckeWeil.Money.payRight _ _ _ q592 _ q649)
   let q652 := q564 + q427
   let q653 := q592 + (q652 + (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q635))
   have q654 := HeckeWeil.Money.payLeft _ _ _ q632 _ (HeckeWeil.Money.payLeaf 0 34655 1)
   have q655 := HeckeWeil.Money.payLeft _ _ _ q653 _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q654)
   let q656 := HeckeWeil.Money.scale 0 1 + q632 + q572 + q653
   have q657 := HeckeWeil.Money.payScale 5 6931 q656 (q633 + q653) 1 q655
   have q658 := HeckeWeil.Money.payLeaf 209516 50000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q124 _ q658)
   have q660 := HeckeWeil.Money.payLeft _ _ _ q653 _ (HeckeWeil.Money.payLeft _ _ _ q572 _ q659)
   let q661 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 259516 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q124)
   let q662 := q661 + q572
   have q663 := HeckeWeil.Money.payScale 5 10000 q656 (q662 + q653) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q660
   have q666 := HeckeWeil.Money.payRight _ _ _ q662 _ (@HeckeWeil.Money.payRight 350935200 _ _ q592 q40 (@HeckeWeil.Money.payRight 350935200 q568 _ q652 q40 (@HeckeWeil.Money.payRight 350935200 q567 q635 _ q40
     (HeckeWeil.Money.payLeaf 350935200 350935200 q40))))
   let q668 := q652 + q568
   let q669 := q592 + q668
   have q670 := HeckeWeil.Money.payLeft _ _ _ q669 _ (@HeckeWeil.Money.payLeft 350935200 q661 _ q574 q5 (@HeckeWeil.Money.payRight 350935200 _ _ _ q5 (@HeckeWeil.Money.payRight 350935200 q124 q554 _ q5
     (HeckeWeil.Money.payLeaf 0 350935200 q5))))
   have q672 := HeckeWeil.Money.payLeft _ _ _ q668 _ (@HeckeWeil.Money.payLeft 17724 _ q591 q562 q15 (@HeckeWeil.Money.payLeft 17724 _ _ q561 q15 (@HeckeWeil.Money.payLeaf 17724 17724 q15)))
   let q673 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 259516 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q554) + q574
   have q674 := HeckeWeil.Money.payLeaf 259516 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q675 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q554 _ q674)
   let q676 := q563 + q668
   have q677 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q675)
   let q678 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 277240 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q554) + q574
   have q679 := HeckeWeil.Money.payScale 17724 1 (q673 + q676) (q678 + q676) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q677
   have q680 := HeckeWeil.Money.payRight _ _ _ q564 _ (HeckeWeil.Money.payLeaf 0 17724 q38)
   have q681 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q680)
   have q682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q679 (HeckeWeil.Money.payRight _ _ _ q678 _ q681)
   have q684 := HeckeWeil.Money.payLeaf 138620 138620 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q685 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q554 _ q684)
   have q686 := HeckeWeil.Money.payLeft _ _ _ q570 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q685)
   have q687 := HeckeWeil.Money.payScale 34655 4 (HeckeWeil.Money.scale 0 1 + q555 + q574 + q570) (q678 + q570) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q686
   have q692 := fun (q538 : q10 = HeckeWeil.Money.scale 100 q19) (q539 : q20 = HeckeWeil.Money.scale 800 q10) (q540 : q15 = -q20) (q541 : q26 = HeckeWeil.Money.scale 1000 q10) (q542 : q29 = -q26) (q543 : q30 = HeckeWeil.Money.scale 2 q10)
     (q544 : log 1 = 0) (q545 : log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q546 : q40 = q5) (q547 : q35 = q262) (q548 : q38 = q263)
     (q549 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q550 : q40 ≤ q19) (q551 : 0 < q5) (q552 : q15 < q255) => have q577 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q575
     (HeckeWeil.Money.payLeft _ _ _ q570 _ q576) (HeckeWeil.Money.flipEq _ _ q538) :); have q585 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q580 q584 (HeckeWeil.Money.weakenEq _ _ q539) :); have q589 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q586
     (HeckeWeil.Money.payRight _ _ _ q588 _ q587) (@HeckeWeil.Money.flipEq q15 _ q540) :); have q597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q595 (HeckeWeil.Money.payRight _ _ _ q594 _ q596) (HeckeWeil.Money.flipEq _ _ q541) :);
     have q598 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q577 q585) (HeckeWeil.Money.stepLL _ _ _ q589 q597) :); have q605 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q601 (HeckeWeil.Money.payNeg _ _ _ _ q604)
     (@HeckeWeil.Money.weakenEq q29 _ q542) :); have q611 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q594 _ q606) q610 (HeckeWeil.Money.weakenEq _ _ q543) :); have q613 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q609 _ q612) (@HeckeWeil.Money.payZero 17724 _) (HeckeWeil.Money.weakenEq _ _ q544) :); have q625 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q616 _ q614) q624
     (@HeckeWeil.Money.weakenEq _ _ q545) :); have q626 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q605 q611) (HeckeWeil.Money.stepLL _ _ _ q613 q625) :); have q634 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q629
     (HeckeWeil.Money.payRight _ _ _ q633 _ q631) (HeckeWeil.Money.flipEq _ _ q546) :); have q642 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q637 q641 (HeckeWeil.Money.weakenEq _ _ q547) :); have q651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q645
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q648 q650) (HeckeWeil.Money.weakenEq _ _ q548) :); have q664 := (HeckeWeil.Money.stepLT _ _ _ q651 (HeckeWeil.Money.payLt _ _ _ _ _ _ q657 q663 q549) :); have q665 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q634 q642) q664 :); have q667 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q666 (@HeckeWeil.Money.payLeft 350935200 q662 _ _ q19 (@HeckeWeil.Money.payRight 350935200 q572 q574 q661 q19
     (HeckeWeil.Money.payRight _ _ _ q557 _ q559))) q550 :); have q671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 350935200 _) q670 q551 :); have q683 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q673 _ q672) q682 q552 :); have q691 := (fun (q553 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q688 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q687
     (@HeckeWeil.Money.payLeft 34655 _ _ q570 _ (@HeckeWeil.Money.payLeft 34655 _ q556 q574 _ (@HeckeWeil.Money.payLeft 34655 _ _ q555 _ (HeckeWeil.Money.payLeaf 0 34655 1)))) q553 :); have q689 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q667 q671) (HeckeWeil.Money.stepTT _ _ _ q683 q688) :); have q690 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q598 q626) (HeckeWeil.Money.stepTT _ _ _ q665 q689) :);
     (HeckeWeil.Money.crash _ q690 :) :); (HeckeWeil.Money.refuteLt _ _ q691 :)
   have q693 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q694 := HeckeWeil.Money.protectCut _ q537 (HeckeWeil.Money.protectCut _ q692) (@HeckeWeil.Money.Bridge.tangent _ q5 q265 (@HeckeWeil.Money.Bridge.right q5) 128 q182) (HeckeWeil.Money.DB.mulLogP _ _ q182) q182
     (HeckeWeil.Money.DB.mulLogP _ _ q157) q148 q162 (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) (@HeckeWeil.Money.DB.logPosLe _ q4 (@exp_pos _) q181)
     (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q693 (HeckeWeil.Money.DB.powLog q9 2) (log_inv q25) (HeckeWeil.Money.DB.powLog q9 1000) (log_inv q13)
     (HeckeWeil.Money.DB.powLog q9 800) (HeckeWeil.Money.DB.powLog q8 100) HeckeWeil.Money.DB.onePos
   have q698 := HeckeWeil.Money.payLeft _ _ _ q189 _ (@HeckeWeil.Money.payLeft 1 q7 _ q11 _ (@HeckeWeil.Money.payLeft 1 _ _ q6 _ (@HeckeWeil.Money.payLeaf 5 1 _)))
   have q699 := HeckeWeil.Money.payScale 1 1 (q12 + q189 + q44) (q193 + q44) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q44 _ q698)
   have q700 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payLeft 1 q39 _ q42 q38 (@HeckeWeil.Money.payRight 1 _ _ q36 q38 (@HeckeWeil.Money.payLeaf 1 1 q38)))
   have q701 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q699 (HeckeWeil.Money.payRight _ _ _ q193 _ q700)
   have q702 := HeckeWeil.Money.payRight _ _ _ q12 _ (@HeckeWeil.Money.payRight 1 _ q18 q48 q15 (@HeckeWeil.Money.payLeft 1 _ _ q17 q15 (@HeckeWeil.Money.payLeaf 4 1 q15)))
   have q703 := HeckeWeil.Money.payLe _ _ _ _ _ _ q701 (HeckeWeil.Money.payLeft _ _ _ q44 _ q702) q694
   have q707 := fun (q1 : (¬q3 ≤ 1 / Param.P p ^ 800 :)) => have q253 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q252 q1) :); have q695 := (HeckeWeil.Money.protectCut _ q226 (HeckeWeil.Money.NormLemma.rr q199) q253
     (HeckeWeil.Money.protectCut _ q260 q694 q197) :); have q696 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q14) _ q204 _ (@HeckeWeil.Money.Bridge.dyadic _ q24 _ (@HeckeWeil.Money.Bridge.right q24) 1) q197 q695 :);
     have q697 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q188) q195 q696 :); have q704 := (HeckeWeil.Money.stepTL _ _ _ q187 (HeckeWeil.Money.stepLL _ _ _ q697 q703) :);
     have q705 := (HeckeWeil.Money.stepLT _ _ _ q150 (HeckeWeil.Money.stepLT _ _ _ q164 q704) :); have q706 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q80 q107) q705 :); (HeckeWeil.Money.crash _ q706 :)
   exact Classical.byContradiction q707)

def sheared (k) := r.shear n (r.model n k)

lemma link {k} (hk : k+1 ≤ steps p) :
    error (r.ν none) (r.sheared n k) (r.sheared n (k+1)) ≤ 1/p.P^390 := by
  have ht : 0 < 1/p.P^400 := by (set_option backward.isDefEq.respectTransparency false in
                                 have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast p.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                 let q3 : ℝ := Nat.cast (Param.r p)
                                 have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
                                 have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q4
                                 have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q5
                                 have q7 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q6
                                 have q8 := HeckeWeil.Money.Translate.yes _ _ q7 (Param.r_eq p)
                                 have q9 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q8)
                                 let q11 := (q3 ^ 100) ^ 400
                                 have q15 := fun (q10 : q11 ≤ 0) => have q14 := (fun (q12 : (0 < q3 ^ 100 :)) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 400 q12) q10 :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                 have q20 := fun (q16 : q11⁻¹ ≤ 0) => have q19 := (fun (q17 : 0 < q11) => have q18 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q17 :); (HeckeWeil.Money.absurdLt _ _ q18 q16 :) :);
                                   (HeckeWeil.Money.refuteLt _ _ q19 :)
                                 have q21 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 400 :)
                                 have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                 have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                                 have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q23
                                 have q25 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q24 (HeckeWeil.Money.NormLemma.qp_nat 399)
                                 have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.rpnat (q3 ^ 100 :) 399)
                                 have q27 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 400))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 400) q26
                                 have q28 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q27)
                                 have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                                 have q30 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q21 q29)
                                 have q34 := fun (q1 : (¬0 < 1 / Param.P p ^ 400 :)) => have q31 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q30 q1) :); have q32 := (HeckeWeil.Money.protectCut _ q15
                                   (HeckeWeil.Money.protectCut _ q20 q31) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 q9) q32 :)
                                 exact Classical.byContradiction q34)
  refine (r.adjacent n _ _ (scale_pos (k+1)) ht).trans ?_
  rw [scale_succ]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (r.model_loss n (Nat.le_of_succ_le hk)) zero_le_two)
    (r.model_loss n hk)) (by positivity)) _).trans
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := Param.P p ^ 400
   let q4 := Param.P p ^ 800
   let q5 : ℝ := Nat.cast p.t
   let q6 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q5
   let q7 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q6
   let q8 := q7 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)
   let q9 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8
   let q10 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9
   let q11 : ℝ := Nat.cast (Param.r p)
   let q12 := q11 ^ 100
   let q13 := q12 ^ 390
   let q14 := log q13
   let q15 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q14
   let q16 := q13⁻¹
   let q17 := log q16
   let q18 := q12 ^ 400
   let q19 := log q18
   let q20 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q19
   let q21 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q17 + q20
   let q22 := q15 + q21
   let q23 := log q11
   have q24 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q23
   let q25 := log q12
   let q26 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q25
   have q27 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q26 _ q24)
   let q28 := q12 ^ 800
   let q29 := log q28
   let q30 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q29
   let q31 := q28⁻¹
   let q32 := log q31
   let q33 := q30 + HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q32
   let q34 := HeckeWeil.Money.NormLemma.qp 1 0 * q31
   let q35 := log q34
   let q36 := q34 + q31
   let q37 := q36 * q18
   let q38 := log q37
   let q39 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q38
   let q40 := log q36
   let q41 := q39 + HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q40
   let q42 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q35 + q41
   let q43 := q33 + q42
   let q44 := HeckeWeil.Money.NormLemma.qp 1 0 * q37
   let q45 := log q44
   let q46 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q45
   let q47 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q5)
   let q48 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q47
   let q49 := q46 + (q48 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q50 := log q6
   let q51 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q50
   let q52 := log q5
   let q53 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q52
   let q54 := q53 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q55 := q51 + q54
   let q56 := q49 + q55
   let q57 := q43 + q56
   have q58 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q27)
   let q59 := HeckeWeil.Money.scale 0 q23
   let q60 := q26 + q59
   let q61 := q26 + HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q23
   let q62 := q61 + q22
   let q63 := q10 + q62
   have q64 := HeckeWeil.Money.payScale 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 100 (q10 + (q60 + q22) + q57) (q63 + q57) q23 q58
   have q65 := HeckeWeil.Money.payRight _ _ _ q10 _ (@HeckeWeil.Money.payLeft 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 q60 _ q22 q25
     (@HeckeWeil.Money.payLeft 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 q26 _ q59 q25
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 21267647932558653966460912964485513215999999999999999999999999999999999999999999999999999999999999810471228684210299312486928025690900424294400 q25)))
   have q66 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q11 100)
   have q67 := HeckeWeil.Money.payLe _ _ _ _ _ _ q64 (HeckeWeil.Money.payLeft _ _ _ q57 _ q65) q66
   have q68 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1722679482537250971283333950123326570495999999999999999999999999999999999999999999999999999999999984648169523421034244311441170080962934367846400 q25 + q59) _
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q15 q21 q14
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q14))
   have q69 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q68)
   let q70 := HeckeWeil.Money.scale 0 q14
   let q71 := q70 + q21
   have q72 := HeckeWeil.Money.payLeft _ _ _ q71 _ (@HeckeWeil.Money.payLeft 829438269369787504691975605614935015423999999999999999999999999999999999999999999999999999999999992608377918684201673186990193001945116547481600 _ _ q59 q25
     (@HeckeWeil.Money.payLeaf 1722679482537250971283333950123326570495999999999999999999999999999999999999999999999999999999999984648169523421034244311441170080962934367846400 829438269369787504691975605614935015423999999999999999999999999999999999999999999999999999999999992608377918684201673186990193001945116547481600 q25))
   have q73 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q72)
   let q74 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q25 + q59
   have q75 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 390
     (q10 + (HeckeWeil.Money.scale 1722679482537250971283333950123326570495999999999999999999999999999999999999999999999999999999999984648169523421034244311441170080962934367846400 q25 + q59 + q71) + q57) (q10 + (q74 + q71) + q57) q25 q73
   have q76 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q12 390)
   have q77 := HeckeWeil.Money.stepLL _ _ _ q67 (HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q75 q76)
   have q78 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q14
   have q79 := HeckeWeil.Money.payRight _ _ _ q74 _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q78)
   have q80 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q79)
   have q81 := HeckeWeil.Money.payRight _ _ _ q74 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q21 _ q15 q17
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ _ q20 q17
     (@HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q17)))
   have q82 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q81)
   have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q80) q82 (@HeckeWeil.Money.flipEq q17 _ (@log_inv q13))
   have q84 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q19
   let q85 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17
   have q86 := HeckeWeil.Money.payRight _ _ _ q15 _ (HeckeWeil.Money.payRight _ _ _ q85 _ q84)
   have q87 := HeckeWeil.Money.payRight _ _ _ q10 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q86)
   let q88 := HeckeWeil.Money.scale 0 q19
   let q89 := q15 + (q85 + q88)
   have q90 := HeckeWeil.Money.payLeft _ _ _ q89 _ (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 _ _ q59 q25
     (@HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q25))
   have q91 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payRight _ _ _ q10 _ q90)
   let q92 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000 q25
   let q93 := q10 + (q92 + q59 + q89) + q57
   have q94 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 400 (q10 + (q74 + q89) + q57) q93 q25 q91
   have q95 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q12 400)
   have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q87) q94 q95
   have q97 := HeckeWeil.Money.payRight _ _ _ q10 _ (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q60 _ q89 q25
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q26 q92 q59 q25
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q25)))
   let q98 := q60 + q89
   let q99 := q10 + q98
   have q100 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 800 (q99 + q57) q93 q25
     (HeckeWeil.Money.payLeft _ _ _ q57 _ q97)
   have q101 := HeckeWeil.Money.payLeft _ _ _ q56 _ (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q33 _ q42 q29
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q30 _ _ q29
     (@HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q29)))
   have q102 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q12 800)
   have q103 := HeckeWeil.Money.payLe _ _ _ _ _ _ q100 (HeckeWeil.Money.payRight _ _ _ q99 _ q101) q102
   have q104 := HeckeWeil.Money.stepLL _ _ _ q83 (HeckeWeil.Money.stepLL _ _ _ q96 q103)
   have q105 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q32
   have q106 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29) _ q105
   have q107 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q106)
   have q108 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q29
   let q109 := HeckeWeil.Money.scale 0 q32
   have q110 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q109 _ q108)
   have q111 := HeckeWeil.Money.payRight _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q110)
   have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q99 _ q107) (HeckeWeil.Money.payNeg _ _ _ _ q111) (@HeckeWeil.Money.weakenEq q32 _ (@log_inv q28))
   have q113 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q114 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q113
   have q115 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q114)
   let q116 := q30 + q109
   let q117 := q116 + q42
   let q118 := q117 + q56
   let q119 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9 + q98
   let q120 := q119 + q118
   have q121 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q120 (q99 + q118) 1
     (HeckeWeil.Money.payLeft _ _ _ q118 _ q115)
   have q122 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q122
   have q124 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q9 _ q123)
   have q125 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q120 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q9 + q98 + q118)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q118 _ q124)
   have q126 := HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q125 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q127 := HeckeWeil.Money.payRight _ _ _ q49 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q54 _ q51 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q53 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q128 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q117 _ q127)
   have q129 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q118 _ q124) q128 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q130 := HeckeWeil.Money.stepLL _ _ _ q112 (HeckeWeil.Money.stepLL _ _ _ q126 q129)
   have q131 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q7 _ q131)
   have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q132
   let q134 := q51 + (q53 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q135 := q117 + (q49 + q134)
   have q136 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q133)
   have q137 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q136 (HeckeWeil.Money.flipEq _ _ log_one)
   have q138 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q6
   have q139 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q138
   have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q139
   have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q140
   have q142 := HeckeWeil.Money.payLeft _ _ _ q135 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q141)
   have q143 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q47
   have q144 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q143
   have q145 := HeckeWeil.Money.payLeft _ _ _ q134 _ (HeckeWeil.Money.payRight _ _ _ q46 _ q144)
   let q146 := HeckeWeil.Money.scale 0 q6
   let q147 := q146 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)
   let q148 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q147) + q98
   have q149 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q117 _ q145)
   have q150 := HeckeWeil.Money.NormLemma.ticomm q5 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q151 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q152 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q150 q151)
   let q153 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q47
   let q154 := q153 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q155 := q46 + q154 + q134
   have q156 := HeckeWeil.Money.payLeft _ _ _ q155 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q42 q116 q35
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ _ q41 q35
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q35)))
   have q157 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q157)
   let q159 := HeckeWeil.Money.scale 0 q35
   let q160 := q159 + q41
   have q161 := HeckeWeil.Money.payLeft _ _ _ (q116 + q160 + q155) _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q158)
   let q162 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999981897828785723376089907129321148510571069440
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q147)
   let q163 := q162 + q98
   have q164 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ _ q155 q32
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q116 q33 q160 q32
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q109 _ q30 q32 q105)))
   have q170 := fun (q165 : 0 < q18) (q166 : 0 ≤ q12) => have q169 := (fun (q167 : q12 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 399 q166 q167) q165 :); (HeckeWeil.Money.refuteLe _ _ q169 :)
   let q172 := q18⁻¹
   have q176 := fun (q171 : 0 < q172) => have q175 := (fun (q173 : q18 ≤ 0) => have q174 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q18) q173 :); (HeckeWeil.Money.absurdLe _ _ q174 q171 :) :);
     (HeckeWeil.Money.refuteLe _ _ q175 :)
   have q177 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ q177 (HeckeWeil.Money.NormLemma.rpnat q11 99)
   have q179 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q11 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q178
   have q180 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q179 (HeckeWeil.Money.NormLemma.qp_nat 399)
   have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ q180 (HeckeWeil.Money.NormLemma.rpnat q12 399)
   let q182 := Param.X p ^ 100
   have q183 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q182 (Nat.cast (OfNat.ofNat (nat_lit 400)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 400) q181
   have q184 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q183)
   have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ q184 (HeckeWeil.Money.NormLemma.ti1' q172)
   have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 q3) q185
   have q187 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q186
   have q188 := HeckeWeil.Money.protectCut _ q176 (HeckeWeil.Money.Translate.yes _ _ q187 ht)
   have q189 := HeckeWeil.Money.protectCut _ q170 q188 (HeckeWeil.Money.DB.evenNN q11 50)
   have q190 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q28) (HeckeWeil.Money.DB.evenPos _ 800 q189)
   have q191 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q31) q190
   have q192 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q191)
   have q193 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q148 _ q156) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q161 q164) q192
   have q194 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q142 q149 q152) q193
   have q195 := HeckeWeil.Money.stepLL _ _ _ q130 (HeckeWeil.Money.stepLL _ _ _ q137 q194)
   have q196 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q77 q104) q195
   have q197 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q41 q159 q38
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q39 _ q38
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q38)))
   have q198 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q197)
   have q199 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q40
   let q200 := HeckeWeil.Money.scale 0 q38
   have q201 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q200 _ q199)
   have q202 := HeckeWeil.Money.payLeft _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q33 _ q201)
   have q203 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q163 _ q202)
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q163 _ _ q19
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q98 _ q162 q19
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q89 _ q60 q19 q86)))
   have q204 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q28) (HeckeWeil.Money.DB.evenNN q12 400)
   have q205 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 1 0 q31) q204
   have q206 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addNP _ _ q205 q190) q188
   have q207 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q206)
   let q208 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q40
   let q209 := q33 + (q159 + (q200 + q208))
   have q210 := HeckeWeil.Money.payRight _ _ _ q209 _ (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ _ q134 q45
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q46 q154 q45
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q45)))
   let q211 := q15 + (q85 + q20)
   let q212 := q60 + q211
   have q213 := HeckeWeil.Money.payRight _ _ _ (q162 + q212) _ q210
   have q214 := HeckeWeil.Money.payLeaf 10633823966279326983230456482242756607999999999999999999999999999999999999999999999999999999999999981897828785723376089907129321148510571069440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q215 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q214)
   let q216 := HeckeWeil.Money.scale 0 q45
   let q217 := q216 + q154
   let q218 := q217 + q134
   have q219 := HeckeWeil.Money.payLeft _ _ _ (q209 + q218) _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q215)
   have q220 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ _ q159 q38
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q200 q39 q208 q38
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q38)))
   let q221 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q147) + q212
   have q222 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q220)
   have q223 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q37) q206
   have q224 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q223)
   have q225 := HeckeWeil.Money.payLe _ _ _ _ _ _ q213 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q219 q222) q224
   have q226 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q198 q203 q207) q225
   let q227 := HeckeWeil.Money.scale 0 q52 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q228 := HeckeWeil.Money.payLeft _ _ _ (q51 + q227) _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q154 q216 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q153 _
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
   let q229 := q33 + (q159 + (q39 + q208))
   have q230 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q228)
   have q231 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q227 _ q51 q52 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q53 _ q52
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q52)))
   have q232 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q231)
   let q233 := q153 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q234 := q216 + q233
   have q235 := HeckeWeil.Money.payRight _ _ _ q234 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q51 _ q227 q50
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q50))
   have q236 := HeckeWeil.Money.payRight _ _ _ q221 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q235)
   have q245 := fun (q237 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q238 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q240 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q237 :); have q241 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q238 :);
     have q244 := (fun (q239 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q242 := (HeckeWeil.Money.stepTL _ _ _ q241 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q239) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q240 q242) :) :); (HeckeWeil.Money.refuteLe _ _ q244 :)
   have q246 := HeckeWeil.Money.protectCut _ q245 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q247 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q248 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q249 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q248
   have q250 := HeckeWeil.Money.NormLemma.tr _ _ _ q249 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q251 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q250
   have q252 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q251) (HeckeWeil.Money.NormLemma.rr q5)
   have q253 := HeckeWeil.Money.Translate.yes _ _ q252 (Param.t_big p)
   have q254 := HeckeWeil.Money.DB.mulPP _ _ q246 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q253)
   have q255 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q254)
   have q256 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q230 q232) q236 q255
   have q257 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q258 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q147 _ q257)
   let q259 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q50
   let q260 := q259 + q227
   let q261 := q229 + (q234 + q260)
   have q262 := HeckeWeil.Money.payLeft _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q212 _ q258)
   let q263 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q147
   let q264 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q263 + q212 + q261
   have q265 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q264 (q221 + q261) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q262
   have q266 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q266
   have q268 := HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q267)
   let q269 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q263
   let q270 := q269 + q212
   have q271 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q264 (q270 + q261) 1
     (HeckeWeil.Money.payLeft _ _ _ q261 _ q268)
   have q272 := HeckeWeil.Money.payLt _ _ _ _ _ _ q265 q271 HeckeWeil.Money.LogConst.upper
   have q273 := HeckeWeil.Money.payRight _ _ _ q234 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q227 q259 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q274 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q273)
   have q275 := HeckeWeil.Money.payRight _ _ _ q234 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q54 q259 q52 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q53 _ q52
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q52)))
   have q276 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q275)
   have q277 := HeckeWeil.Money.payLe _ _ _ _ _ _ q274 q276 (@HeckeWeil.Money.DB.logPosLe _ q5 (@exp_pos _) q253)
   have q278 := HeckeWeil.Money.stepLT _ _ _ q256 (HeckeWeil.Money.stepTL _ _ _ q272 q277)
   let q279 := q259 + q54
   have q280 := HeckeWeil.Money.payLeft _ _ _ q279 _
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 _ q233 q216 q47
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q48 q153 _ q47 q143))
   have q281 := HeckeWeil.Money.payRight _ _ _ q270 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q280)
   have q282 := HeckeWeil.Money.DB.rpPos _ q5 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q283 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q5)
   have q284 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q283
   have q285 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q284
   have q286 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q11) q285
   have q287 := HeckeWeil.Money.Translate.yes _ _ q286 (Param.r_eq p)
   have q288 := HeckeWeil.Money.DB.logPosLe _ _ q282 (HeckeWeil.Money.flipEq _ _ q287)
   have q289 := HeckeWeil.Money.payLe _ _ _ _ _ _ q281 (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q270 _ _ q23
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q212 _ q269 q23
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440000 q60 q61 q211 q23
     (HeckeWeil.Money.payRight _ _ _ q26 _ q24)))) q288
   have q290 := HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429438267 q6
   have q291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q290
   have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q291
   have q293 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q292
   let q294 := q61 + q211
   let q295 := q48 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q296 := q216 + q295
   let q297 := q296 + q279
   let q298 := q229 + q297
   have q299 := HeckeWeil.Money.payLeft _ _ _ q298 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q293)
   have q300 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429438267 _) q299 q254
   have q301 := HeckeWeil.Money.payLeft _ _ _ q297 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q160 _ q33 q40
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q41 _ q159 q40
     (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q208 q39 q40 q199)))
   let q302 := HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429438267 q6 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (log 1)
   let q303 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q302) + q294
   have q304 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q305 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q302 _ q304)
   let q306 := q33 + q160 + q297
   have q307 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q305)
   let q308 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6380294379767596189938273889345653964799999999999999999999999999999999999999999999999999999999999943141368605263089793746078407707270127288320
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q302) + q294
   have q309 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 1 (q303 + q306) (q308 + q306) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q307
   have q310 := HeckeWeil.Money.payRight _ _ _ q33 _ (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q159 _ q41 q35
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q35))
   have q311 := HeckeWeil.Money.payRight _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q297 _ q310)
   let q313 := HeckeWeil.Money.scale 2 q31
   let q317 := HeckeWeil.Money.scale 2 q34
   let q318 := HeckeWeil.Money.scale 0 q31
   let q319 := HeckeWeil.Money.scale 1 q36
   have q320 := HeckeWeil.Money.payScale 1 1 (q318 + (q317 + q319)) (q318 + (HeckeWeil.Money.scale 3 q34 + q319)) q34 (@HeckeWeil.Money.payRight 1 _ _ _ q34 (@HeckeWeil.Money.payLeft 1 q317 _ _ q34 (@HeckeWeil.Money.payLeaf 2 1 q34)))
   let q322 := HeckeWeil.Money.scale 0 q36
   have q323 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeaf 3 1 q34)
   have q324 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q34 + q322) _ (HeckeWeil.Money.payLeaf 0 1 q31)
   have q325 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q318 _ q323) q324
   have q327 := HeckeWeil.Money.payScale 1 2 (q313 + (q317 + q322)) (q313 + (HeckeWeil.Money.scale 4 q34 + q322)) q34 (@HeckeWeil.Money.payRight 2 _ _ q313 q34 (@HeckeWeil.Money.payLeft 2 q317 _ q322 q34 (@HeckeWeil.Money.payLeaf 2 2 q34)))
   have q332 := fun (q312 : HeckeWeil.Money.scale 1 q34 = q313) (q314 : q36 = q36) (q315 : 0 < q31) => have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q31 (@HeckeWeil.Money.payLeft 2 _ q313 _ q31
     (@HeckeWeil.Money.payLeaf 0 2 q31))) q320 (@HeckeWeil.Money.flipEq _ q313 q312) :); have q326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q318 q36 (@HeckeWeil.Money.payRight 1 _ q319 _ q36
     (@HeckeWeil.Money.payLeaf 0 1 q36))) q325 (HeckeWeil.Money.weakenEq _ _ q314) :); have q331 := (fun (q316 : q317 ≤ q36) => have q328 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q327 (@HeckeWeil.Money.payRight 1 _ _ q313 q36
     (@HeckeWeil.Money.payRight 1 q322 q319 q317 q36 (@HeckeWeil.Money.payLeaf 0 1 q36))) q316 :); have q329 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q31 (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payLeft 1 _ q313 _ q31 (@HeckeWeil.Money.payLeaf 1 1 q31)) q315) q328 :); have q330 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q321 q326) q329 :); (HeckeWeil.Money.crash _ q330 :) :);
     (HeckeWeil.Money.refuteLe _ _ q331 :)
   have q333 := HeckeWeil.Money.protectCut _ q332 (HeckeWeil.Money.DB.mulScale 1 0 q31) (HeckeWeil.Money.NormLemma.rr q36) q190
   have q334 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q36) _ q317 _ (@HeckeWeil.Money.Bridge.dyadic _ q34 q35 (@HeckeWeil.Money.Bridge.right q34) 1) (HeckeWeil.Money.DB.addNP _ _ q205 q190) q333
   have q335 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q303 _ q301) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q309 q311) q334
   have q336 := HeckeWeil.Money.stepLT _ _ _ q289 (HeckeWeil.Money.stepTT _ _ _ q300 q335)
   have q337 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q50
   have q338 := HeckeWeil.Money.payRight _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q54 _ q337)
   let q339 := HeckeWeil.Money.scale 6380294379767596189938273889345653964800000000000000000000000000000000000000000000000000000000000018624164365133343513045687326651821865304064 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q302
   let q340 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q339 + q294
   have q341 := HeckeWeil.Money.payRight _ _ _ q340 _ (HeckeWeil.Money.payRight _ _ _ q43 _ q338)
   have q342 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q343 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q342
   have q344 := HeckeWeil.Money.payLeft _ _ _ q294 _ (HeckeWeil.Money.payLeft _ _ _ q339 _ q343)
   let q345 := q43 + q297
   have q346 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q341 (HeckeWeil.Money.payLeft _ _ _ q345 _ q344)
   have q347 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964799999999999999999999999999999999999999999999999999999999999943141368605263089793746078407707270127288320 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q348 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q302 _ q347)
   have q349 := HeckeWeil.Money.payLeft _ _ _ q345 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q348)
   let q350 := q308 + q345
   have q351 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q350
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q339 + q294 + q345) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q349
   have q352 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q346 (HeckeWeil.Money.payNeg _ _ _ _ q351)
   let q353 := q43 + (q296 + q55)
   let q354 := q50 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q355 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q340 + q353) q350 q354 q352
   have q356 := HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429438267 1733 q6
   have q357 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q356
   have q358 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6380294379767596189938273889345653964800000000000000000000000000000000000000000000000000000000000018624164365133343513045687326651821865304064 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q357
   have q359 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q358
   have q360 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeft _ _ _ q294 _ q359)
   have q361 := HeckeWeil.Money.payLe _ _ _ _ _ _ q355 q360 (@HeckeWeil.Money.Bridge.tangent _ q6 q50 (@HeckeWeil.Money.Bridge.right q6) 128 q254)
   have q362 := HeckeWeil.Money.payRight _ _ _ q61 _ (@HeckeWeil.Money.payRight 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q21 _ q15 q17
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 _ q85 q20 q17
     (@HeckeWeil.Money.payLeaf 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q17)))
   let q363 := q7 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)
   let q364 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 6380294379767596189938273889345653964800000000000000000000000000000000000000000000000000000000000018624164365133343513045687326651821865304064
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363)
   have q365 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payRight _ _ _ q364 _ q362)
   have q366 := HeckeWeil.Money.payLeaf 6380294379767596189938273889345653964800000000000000000000000000000000000000000000000000000000000018624164365133343513045687326651821865304064 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q367 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q363 _ q366)
   have q368 := HeckeWeil.Money.payLeft _ _ _ q353 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q367)
   let q369 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q363) + q62
   have q370 := HeckeWeil.Money.payScale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 1 (q364 + q62 + q353) (q369 + q353) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q368
   have q371 := HeckeWeil.Money.payRight _ _ _ q43 _ (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q296 _ q55 q45
     (@HeckeWeil.Money.payLeft 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q216 q46 q295 q45
     (@HeckeWeil.Money.payLeaf 0 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981047122868421029931248692802569090042429440 q45)))
   have q372 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q370 (HeckeWeil.Money.payRight _ _ _ q369 _ q371)
   have q373 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q13) (HeckeWeil.Money.DB.evenPos _ 390 q189)
   let q375 := HeckeWeil.Money.NormLemma.qp 1 0 * q172
   let q376 := q375 + q44
   let q379 := HeckeWeil.Money.scale 2 q375
   let q381 := HeckeWeil.Money.scale 2 q44
   have q382 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q376 + HeckeWeil.Money.scale 2 q16) _ (@HeckeWeil.Money.payLeft 2 q379 _ q381 q375 (@HeckeWeil.Money.payLeaf 2 2 q375))
   have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q375) _ (HeckeWeil.Money.payLeaf 2 2 q44)
   have q384 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q376 + HeckeWeil.Money.scale 2 q16) _ q383
   let q386 := HeckeWeil.Money.scale 4 q44
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q376) _ (HeckeWeil.Money.payLeaf 0 2 q16)
   have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q375 + q386) _ q387
   have q389 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payLeaf 0 2 q376)
   have q390 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q375 + q386) _ q389
   let q392 := q379 + q386
   let q393 := HeckeWeil.Money.scale 2 q376
   let q394 := q393 + HeckeWeil.Money.scale 0 q16
   have q395 := HeckeWeil.Money.payScale 1 2 (q392 + q394) (HeckeWeil.Money.scale 4 q375 + q386 + q394) q375 (@HeckeWeil.Money.payLeft 2 _ _ _ q375 (@HeckeWeil.Money.payLeft 2 q379 _ q386 q375 (@HeckeWeil.Money.payLeaf 2 2 q375)))
   have q400 := fun (q374 : q376 = q376) (q377 : q16 < q376) (q378 : q379 < q16) => have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q376 (@HeckeWeil.Money.payLeft 2 _ _ _ q376
     (@HeckeWeil.Money.payLeaf 0 2 q376))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q382 q384) (HeckeWeil.Money.weakenEq _ _ q374) :); have q391 := (HeckeWeil.Money.stepLT _ _ _ q385 (HeckeWeil.Money.payLt _ _ _ _ _ _ q388 q390 q377) :);
     have q396 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q395 (@HeckeWeil.Money.payRight 1 q394 _ q392 q16 (@HeckeWeil.Money.payRight 1 _ _ q393 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))) q378 :); have q399 := (fun (q380 : q381 ≤ q16) =>
     have q397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q44 (@HeckeWeil.Money.payLeft 2 _ q392 _ q44 (@HeckeWeil.Money.payRight 2 q381 q386 q379 q44 (HeckeWeil.Money.payLeaf 2 2 q44))))
     (@HeckeWeil.Money.payRight 1 _ _ _ q16 (@HeckeWeil.Money.payRight 1 _ _ q393 q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) q380 :); have q398 := (HeckeWeil.Money.stepTT _ _ _ q391 (HeckeWeil.Money.stepTL _ _ _ q396 q397) :);
     (HeckeWeil.Money.crash _ q398 :) :); (HeckeWeil.Money.refuteLe _ _ q399 :)
   have q401 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q18 (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.tr _ _ q18
     (@HeckeWeil.Money.NormLemma.co _ _ q172 q186) (@HeckeWeil.Money.NormLemma.iviv q18)))
   have q402 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q182 (Nat.cast (OfNat.ofNat (nat_lit 800)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 800) (@HeckeWeil.Money.NormLemma.tr _ _ q28
     (@HeckeWeil.Money.NormLemma.co₂ _ q182 q12 _ _ q179 (@HeckeWeil.Money.NormLemma.qp_nat 799)) (@HeckeWeil.Money.NormLemma.rpnat q12 799))
   have q403 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q402)
   have q404 := HeckeWeil.Money.NormLemma.tr _ _ _ q403 (HeckeWeil.Money.NormLemma.ti1' q31)
   have q405 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 q4) q404
   have q406 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q405
   have q407 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q406 q405
   have q408 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q401 q407
   have q409 := HeckeWeil.Money.NormLemma.tr _ _ _ q408 (@HeckeWeil.Money.NormLemma.tr _ _ q44 (@HeckeWeil.Money.NormLemma.tiass _ q18 q36) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q37 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q18 q36)))
   have q410 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q186
   have q411 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q410 q409
   have q412 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 390 :)
   have q413 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q182 (Nat.cast (OfNat.ofNat (nat_lit 390)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 390) (@HeckeWeil.Money.NormLemma.tr _ _ q13
     (@HeckeWeil.Money.NormLemma.co₂ _ q182 q12 _ _ q179 (@HeckeWeil.Money.NormLemma.qp_nat 389)) (@HeckeWeil.Money.NormLemma.rpnat q12 389))
   have q414 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q413)
   have q415 := HeckeWeil.Money.NormLemma.tr _ _ _ q414 (HeckeWeil.Money.NormLemma.ti1' q16)
   have q416 := HeckeWeil.Money.Translate.r_le _ _ _ _ q411 (HeckeWeil.Money.NormLemma.tr _ _ _ q412 q415)
   let q419 := log q375
   let q420 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q419
   have q425 := fun (q418 : q420 < q17) (q421 : 0 < q16) => have q424 := (fun (q422 : q16 ≤ q379) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q16 q17 (HeckeWeil.Money.Bridge.right q16) _ q379 q420
     (@HeckeWeil.Money.Bridge.dyadic _ q375 q419 (@HeckeWeil.Money.Bridge.right q375) 1) q421 q422) q418 :); (HeckeWeil.Money.refuteLe _ _ q424 :)
   let q427 := HeckeWeil.Money.scale 100 q23
   let q428 := HeckeWeil.Money.scale 390 q25
   let q429 := -q14
   let q430 := HeckeWeil.Money.scale 400 q25
   let q431 := log q172
   let q432 := log (HeckeWeil.Money.NormLemma.qp 1 0) + q431
   let q452 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q6
   let q453 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q452
   let q454 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q453
   let q455 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q26
   have q456 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q23
   let q457 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q14
   have q458 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q456)
   let q459 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19
   let q460 := q85 + q459
   let q461 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q431
   let q462 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q419
   let q463 := q461 + q462
   let q464 := q460 + q463
   let q465 := q154 + q55
   let q466 := q464 + q465
   have q467 := HeckeWeil.Money.payLeft _ _ _ q466 _ (HeckeWeil.Money.payRight _ _ _ q454 _ q458)
   let q468 := q59 + q457
   let q469 := q455 + q468
   let q470 := q454 + q469
   let q471 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q23 + q457
   let q472 := q455 + q471
   let q473 := q454 + q472
   have q474 := HeckeWeil.Money.payScale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999620942457368420598624973856051381800848588800 100 (q470 + q466) (q473 + q466) q23 q467
   have q475 := HeckeWeil.Money.payRight _ _ _ q454 _ (@HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999620942457368420598624973856051381800848588800 q455 _ q468 q25
     (@HeckeWeil.Money.payRight 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999620942457368420598624973856051381800848588800 q26 _ _ q25
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999620942457368420598624973856051381800848588800 q25)))
   have q477 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q14
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 1743947130469809625249794863087812083711999999999999999999999999999999999999999999999999999999999984458640752105244543623928098106653834792140800 q25) _ (HeckeWeil.Money.payRight _ _ _ q59 _ q477)
   have q479 := HeckeWeil.Money.payLeft _ _ _ q466 _ (HeckeWeil.Money.payRight _ _ _ q454 _ q478)
   let q480 := q59 + q70
   have q481 := HeckeWeil.Money.payLeaf 1743947130469809625249794863087812083711999999999999999999999999999999999999999999999999999999999984458640752105244543623928098106653834792140800 1658876538739575009383951211229870030847999999999999999999999999999999999999999999999999999999999985216755837368403346373980386003890233094963200 q25
   have q482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q481
   have q483 := HeckeWeil.Money.payRight _ _ _ q454 _ (HeckeWeil.Money.payLeft _ _ _ q480 _ q482)
   let q484 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q92
   have q485 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 390
     (q454 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 1743947130469809625249794863087812083711999999999999999999999999999999999999999999999999999999999984458640752105244543623928098106653834792140800 q25 + q480) + q466) (q454 + (q484 + q480) + q466) q25
     (HeckeWeil.Money.payLeft _ _ _ q466 _ q483)
   have q487 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q466 q14
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q454 q14
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q480 q468 q484 q14 (HeckeWeil.Money.payRight _ _ _ q59 _ q477))))
   have q488 := HeckeWeil.Money.payLeft _ _ _ q465 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q460 _ q463 q17
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q85 _ q459 q17
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17)))
   let q489 := q454 + (q484 + q468)
   have q491 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q25
   have q492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q491
   have q493 := HeckeWeil.Money.payRight _ _ _ q454 _ (HeckeWeil.Money.payLeft _ _ _ q468 _ q492)
   let q494 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17 + q459
   let q495 := q494 + q463 + q465
   have q496 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 400 (q470 + q495) (q489 + q495) q25
     (HeckeWeil.Money.payLeft _ _ _ q495 _ q493)
   have q497 := HeckeWeil.Money.payLeft _ _ _ q465 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q494 _ q463 q19
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q459 _ _ q19
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19)))
   have q500 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19) _
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q461 q462 q431
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q431))
   have q501 := HeckeWeil.Money.payRight _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q500)
   let q502 := HeckeWeil.Money.scale 0 q431
   have q503 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q19
   have q504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17) _ q503
   have q505 := HeckeWeil.Money.payLeft _ _ _ (q502 + q462) _ q504
   have q506 := HeckeWeil.Money.payRight _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q465 _ q505)
   let q508 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q453
   let q509 := q508 + q469
   let q510 := q494 + (q502 + q462)
   let q511 := q510 + q465
   let q512 := q509 + q511
   have q513 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q512 (q470 + q511) 1
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q470 _ _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q454 q469 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q453 _ q114)))
   have q514 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q512 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q453 + q469 + q511)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q509 _ q511 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q508 _ q469 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q453 _ q123)))
   have q516 := HeckeWeil.Money.payRight _ _ _ q154 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q54 _ q51 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q53 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q517 := HeckeWeil.Money.payRight _ _ _ q509 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q516)
   let q519 := q510 + (q154 + q134)
   have q520 := HeckeWeil.Money.payLeft _ _ _ q519 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q469 _ q508 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q455 _ q468 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q26 _ q131)))
   let q522 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q26
   let q523 := q522 + q468
   have q524 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q6
   have q525 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q524
   have q526 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q525
   have q527 := HeckeWeil.Money.payLeft _ _ _ q519 _ (HeckeWeil.Money.payLeft _ _ _ q523 _ q526)
   have q528 := HeckeWeil.Money.payRight _ _ _ q510 _
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q154 _ q134 q47
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q153 _ _ q47
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q47)))
   let q529 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146) + q523
   let q533 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q47
   let q534 := q533 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q535 := q534 + q134
   have q536 := HeckeWeil.Money.payLeft _ _ _ q535 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q494 q419
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q462 q502 q419
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q419)))
   have q537 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q538 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q537)
   let q539 := HeckeWeil.Money.scale 0 q419
   have q540 := HeckeWeil.Money.payLeft _ _ _ (q494 + (q502 + q539) + q535) _ (HeckeWeil.Money.payLeft _ _ _ q523 _ q538)
   have q541 := HeckeWeil.Money.payLeft _ _ _ q535 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q494 q431
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q502 q461 q539 q431
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q431)))
   let q542 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146) + q523
   have q543 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q540 (HeckeWeil.Money.payRight _ _ _ q542 _ q541)
   let q545 := q461 + q539
   let q546 := q494 + q545
   have q547 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q548 := HeckeWeil.Money.payLeft _ _ _ (q51 + q227) _ (HeckeWeil.Money.payRight _ _ _ q533 _ q547)
   have q549 := HeckeWeil.Money.payRight _ _ _ q542 _ (HeckeWeil.Money.payRight _ _ _ q546 _ q548)
   have q550 := HeckeWeil.Money.payRight _ _ _ q534 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q227 _ q51 q52 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q53 _ q52
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q52)))
   have q551 := HeckeWeil.Money.payRight _ _ _ q542 _ (HeckeWeil.Money.payRight _ _ _ q546 _ q550)
   let q552 := q533 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q553 := HeckeWeil.Money.payRight _ _ _ q552 _ (HeckeWeil.Money.payLeft _ _ _ q227 _ q337)
   have q554 := HeckeWeil.Money.payRight _ _ _ q542 _ (HeckeWeil.Money.payRight _ _ _ q546 _ q553)
   let q556 := q546 + (q552 + q260)
   have q557 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ _ q146 _ q257)
   have q558 := HeckeWeil.Money.payLeft _ _ _ q556 _ (HeckeWeil.Money.payLeft _ _ _ q523 _ q557)
   let q559 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146
   let q560 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q559 + q523 + q556
   have q561 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q560 (q542 + q556) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q558
   let q562 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q559
   let q563 := q562 + q523
   have q564 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q560 (q563 + q556) 1
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q556 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q523 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q559 _ q267)))
   have q565 := HeckeWeil.Money.payRight _ _ _ q552 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q227 q259 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q566 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q546 _ q565)
   have q567 := HeckeWeil.Money.payRight _ _ _ q552 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q54 q259 q52 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q53 _ q52
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q52)))
   have q568 := HeckeWeil.Money.payRight _ _ _ q563 _ (HeckeWeil.Money.payRight _ _ _ q546 _ q567)
   have q571 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q47
   have q572 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q571
   have q573 := HeckeWeil.Money.payRight _ _ _ q546 _ (HeckeWeil.Money.payLeft _ _ _ q279 _ q572)
   let q575 := q522 + q471
   have q576 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858878267 q6
   have q577 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q576
   have q578 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q577
   let q579 := q233 + q279
   let q580 := q546 + q579
   have q581 := HeckeWeil.Money.payLeft _ _ _ q580 _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q578)
   have q583 := HeckeWeil.Money.payLeft _ _ _ q545 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q85 _ q459 q17
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17))
   let q584 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858878267 q6
   let q585 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584) + q575
   have q586 := HeckeWeil.Money.payRight _ _ _ q585 _ (HeckeWeil.Money.payLeft _ _ _ q579 _ q583)
   have q587 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q588 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q584 _ q587)
   let q589 := q460 + q545 + q579
   have q590 := HeckeWeil.Money.payLeft _ _ _ q589 _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q588)
   let q591 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584) + q575
   have q592 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q585 + q589) (q591 + q589) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q590
   have q593 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q419
   have q594 := HeckeWeil.Money.payRight _ _ _ q460 _ (HeckeWeil.Money.payRight _ _ _ q461 _ q593)
   have q595 := HeckeWeil.Money.payRight _ _ _ q591 _ (HeckeWeil.Money.payLeft _ _ _ q579 _ q594)
   let q597 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584
   let q598 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q597 + q575
   have q599 := HeckeWeil.Money.payRight _ _ _ q598 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q579 q464 q50 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q55 q279 q233 q50
     (HeckeWeil.Money.payLeft _ _ _ q54 _ q337)))
   let q600 := q464 + q579
   have q601 := HeckeWeil.Money.payLeft _ _ _ q600 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q575 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q597 _ q343))
   have q602 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q603 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q584 _ q602)
   have q604 := HeckeWeil.Money.payLeft _ _ _ q600 _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q603)
   let q605 := q591 + q600
   have q606 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q605
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q597 + q575 + q600) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q604
   have q607 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q599 q601) (HeckeWeil.Money.payNeg _ _ _ _ q606)
   let q608 := q464 + (q233 + q55)
   have q609 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q598 + q608) q605 q354 q607
   have q610 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858878267 1733 q6
   have q611 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q610
   have q612 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q611
   have q613 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payLeft _ _ _ q575 _ q612)
   have q614 := HeckeWeil.Money.payLeft _ _ _ q471 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q26 _ q131)
   let q615 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q452)
   have q616 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payRight _ _ _ q615 _ q614)
   have q617 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q618 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q452 _ q617)
   have q619 := HeckeWeil.Money.payLeft _ _ _ q608 _ (HeckeWeil.Money.payLeft _ _ _ q472 _ q618)
   have q620 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q615 + q472 + q608) (q473 + q608) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q619
   have q621 := HeckeWeil.Money.payRight _ _ _ q473 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q465 q464 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q233 q154 q55 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q153 _ q547)))
   have q622 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q630 := fun (q426 : q25 = q427 → q14 = q428 → q17 = q429 → q19 = q430 → q431 = -q19 → q47 = q6 → q419 = q432 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q47 ≤ q23 → 0 < q6 → q17 ≤ q420 → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q433 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q354 ≤ q6)
     (q434 : q50 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q52) (q435 : 0 < q6) (q436 : q419 = q432) (q437 : q47 ≤ q23) (q438 : q47 = q6) (q439 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q52) (q440 : HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q441 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q442 : log 1 = 0) (q443 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q444 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q445 : q431 = -q19) (q446 : q19 = q430) (q447 : q17 = q429) (q448 : q14 = q428) (q449 : q25 = q427) (q450 : @LT.lt ℝ _ 0 1) => have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q474 (HeckeWeil.Money.payLeft _ _ _ q466 _ q475)
     (HeckeWeil.Money.flipEq _ _ q449) :); have q486 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q479 q485 (HeckeWeil.Money.weakenEq _ _ q448) :); have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q487 (HeckeWeil.Money.payRight _ _ _ q489 _ q488)
     (HeckeWeil.Money.flipEq _ _ q447) :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q496 (HeckeWeil.Money.payRight _ _ _ q470 _ q497) (HeckeWeil.Money.flipEq _ _ q446) :); have q499 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q476 q486) (HeckeWeil.Money.stepLL _ _ _ q490 q498) :); have q507 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q501 (HeckeWeil.Money.payNeg _ _ _ _ q506) (@HeckeWeil.Money.weakenEq q431 _ q445) :);
     have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q513 q514 (@HeckeWeil.Money.flipEq _ _ q444) :); have q518 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q509 _ q511 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q508 _ q469 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q453 _ q123))) q517 (@HeckeWeil.Money.flipEq _ _ q443) :);
     have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q520 (HeckeWeil.Money.flipEq _ _ q442) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q527
     (HeckeWeil.Money.payRight _ _ _ q529 _ q528) (HeckeWeil.Money.flipEq _ _ q438) :); have q531 := (HeckeWeil.Money.stepLL _ _ _ q518 (HeckeWeil.Money.stepLL _ _ _ q521 q530) :); have q532 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q507 q515) q531 :); have q544 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q529 _ q536) q543 (HeckeWeil.Money.weakenEq _ _ q436) :); have q555 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q549 q551) q554 (@HeckeWeil.Money.flipEq q50 _ q434) :); have q569 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q561 q564 q440)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q566 q568 q439) :); have q570 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q544 q555) q569 :); have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q563 _ q573) (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q563 _ _ q23
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q523 _ q562 q23
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q468 q471 q522 q23
     (HeckeWeil.Money.payLeft _ _ _ q457 _ q456)))) q437 :); have q582 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858878267 _) q581 q435 :); have q629 := (fun (q451 : q17 ≤ q420) =>
     have q596 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q586 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q592 q595) q451 :); have q623 := (q426 q449 q448 q447 q446 q445 q438 q436 q441 q437 q435 q451 :);
     have q624 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q622 2) q450 q623 :);
     have q625 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q616 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q620 q621) q624 :); have q626 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q609 q613 q433) q625 :);
     have q627 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q574 q582) (HeckeWeil.Money.stepLL _ _ _ q596 q626) :); have q628 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q499 q532)
     (HeckeWeil.Money.stepTT _ _ _ q570 q627) :); (HeckeWeil.Money.crash _ q628 :) :); (HeckeWeil.Money.refuteLe _ _ q629 :)
   let q643 := HeckeWeil.Money.scale 8862000 q6
   let q644 := HeckeWeil.Money.scale 3544800 q25
   have q645 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payLeaf 0 8862000 q23)
   have q646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q643 _ q645)
   let q647 := HeckeWeil.Money.scale 8862 q14
   let q648 := HeckeWeil.Money.scale 8862 q17
   let q649 := HeckeWeil.Money.scale 8862 q19
   let q650 := q648 + q649
   let q651 := q647 + q650
   let q652 := HeckeWeil.Money.scale 8862 q431
   let q653 := HeckeWeil.Money.scale 8862000 q47
   let q654 := HeckeWeil.Money.scale 8862 q419 + q653
   let q655 := q652 + q654
   let q656 := q651 + q655
   let q657 := q644 + q59
   let q658 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q643 + q657)
   let q659 := q643 + (q644 + HeckeWeil.Money.scale 8862000 q23)
   have q660 := HeckeWeil.Money.payScale 88620 100 (q658 + q656) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q659 + q656) q23 (HeckeWeil.Money.payLeft _ _ _ q656 _ q646)
   have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 88620 q657 _ q643 q25
     (@HeckeWeil.Money.payLeft 88620 q644 _ q59 q25 (@HeckeWeil.Money.payLeaf 3544800 88620 q25)))
   let q663 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q643 + (HeckeWeil.Money.scale 3633420 q25 + q59))
   have q664 := HeckeWeil.Money.payRight _ _ _ q663 _ (@HeckeWeil.Money.payLeft 8862 _ q651 q655 q14 (@HeckeWeil.Money.payLeft 8862 q70 q647 q650 q14 (@HeckeWeil.Money.payLeaf 0 8862 q14)))
   have q665 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 3456180 _ _ q643 q25
     (@HeckeWeil.Money.payLeft 3456180 _ _ q59 q25 (@HeckeWeil.Money.payLeaf 3633420 3456180 q25)))
   let q666 := q70 + q650 + q655
   let q667 := HeckeWeil.Money.scale 7089600 q25 + q59
   let q668 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q643 + q667)
   have q669 := HeckeWeil.Money.payScale 8862 390 (q663 + q666) (q668 + q666) q25 (HeckeWeil.Money.payLeft _ _ _ q666 _ q665)
   have q671 := HeckeWeil.Money.payRight _ _ _ q668 _ (@HeckeWeil.Money.payLeft 8862 _ q651 q655 q14 (@HeckeWeil.Money.payLeft 8862 q70 q647 q650 q14 (@HeckeWeil.Money.payLeaf 0 8862 q14)))
   have q672 := HeckeWeil.Money.payLeft _ _ _ q655 _ (@HeckeWeil.Money.payRight 8862 q650 _ q647 q17 (@HeckeWeil.Money.payLeft 8862 q648 _ q649 q17 (@HeckeWeil.Money.payLeaf 8862 8862 q17)))
   have q675 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payLeft 3544800 q644 _ q59 q25 (@HeckeWeil.Money.payLeaf 3544800 3544800 q25))
   have q676 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q675
   let q677 := q647 + (HeckeWeil.Money.scale 17724 q17 + q649)
   let q678 := q677 + q655
   have q679 := HeckeWeil.Money.payScale 8862 400 (q658 + q678) (q668 + q678) q25 (HeckeWeil.Money.payLeft _ _ _ q678 _ q676)
   have q680 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 q17) _ (HeckeWeil.Money.payLeaf 8862 8862 q19)
   have q681 := HeckeWeil.Money.payLeft _ _ _ q655 _ (HeckeWeil.Money.payRight _ _ _ q647 _ q680)
   have q683 := HeckeWeil.Money.payLeft _ _ _ q654 _ (HeckeWeil.Money.payLeaf 0 8862 q431)
   have q684 := HeckeWeil.Money.payRight _ _ _ (q647 + (HeckeWeil.Money.scale 17724 q17 + HeckeWeil.Money.scale 17724 q19)) _ q683
   let q686 := q502 + q654
   have q687 := HeckeWeil.Money.payLeft _ _ _ q657 _ (HeckeWeil.Money.payLeaf 0 8862000 q6)
   have q688 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q687
   have q689 := HeckeWeil.Money.payLeft _ _ _ (q677 + q686) _ q688
   have q690 := HeckeWeil.Money.payRight _ _ _ q677 _ (@HeckeWeil.Money.payRight 8862000 q654 _ q502 q47 (@HeckeWeil.Money.payRight 8862000 q653 _ _ q47 (@HeckeWeil.Money.payLeaf 8862000 8862000 q47)))
   let q691 := q146 + q657
   let q692 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691
   have q695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724000 q47) _ (HeckeWeil.Money.payLeaf 0 8862 q419)
   have q696 := HeckeWeil.Money.payRight _ _ _ q677 _ (HeckeWeil.Money.payRight _ _ _ q502 _ q695)
   let q697 := q539 + HeckeWeil.Money.scale 17724000 q47
   have q698 := HeckeWeil.Money.payLeaf 27724 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q699 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q698
   have q700 := HeckeWeil.Money.payLeft _ _ _ (q677 + (q502 + q697)) _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q699)
   have q701 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q700 (@HeckeWeil.Money.payRight 8862 _ _ _ q431 (@HeckeWeil.Money.payRight 8862 _ _ q677 q431 (@HeckeWeil.Money.payLeft 8862 q502 q652 q697 q431 (HeckeWeil.Money.payLeaf 0 8862 q431))))
   let q703 := q677 + (q652 + q697)
   have q704 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 1)
   have q705 := HeckeWeil.Money.payLeft _ _ _ q703 _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q704)
   let q706 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691 + q703
   let q707 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691
   have q708 := HeckeWeil.Money.payScale 1 6931 q706 (q707 + q703) 1 q705
   have q709 := HeckeWeil.Money.payLeaf 36586 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q710 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q709
   have q711 := HeckeWeil.Money.payLeft _ _ _ q703 _ (HeckeWeil.Money.payLeft _ _ _ q691 _ q710)
   let q712 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q691
   have q713 := HeckeWeil.Money.payScale 1 10000 q706 (q712 + q703) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q711
   have q714 := HeckeWeil.Money.payRight _ _ _ q677 _ (@HeckeWeil.Money.payRight 8862000 _ q697 q652 q47 (@HeckeWeil.Money.payRight 8862000 q653 _ q539 q47 (@HeckeWeil.Money.payLeaf 8862000 8862000 q47)))
   let q717 := q652 + (q539 + q653)
   let q718 := q677 + q717
   have q719 := HeckeWeil.Money.payZero 8862000 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q146 + (q644 + HeckeWeil.Money.scale 8862000 q23)) + q718)
   have q720 := HeckeWeil.Money.payLeft _ _ _ (q644 + HeckeWeil.Money.scale 8862000 q23) _ (HeckeWeil.Money.payLeaf 0 8862000 q6)
   have q721 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q720
   have q723 := HeckeWeil.Money.payLeft _ _ _ q717 _ (@HeckeWeil.Money.payRight 8862 q650 _ q647 q17 (@HeckeWeil.Money.payLeft 8862 q648 _ q649 q17 (@HeckeWeil.Money.payLeaf 8862 8862 q17)))
   let q724 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q659
   let q725 := q651 + q717
   have q726 := HeckeWeil.Money.payLeaf 46586 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q726
   have q728 := HeckeWeil.Money.payLeft _ _ _ q725 _ (HeckeWeil.Money.payLeft _ _ _ q659 _ q727)
   let q729 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q659
   have q730 := HeckeWeil.Money.payScale 8862 1 (q724 + q725) (q729 + q725) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q728
   have q731 := HeckeWeil.Money.payRight _ _ _ q651 _ (@HeckeWeil.Money.payRight 8862 _ q654 q652 q419 (@HeckeWeil.Money.payLeft 8862 q539 _ q653 q419 (HeckeWeil.Money.payLeaf 0 8862 q419)))
   have q732 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q730 (HeckeWeil.Money.payRight _ _ _ q729 _ q731)
   have q734 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q734
   have q736 := HeckeWeil.Money.payLeft _ _ _ q656 _ (HeckeWeil.Money.payLeft _ _ _ q659 _ q735)
   have q737 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q659 + q656) (q729 + q656) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q736
   have q743 := fun (q631 : q25 = q427) (q632 : q14 = q428) (q633 : q17 = q429) (q634 : q19 = q430) (q635 : q431 = -q19) (q636 : q47 = q6) (q637 : q419 = q432) (q638 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q639 : q47 ≤ q23) (q640 : 0 < q6) (q641 : q17 ≤ q420) => have q662 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q660 (HeckeWeil.Money.payLeft _ _ _ q656 _ q661) (HeckeWeil.Money.flipEq _ _ q631) :);
     have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q664 q669 (HeckeWeil.Money.weakenEq _ _ q632) :); have q673 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q671) (HeckeWeil.Money.payRight _ _ _ q668 _ q672)
     (HeckeWeil.Money.flipEq _ _ q633) :); have q674 := (HeckeWeil.Money.stepLL _ _ _ q662 (HeckeWeil.Money.stepLL _ _ _ q670 q673) :); have q682 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q679 (HeckeWeil.Money.payRight _ _ _ q658 _ q681)
     (HeckeWeil.Money.flipEq _ _ q634) :); have q685 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q658 _ q684) (@HeckeWeil.Money.payNeg 8862 _ _ q19 (@HeckeWeil.Money.payRight 8862 _ _ q658 q19
     (@HeckeWeil.Money.payLeft 8862 q677 _ _ q19 (HeckeWeil.Money.payRight _ _ _ q647 _ q680)))) (@HeckeWeil.Money.weakenEq q431 _ q635) :); have q693 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q689 (HeckeWeil.Money.payRight _ _ _ q692 _ q690)
     (HeckeWeil.Money.flipEq _ _ q636) :); have q694 := (HeckeWeil.Money.stepLL _ _ _ q682 (HeckeWeil.Money.stepLL _ _ _ q685 q693) :); have q702 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q692 _ q696) q701
     (HeckeWeil.Money.weakenEq _ _ q637) :); have q715 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q712 _ q714) (@HeckeWeil.Money.payLeft 8862000 q712 _ _ q23 (@HeckeWeil.Money.payRight 8862000 q691 _ _ q23
     (@HeckeWeil.Money.payRight 8862000 q657 _ q146 q23 q645))) q639 :); have q716 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q708 q713 q638) q715 :); have q722 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q719
     (HeckeWeil.Money.payLeft _ _ _ q718 _ q721) q640 :); have q733 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q724 _ q723) q732 q641 :); have q742 := (fun (q642 : HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q738 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q737 (@HeckeWeil.Money.payLeft 6931 _ _ q656 _ (@HeckeWeil.Money.payLeft 6931 _ _ q659 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _
     (HeckeWeil.Money.payLeaf 0 6931 1)))) q642 :); have q739 := (HeckeWeil.Money.stepTT _ _ _ q722 (HeckeWeil.Money.stepLT _ _ _ q733 q738) :); have q740 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q702 q716) q739 :);
     have q741 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q674 q694) q740 :); (HeckeWeil.Money.crash _ q741 :) :); (HeckeWeil.Money.refuteLt _ _ q742 :)
   have q744 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q172) (HeckeWeil.Money.Translate.yes _ _ q187 ht)
   have q745 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q746 := HeckeWeil.Money.protectCut _ q630 (HeckeWeil.Money.protectCut _ q743) (@HeckeWeil.Money.Bridge.tangent _ q6 q50 (@HeckeWeil.Money.Bridge.right q6) 128 q254) (HeckeWeil.Money.DB.mulLogP _ _ q254) q254
     (HeckeWeil.Money.DB.mulLogP _ _ q744) q288 (HeckeWeil.Money.DB.rpLog _ _ _ q150 q151) (@HeckeWeil.Money.DB.logPosLe _ q5 (@exp_pos _) q253) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q745
     (log_inv q18) (HeckeWeil.Money.DB.powLog q12 400) (log_inv q13) (HeckeWeil.Money.DB.powLog q12 390) (HeckeWeil.Money.DB.powLog q11 100) HeckeWeil.Money.DB.onePos
   let q749 := q43 + (q46 + q295 + q55)
   have q750 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q7 _ q131)
   have q751 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q750
   have q752 := HeckeWeil.Money.payLeft _ _ _ q749 _ (HeckeWeil.Money.payLeft _ _ _ q62 _ q751)
   have q753 := HeckeWeil.Money.payLeft _ _ _ q749 _ (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ q10 q62 _ (@HeckeWeil.Money.payRight 1179418683747972714364056389358508620906496 _ q9 _ _
     (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q8 _ q617)))
   have q754 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q8) + q62 + q749) (q63 + q749) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q753
   have q755 := HeckeWeil.Money.payRight _ _ _ q43 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q49 q55 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q295 _ q46 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q48 _ q547)))
   have q756 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q754 (HeckeWeil.Money.payRight _ _ _ q63 _ q755)
   let q773 := HeckeWeil.Money.scale 4431000 q6
   let q774 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q773
   let q775 := HeckeWeil.Money.scale 6931 1 + q774
   have q776 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payLeaf 0 4431000 q23)
   let q777 := HeckeWeil.Money.scale 4431 q14
   let q778 := HeckeWeil.Money.scale 4431 q17
   let q779 := q777 + q778
   have q780 := HeckeWeil.Money.payRight _ _ _ q775 _ (HeckeWeil.Money.payLeft _ _ _ q779 _ q776)
   let q781 := HeckeWeil.Money.scale 4431 q29
   let q782 := HeckeWeil.Money.scale 4431 q19 + q781
   let q783 := HeckeWeil.Money.scale 4431 q32
   let q784 := HeckeWeil.Money.scale 4431 q35
   let q785 := q783 + q784
   let q786 := q782 + q785
   let q787 := HeckeWeil.Money.scale 4431 q38
   let q788 := q787 + HeckeWeil.Money.scale 4431 q40
   let q789 := HeckeWeil.Money.scale 4431 q45
   let q790 := HeckeWeil.Money.scale 4431000 q47
   let q791 := q788 + (q789 + q790)
   let q792 := q786 + q791
   let q793 := q644 + HeckeWeil.Money.scale 4431000 q23
   let q794 := q793 + q779
   have q795 := HeckeWeil.Money.payScale 44310 100 (q775 + (q657 + q779) + q792) (q775 + q794 + q792) q23 (HeckeWeil.Money.payLeft _ _ _ q792 _ q780)
   have q796 := HeckeWeil.Money.payRight _ _ _ q775 _ (@HeckeWeil.Money.payLeft 44310 q657 _ q779 q25 (@HeckeWeil.Money.payLeft 44310 q644 _ q59 q25 (@HeckeWeil.Money.payLeaf 3544800 44310 q25)))
   have q798 := HeckeWeil.Money.payLeft _ _ _ q778 _ (HeckeWeil.Money.payLeaf 0 4431 q14)
   have q799 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3589110 q25 + q59) _ q798
   have q800 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q799)
   let q801 := q70 + q778
   have q802 := HeckeWeil.Money.payLeft _ _ _ q801 _ (@HeckeWeil.Money.payLeft 1728090 _ _ q59 q25 (@HeckeWeil.Money.payLeaf 3589110 1728090 q25))
   have q803 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q802)
   let q804 := HeckeWeil.Money.scale 5317200 q25 + q59
   have q805 := HeckeWeil.Money.payScale 4431 390 (q775 + (HeckeWeil.Money.scale 3589110 q25 + q59 + q801) + q792) (q775 + (q804 + q801) + q792) q25 q803
   have q807 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 4431 _ _ q792 q14 (@HeckeWeil.Money.payRight 4431 _ _ q775 q14 (@HeckeWeil.Money.payRight 4431 q801 q779 q804 q14 q798)))
   have q808 := HeckeWeil.Money.payRight _ _ _ q775 _ (@HeckeWeil.Money.payRight 4431 q779 _ q804 q17 (@HeckeWeil.Money.payRight 4431 q778 q648 q777 q17 (@HeckeWeil.Money.payLeaf 4431 4431 q17)))
   have q810 := HeckeWeil.Money.payLeft _ _ _ q791 _ (@HeckeWeil.Money.payLeft 4431 _ q782 q785 q19 (@HeckeWeil.Money.payLeft 4431 q88 _ q781 q19 (@HeckeWeil.Money.payLeaf 0 4431 q19)))
   let q811 := q777 + q648
   let q812 := q775 + (q804 + q811)
   have q813 := HeckeWeil.Money.payLeft _ _ _ q811 _ (@HeckeWeil.Money.payLeft 1772400 _ _ q59 q25 (@HeckeWeil.Money.payLeaf 5317200 1772400 q25))
   let q814 := q88 + q781
   let q815 := q814 + q785 + q791
   have q816 := HeckeWeil.Money.payLeft _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q813)
   let q817 := q775 + (q667 + q811) + q815
   have q818 := HeckeWeil.Money.payScale 4431 400 (q812 + q815) q817 q25 q816
   have q821 := HeckeWeil.Money.payLeft _ _ _ q811 _ (@HeckeWeil.Money.payLeft 3544800 q644 _ q59 q25 (@HeckeWeil.Money.payLeaf 3544800 3544800 q25))
   have q822 := HeckeWeil.Money.payLeft _ _ _ q815 _ (HeckeWeil.Money.payRight _ _ _ q775 _ q821)
   let q823 := q657 + q811
   let q824 := q775 + q823
   have q825 := HeckeWeil.Money.payScale 4431 800 (q824 + q815) q817 q25 q822
   have q826 := HeckeWeil.Money.payLeft _ _ _ q791 _ (@HeckeWeil.Money.payLeft 4431 q814 _ q785 q29 (@HeckeWeil.Money.payRight 4431 q781 _ q88 q29 (@HeckeWeil.Money.payLeaf 4431 4431 q29)))
   have q828 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeaf 0 4431 q32)
   have q829 := HeckeWeil.Money.payRight _ _ _ (q88 + HeckeWeil.Money.scale 8862 q29) _ q828
   have q830 := HeckeWeil.Money.payRight _ _ _ q824 _ (HeckeWeil.Money.payLeft _ _ _ q791 _ q829)
   have q831 := HeckeWeil.Money.payLeft _ _ _ (q109 + q784) _ (@HeckeWeil.Money.payRight 4431 q781 _ q88 q29 (@HeckeWeil.Money.payLeaf 4431 4431 q29))
   have q832 := HeckeWeil.Money.payRight _ _ _ q824 _ (HeckeWeil.Money.payLeft _ _ _ q791 _ q831)
   have q834 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 4431000 q6)
   have q835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q834
   let q836 := q814 + (q109 + q784)
   have q837 := HeckeWeil.Money.payLeft _ _ _ (q836 + q791) _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q835)
   have q838 := HeckeWeil.Money.payRight _ _ _ q836 _ (@HeckeWeil.Money.payRight 4431000 _ _ q788 q47 (@HeckeWeil.Money.payRight 4431000 q790 q653 q789 q47 (@HeckeWeil.Money.payLeaf 4431000 4431000 q47)))
   let q839 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146) + q823
   let q841 := q789 + q653
   let q842 := q788 + q841
   have q843 := HeckeWeil.Money.payLeft _ _ _ q842 _ (@HeckeWeil.Money.payRight 4431 _ _ q814 q35 (@HeckeWeil.Money.payRight 4431 q159 q784 q109 q35 (@HeckeWeil.Money.payLeaf 0 4431 q35)))
   have q844 := HeckeWeil.Money.payLeaf 27724 4431 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q845 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q844)
   have q846 := HeckeWeil.Money.payLeft _ _ _ (q814 + (q109 + q159) + q842) _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q845)
   let q847 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 32155 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146) + q823
   have q848 := HeckeWeil.Money.payRight _ _ _ q847 _ (@HeckeWeil.Money.payLeft 4431 _ _ q842 q32 (@HeckeWeil.Money.payRight 4431 _ _ q814 q32 (@HeckeWeil.Money.payLeft 4431 q109 q783 q159 q32 (HeckeWeil.Money.payLeaf 0 4431 q32))))
   let q851 := q783 + q159
   let q852 := q814 + q851
   have q853 := HeckeWeil.Money.payRight _ _ _ q852 _ (@HeckeWeil.Money.payLeft 4431 _ q788 q841 q38 (@HeckeWeil.Money.payLeft 4431 q200 q787 _ q38 (@HeckeWeil.Money.payLeaf 0 4431 q38)))
   have q854 := HeckeWeil.Money.payRight _ _ _ q852 _ (@HeckeWeil.Money.payLeft 4431 _ _ q841 q40 (@HeckeWeil.Money.payRight 4431 _ _ q200 q40 (@HeckeWeil.Money.payLeaf 4431 4431 q40)))
   have q855 := HeckeWeil.Money.payLeft _ _ _ q851 _ (@HeckeWeil.Money.payLeft 4431 q88 _ q781 q19 (@HeckeWeil.Money.payLeaf 0 4431 q19))
   let q856 := HeckeWeil.Money.scale 8862 q40
   let q857 := q200 + q856
   have q858 := HeckeWeil.Money.payLeft _ _ _ (q857 + q841) _ q855
   have q859 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q847 _ q854) (HeckeWeil.Money.payRight _ _ _ q847 _ q858)
   let q861 := q782 + q851
   have q862 := HeckeWeil.Money.payRight _ _ _ q861 _ (@HeckeWeil.Money.payRight 4431 _ q841 q857 q45 (@HeckeWeil.Money.payLeft 4431 q216 q789 q653 q45 (@HeckeWeil.Money.payLeaf 0 4431 q45)))
   have q863 := HeckeWeil.Money.payLeaf 32155 4431 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q864 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q863)
   let q865 := q216 + q653
   have q866 := HeckeWeil.Money.payLeft _ _ _ (q861 + (q857 + q865)) _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q864)
   have q867 := HeckeWeil.Money.payRight _ _ _ q861 _ (@HeckeWeil.Money.payLeft 4431 q857 _ q865 q38 (@HeckeWeil.Money.payLeft 4431 q200 q787 q856 q38 (@HeckeWeil.Money.payLeaf 0 4431 q38)))
   let q868 := HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146
   let q869 := HeckeWeil.Money.scale 6931 1 + q868 + q823
   have q870 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q866 (HeckeWeil.Money.payRight _ _ _ q869 _ q867)
   let q872 := q787 + q856
   let q873 := q861 + (q872 + q865)
   let q874 := HeckeWeil.Money.scale 0 1 + q868 + q823 + q873
   have q875 := HeckeWeil.Money.payScale 1 6931 q874 (q869 + q873) 1 (@HeckeWeil.Money.payLeft 6931 _ q869 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q823 _ (@HeckeWeil.Money.payLeft 6931 _ _ q868 _ (HeckeWeil.Money.payLeaf 0 6931 1))))
   have q876 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q146 _ q709)
   have q877 := HeckeWeil.Money.payLeft _ _ _ q873 _ (HeckeWeil.Money.payLeft _ _ _ q823 _ q876)
   let q878 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q146)
   let q879 := q878 + q823
   have q880 := HeckeWeil.Money.payScale 1 10000 q874 (q879 + q873) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q877
   have q881 := HeckeWeil.Money.payRight _ _ _ q861 _ (@HeckeWeil.Money.payRight 4431000 _ q865 q872 q47 (@HeckeWeil.Money.payRight 4431000 q790 q653 q216 q47 (@HeckeWeil.Money.payLeaf 4431000 4431000 q47)))
   let q885 := q216 + q790
   let q886 := q861 + (q872 + q885)
   let q887 := q793 + q811
   have q888 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 4431000 q6)
   have q889 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q888
   have q890 := HeckeWeil.Money.payLeft _ _ _ q886 _ (HeckeWeil.Money.payLeft _ _ _ q887 _ q889)
   have q892 := HeckeWeil.Money.payLeft _ _ _ q885 _ (@HeckeWeil.Money.payRight 4431 _ q856 q787 q40 (@HeckeWeil.Money.payLeaf 4431 4431 q40))
   let q893 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q773) + q887
   have q894 := HeckeWeil.Money.payRight _ _ _ q893 _ (HeckeWeil.Money.payRight _ _ _ q861 _ q892)
   have q895 := HeckeWeil.Money.payLeaf 46586 4431 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q896 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q773 _ q895)
   let q897 := q788 + q885
   let q898 := q861 + q897
   have q899 := HeckeWeil.Money.payLeft _ _ _ q898 _ (HeckeWeil.Money.payLeft _ _ _ q887 _ q896)
   let q900 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 51017 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q773)
   let q901 := q900 + q887
   have q902 := HeckeWeil.Money.payScale 4431 1 (q893 + q898) (q901 + q898) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q899
   have q903 := HeckeWeil.Money.payRight _ _ _ q783 _ (HeckeWeil.Money.payLeaf 0 4431 q35)
   have q904 := HeckeWeil.Money.payLeft _ _ _ q897 _ (HeckeWeil.Money.payRight _ _ _ q782 _ q903)
   have q905 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q902 (HeckeWeil.Money.payRight _ _ _ q901 _ q904)
   have q907 := HeckeWeil.Money.payRight _ _ _ q777 _ (HeckeWeil.Money.payLeaf 4431 4431 q17)
   have q908 := HeckeWeil.Money.payRight _ _ _ q900 _ (HeckeWeil.Money.payRight _ _ _ q793 _ q907)
   let q909 := q786 + q897
   have q910 := HeckeWeil.Money.payLeaf 51017 4431 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q911 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q773 _ q910)
   have q912 := HeckeWeil.Money.payLeft _ _ _ q909 _ (HeckeWeil.Money.payLeft _ _ _ q794 _ q911)
   let q913 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q773) + q794
   have q914 := HeckeWeil.Money.payScale 4431 1 (q900 + q794 + q909) (q913 + q909) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q912
   have q915 := HeckeWeil.Money.payRight _ _ _ q786 _ (@HeckeWeil.Money.payRight 4431 q885 _ q788 q45 (@HeckeWeil.Money.payLeft 4431 q216 q789 q790 q45 (@HeckeWeil.Money.payLeaf 0 4431 q45)))
   have q916 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q914 (HeckeWeil.Money.payRight _ _ _ q913 _ q915)
   have q918 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q773 _ q734)
   have q919 := HeckeWeil.Money.payLeft _ _ _ q792 _ (HeckeWeil.Money.payLeft _ _ _ q794 _ q918)
   have q920 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q774 + q794 + q792) (q913 + q792) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q919
   have q925 := fun (q757 : q25 = q427) (q758 : q14 = q428) (q759 : q17 = q429) (q760 : q19 = q430) (q761 : q29 = HeckeWeil.Money.scale 800 q25) (q762 : q32 = -q29) (q763 : q47 = q6) (q764 : q35 = log
     (HeckeWeil.Money.NormLemma.qp 1 0) + q32) (q765 : q38 = q40 + q19) (q766 : q45 = log (HeckeWeil.Money.NormLemma.qp 1 0) + q38) (q767 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q768 : q47 ≤ q23) (q769 : 0 < q6) (q770 : q40 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q35) (q771 : q17 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q45) =>
     have q797 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q795 (HeckeWeil.Money.payLeft _ _ _ q792 _ q796) (HeckeWeil.Money.flipEq _ _ q757) :); have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q800 q805 (HeckeWeil.Money.weakenEq _ _ q758) :);
     have q809 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q807 (HeckeWeil.Money.payLeft _ _ _ q792 _ q808) (HeckeWeil.Money.flipEq _ _ q759) :); have q819 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q812 _ q810) q818
     (HeckeWeil.Money.weakenEq _ _ q760) :); have q820 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q797 q806) (HeckeWeil.Money.stepLL _ _ _ q809 q819) :); have q827 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q825
     (HeckeWeil.Money.payRight _ _ _ q824 _ q826) (HeckeWeil.Money.flipEq _ _ q761) :); have q833 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q830 (HeckeWeil.Money.payNeg _ _ _ _ q832) (@HeckeWeil.Money.weakenEq q32 _ q762) :);
     have q840 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q837 (HeckeWeil.Money.payRight _ _ _ q839 _ q838) (HeckeWeil.Money.flipEq _ _ q763) :); have q849 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q839 _ q843)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q846 q848) (@HeckeWeil.Money.weakenEq q35 _ q764) :); have q850 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q827 q833) (HeckeWeil.Money.stepLL _ _ _ q840 q849) :);
     have q860 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q847 _ q853) q859 (@HeckeWeil.Money.weakenEq q38 _ q765) :); have q871 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q847 _ q862) q870 (@HeckeWeil.Money.weakenEq q45 _ q766) :); have q882 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q879 _ q881) (@HeckeWeil.Money.payLeft 4431000 q879 _ _ q23
     (@HeckeWeil.Money.payRight 4431000 q823 _ q878 q23 (@HeckeWeil.Money.payLeft 4431000 q657 q793 q811 q23 q776))) q768 :); have q883 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q875 q880 q767) q882 :);
     have q884 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q860 q871) q883 :); have q891 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 4431000 _) q890 q769 :);
     have q906 := (HeckeWeil.Money.stepTT _ _ _ q891 (HeckeWeil.Money.payLt _ _ _ _ _ _ q894 q905 q770) :); have q917 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q909 _ q908) q916 q771 :); have q924 := (fun
     (q772 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q921 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q920 (@HeckeWeil.Money.payLeft 6931 _ _ q792 _ (@HeckeWeil.Money.payLeft 6931 _ q775 q794 _
     (@HeckeWeil.Money.payLeft 6931 _ _ q774 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q772 :); have q922 := (HeckeWeil.Money.stepTT _ _ _ q906 (HeckeWeil.Money.stepTT _ _ _ q917 q921) :); have q923 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q820 q850) (HeckeWeil.Money.stepTT _ _ _ q884 q922) :); (HeckeWeil.Money.crash _ q923 :) :); (HeckeWeil.Money.refuteLt _ _ q924 :)
   have q932 := fun (q1 : (¬2 * (1 / q3) + 2 / (1 / q3) * (2 * (1 / q4) + 1 / q4) ≤ 1 / Param.P p ^ 390 :)) => have q417 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q416 q1) :);
     have q747 := (HeckeWeil.Money.protectCut _ q400 (HeckeWeil.Money.NormLemma.rr q376) q417 (HeckeWeil.Money.protectCut _ q425 q746 q373) :); have q748 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q16) _ q381 _
     (@HeckeWeil.Money.Bridge.dyadic _ q44 q45 (@HeckeWeil.Money.Bridge.right q44) 1) q373 q747 :); have q926 := (HeckeWeil.Money.protectCut _ q925 (HeckeWeil.Money.DB.powLog q11 100) (HeckeWeil.Money.DB.powLog q12 390) (log_inv q13)
     (HeckeWeil.Money.DB.powLog q12 400) (HeckeWeil.Money.DB.powLog q12 800) (log_inv q28) (HeckeWeil.Money.DB.rpLog _ _ _ q150 q151) (HeckeWeil.Money.DB.mulLogP _ _ q191) (HeckeWeil.Money.DB.mulLogP _ _ q206)
     (HeckeWeil.Money.DB.mulLogP _ _ q223) HeckeWeil.Money.LogConst.lower q288 q254 q334 q748 :); have q927 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q622 2) HeckeWeil.Money.DB.onePos q926 :); have q928 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q365 q372 q748)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q752 q756 q927) :); have q929 := (HeckeWeil.Money.stepTT _ _ _ q336 (HeckeWeil.Money.stepLT _ _ _ q361 q928) :); have q930 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q226 q278) q929 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q196 q930) :)
   exact Classical.byContradiction q932)

lemma walk_links {k} (hk : k ≤ steps p) :
    error (r.ν none) (r.sheared n 0) (r.sheared n k) ≤ k * (1/p.P^390) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_one_mul]
    exact (error_triangle ..).trans (add_le_add (ih (Nat.le_of_succ_le hk)) (r.link n hk))

/-- The common predictor. -/
abbrev predictor := r.model n (steps p)

lemma cohere :
    error (r.ν none) (r.model n 0) (r.predictor n) ≤ 1/p.P^76 := by
  have tri := (error_triangle ..).trans (add_le_add (r.shear_error n (r.model n 0))
    ((error_triangle ..).trans (add_le_add (r.walk_links n le_rfl)
      ((error_symm ..).trans_le (r.shear_error n (r.predictor n))))))
  exact tri.trans (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := 2 * (θ p * M p) + (Nat.cast (steps p) * (1 / Param.P p ^ 390) + 2 * (θ p * M p))
                       let q4 : ℝ := Nat.cast (Param.r p)
                       let q5 := q4 ^ 100
                       let q6 := q5 ^ 110
                       let q7 := -q6
                       let q8 : ℝ := Int.cast ⌊q7⌋
                       let q9 := -q8
                       let q10 := HeckeWeil.Money.scale 2 q9
                       let q11 := max q9 0
                       let q12 := q10 + HeckeWeil.Money.scale 2 q11
                       let q13 := HeckeWeil.Money.scale 2 q8 + q12
                       have q14 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q7) _ (HeckeWeil.Money.payLeaf 2 2 q6)
                       have q15 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q14
                       have q16 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q13 _ q15)
                       have q17 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q6) _ (HeckeWeil.Money.payLeaf 2 2 q7)
                       have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1) _ q17
                       have q19 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q7)
                       have q20 := HeckeWeil.Money.payLe _ _ _ _ _ _ q16 (HeckeWeil.Money.payLeft _ _ _ q13 _ q18) q19
                       let q21 := HeckeWeil.Money.scale 4 q7
                       let q22 := HeckeWeil.Money.scale 4 q6 + q21
                       let q23 := HeckeWeil.Money.scale 2 1 + q22
                       have q24 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q11) _ (HeckeWeil.Money.payLeaf 0 2 q9)
                       have q25 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q8) _ q24
                       have q26 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q9 + HeckeWeil.Money.scale 2 q11) _ (HeckeWeil.Money.payLeaf 0 2 q8)
                       have q27 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q23 _ q26)
                       have q28 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q9)
                       have q29 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q23 _ q25) q27 q28
                       let q30 := HeckeWeil.Money.scale 0 q8
                       have q31 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q9) _ (HeckeWeil.Money.payLeaf 0 2 q11)
                       have q32 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payRight _ _ _ q30 _ q31)
                       have q38 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q7) _ (HeckeWeil.Money.payLeaf 0 1 q6)
                       have q39 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q8 + HeckeWeil.Money.scale 1 q9) _ q38
                       have q41 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 1 1 q8)
                       have q42 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6 + HeckeWeil.Money.scale 0 q7) _ q41
                       have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6 + HeckeWeil.Money.scale 0 q7) _ (@HeckeWeil.Money.payLeft 1 _ _ q10 q8 (HeckeWeil.Money.payLeaf 1 1 q8))
                       have q45 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6) _ (HeckeWeil.Money.payLeaf 0 1 q7)
                       have q46 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q8 + q10) _ q45
                       let q47 := HeckeWeil.Money.scale 1 q7
                       have q48 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ (HeckeWeil.Money.payLeaf 1 1 q9)
                       have q49 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q6 + q47) _ q48
                       have q50 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 q6 + q47 + (HeckeWeil.Money.scale 1 q8 + HeckeWeil.Money.scale 1 q9))
                       have q55 := fun (q33 : q7 = q7) (q34 : q9 = q9) (q35 : q8 ≤ q7) (q36 : 0 < q6) => have q40 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 _ _ _ q7
                         (@HeckeWeil.Money.payLeaf 0 1 q7))) (HeckeWeil.Money.payNeg _ _ _ _ q39) (HeckeWeil.Money.weakenEq _ _ q33) :); have q43 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q42)
                         (@HeckeWeil.Money.payRight 1 _ _ _ q9 (@HeckeWeil.Money.payRight 1 _ q10 _ q9 (@HeckeWeil.Money.payLeaf 1 1 q9))) (HeckeWeil.Money.flipEq _ _ q34) :); have q54 := (fun (q37 : q9 < 0) =>
                         have q51 := (HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q6 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 _ _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6
                         (HeckeWeil.Money.payLeaf 0 1 q6))) q36) (HeckeWeil.Money.payLt _ _ _ _ _ _ q49 q50 q37) :); have q52 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q44 q46 q35) q51 :);
                         have q53 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q40 q43) q52 :); (HeckeWeil.Money.crash _ q53 :) :); (HeckeWeil.Money.refuteLt _ _ q54 :)
                       let q56 : ℝ := Nat.cast p.t
                       have q57 := HeckeWeil.Money.DB.rpPos _ q56 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                       have q58 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q56)
                       have q59 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q58
                       have q60 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q59
                       have q61 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q60
                       have q62 := HeckeWeil.Money.Translate.yes _ _ q61 (Param.r_eq p)
                       have q63 := HeckeWeil.Money.stepTL _ _ _ q57 (HeckeWeil.Money.flipEq _ _ q62)
                       have q64 := HeckeWeil.Money.DB.evenPos _ 110 (HeckeWeil.Money.DB.evenPos _ 100 q63)
                       have q65 := HeckeWeil.Money.protectCut _ q55 (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.DB.floorA q7) q64
                       have q66 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.maxL _ _ q65)
                       have q67 := HeckeWeil.Money.payLe _ _ _ _ _ _ q32 (@HeckeWeil.Money.payRight 2 _ _ q23 q9 (@HeckeWeil.Money.payRight 2 _ _ q30 q9 (@HeckeWeil.Money.payLeft 2 _ q10 _ q9 (HeckeWeil.Money.payLeaf 0 2 q9)))) q66
                       have q68 := HeckeWeil.Money.stepLL _ _ _ q20 (HeckeWeil.Money.stepLL _ _ _ q29 q67)
                       have q69 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeaf 0 1 1)
                       have q70 := HeckeWeil.Money.payLeft _ _ _ (q30 + (q10 + HeckeWeil.Money.scale 0 q11)) _ q69
                       have q71 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payLeaf 1 1 1)
                       have q72 := HeckeWeil.Money.payLeft _ _ _ (q30 + (q10 + HeckeWeil.Money.scale 0 q11)) _ q71
                       let q73 := HeckeWeil.Money.scale 0 1 + q22
                       have q74 := HeckeWeil.Money.payRight _ _ _ q73 _ (@HeckeWeil.Money.payRight 1 _ _ q30 q11 (@HeckeWeil.Money.payRight 1 _ _ q10 q11 (@HeckeWeil.Money.payLeaf 0 1 q11)))
                       have q75 := HeckeWeil.Money.Translate.nceil (Param.P p ^ 110 :)
                       have q76 := HeckeWeil.Money.Translate.zceil (Param.P p ^ 110 :)
                       have q77 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                       have q78 := HeckeWeil.Money.NormLemma.tr _ _ _ q77 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                       have q79 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q78
                       have q80 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q79 (HeckeWeil.Money.NormLemma.qp_nat 109)
                       have q81 := HeckeWeil.Money.NormLemma.tr _ _ _ q80 (HeckeWeil.Money.NormLemma.rpnat q5 109)
                       let q82 := Param.X p ^ 100
                       have q83 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q82 (Nat.cast (OfNat.ofNat (nat_lit 110)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 110) q81
                       have q84 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q83)
                       have q85 := HeckeWeil.Money.NormLemma.tr _ _ _ q76 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q84)
                       have q86 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q85 (HeckeWeil.Money.NormLemma.rr 0)
                       have q87 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q86)
                       let q89 := log q11
                       have q94 := fun (q88 : log 1 < q89) (q90 : 0 < q11) => have q93 := (fun (q91 : q11 ≤ 1) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q11 q89 (@HeckeWeil.Money.Bridge.right q11) _ _ _
                         (@HeckeWeil.Money.Bridge.right _) q90 q91) q88 :); (HeckeWeil.Money.refuteLe _ _ q93 :)
                       let q96 := log q6
                       let q98 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q56
                       let q100 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q56)
                       let q101 := log q4
                       let q105 := log q5
                       let q106 := HeckeWeil.Money.scale 110 q105
                       let q108 := HeckeWeil.Money.scale 100 q101
                       let q110 := HeckeWeil.Money.scale 11000 q98
                       let q111 := q110 + (HeckeWeil.Money.scale 1 (log 1) + q106)
                       let q112 := HeckeWeil.Money.scale 1 q89
                       let q113 := q112 + HeckeWeil.Money.scale 11000 q100
                       let q114 := HeckeWeil.Money.scale 1 q96
                       have q115 := HeckeWeil.Money.payLeft _ _ _ q114 _ (HeckeWeil.Money.payLeaf 0 11000 q101)
                       have q116 := HeckeWeil.Money.payRight _ _ _ q111 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q115)
                       let q117 := HeckeWeil.Money.scale 0 q101
                       let q118 := q117 + q114 + q113
                       let q119 := HeckeWeil.Money.scale 11000 q101 + q114 + q113
                       have q120 := HeckeWeil.Money.payScale 110 100 (q111 + q118) (q111 + q119) q101 q116
                       have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 110 110 q105)
                       have q122 := HeckeWeil.Money.payLeft _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q121)
                       have q124 := HeckeWeil.Money.payRight _ _ _ q111 _ (@HeckeWeil.Money.payLeft 1 _ _ q113 q96 (@HeckeWeil.Money.payRight 1 q114 _ q117 q96 (@HeckeWeil.Money.payLeaf 1 1 q96)))
                       have q126 := HeckeWeil.Money.payLeft _ _ _ q106 _ (HeckeWeil.Money.payLeaf 0 1 (log 1))
                       have q127 := HeckeWeil.Money.payLeft _ _ _ (q117 + HeckeWeil.Money.scale 2 q96 + q113) _ (HeckeWeil.Money.payRight _ _ _ q110 _ q126)
                       let q129 := HeckeWeil.Money.scale 0 q98
                       let q130 := HeckeWeil.Money.scale 0 (log 1) + q106
                       let q131 := q129 + q130
                       have q132 := HeckeWeil.Money.payRight _ _ _ (q117 + HeckeWeil.Money.scale 2 q96) _ (@HeckeWeil.Money.payRight 11000 _ _ q112 q100 (@HeckeWeil.Money.payLeaf 11000 11000 q100))
                       have q136 := HeckeWeil.Money.payZero 11000 (q131 + (HeckeWeil.Money.scale 11000 q101 + HeckeWeil.Money.scale 2 q96 + q113))
                       have q137 := HeckeWeil.Money.payLeft _ _ _ q130 _ (HeckeWeil.Money.payLeaf 0 11000 q98)
                       have q138 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11000 q101 + HeckeWeil.Money.scale 2 q96 + q113) _ q137
                       let q140 := q110 + q130
                       have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11000 q101) _ (HeckeWeil.Money.payLeaf 1 1 q96)
                       have q142 := HeckeWeil.Money.payRight _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q113 _ q141)
                       have q143 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 11000 q100) _ (HeckeWeil.Money.payLeaf 1 1 q89)
                       have q144 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11000 q101 + q114) _ q143
                       have q149 := fun (q95 : q96 ≤ q89) (q97 : 0 < q98) (q99 : q100 ≤ q101) (q102 : q100 = q98) (q103 : log 1 = 0) (q104 : q96 = q106) (q107 : q105 = q108) => have q123 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q120 q122
                         (HeckeWeil.Money.flipEq _ _ q107) :); have q125 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 110 _ _ q105 q122) q124 (HeckeWeil.Money.flipEq _ _ q104) :);
                         have q128 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q127 (@HeckeWeil.Money.payZero 1 _) (HeckeWeil.Money.weakenEq _ _ q103) :); have q133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 11000 _ _ _ q98
                         (@HeckeWeil.Money.payLeft 11000 _ q110 _ q98 (@HeckeWeil.Money.payLeaf 0 11000 q98))) (HeckeWeil.Money.payRight _ _ _ q131 _ q132) (HeckeWeil.Money.flipEq _ _ q102) :); have q134 := (HeckeWeil.Money.stepLL _ _ _
                         (HeckeWeil.Money.stepLL _ _ _ q123 q125) (HeckeWeil.Money.stepLL _ _ _ q128 q133) :); have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q131 _ q132)
                         (@HeckeWeil.Money.payRight 11000 _ _ q131 q101 (@HeckeWeil.Money.payLeft 11000 _ _ q113 q101 (@HeckeWeil.Money.payLeft 11000 q117 _ _ q101 (HeckeWeil.Money.payLeaf 0 11000 q101)))) q99 :);
                         have q139 := (HeckeWeil.Money.stepLT _ _ _ q135 (HeckeWeil.Money.payLt _ _ _ _ _ _ q136 q138 q97) :); have q145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q142 (HeckeWeil.Money.payRight _ _ _ q140 _ q144) q95 :);
                         have q148 := (fun (q109 : q89 ≤ log 1) => have q146 := (HeckeWeil.Money.stepLL _ _ _ q145 (@HeckeWeil.Money.payLe 1 _ _ _ q89 _ (HeckeWeil.Money.payRight _ _ _ q140 _ q144)
                         (@HeckeWeil.Money.payLeft 1 q140 q111 q119 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q126)) q109) :); have q147 := (HeckeWeil.Money.stepLT _ _ _ q134 (HeckeWeil.Money.stepTL _ _ _ q139 q146) :);
                         (HeckeWeil.Money.crash _ q147 :) :); (HeckeWeil.Money.refuteLe _ _ q148 :)
                       have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q9 + HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 1 1 q8)
                       have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6 + HeckeWeil.Money.scale 0 q7) _ q155
                       have q157 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 1 1 q9)
                       have q158 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q8) _ q157
                       have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q6 + HeckeWeil.Money.scale 0 q7) _ q158
                       let q162 := HeckeWeil.Money.scale 0 q6 + q47
                       have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q9) _ (HeckeWeil.Money.payLeaf 1 1 q11)
                       have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ q163
                       have q170 := fun (q150 : q7 = q7) (q151 : q9 = q9) (q152 : q8 ≤ q7) (q153 : q9 ≤ q11) => have q160 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q156) q159 (HeckeWeil.Money.flipEq _ _ q151) :);
                         have q161 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q7 q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7 (@HeckeWeil.Money.payRight 1 _ q47 _ q7 (HeckeWeil.Money.payLeaf 0 1 q7)))
                         (@HeckeWeil.Money.payNeg 1 _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 q38)) (@HeckeWeil.Money.weakenEq q7 q7 q150)) q160 :); have q165 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q9
                         (@HeckeWeil.Money.payRight 1 _ _ _ q9 q157)) (HeckeWeil.Money.payRight _ _ _ q162 _ q164) q153 :); have q169 := (fun (q154 : q11 < q6) => have q166 := (HeckeWeil.Money.stepLT _ _ _ q165
                         (@HeckeWeil.Money.payLt 0 _ _ _ q11 q6 (HeckeWeil.Money.payRight _ _ _ q162 _ q164) (@HeckeWeil.Money.payLeft 1 q162 _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ q47 q6 (HeckeWeil.Money.payLeaf 0 1 q6))) q154) :);
                         have q167 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q8 q7 (@HeckeWeil.Money.payRight 1 _ _ _ q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8 (HeckeWeil.Money.payLeaf 1 1 q8)))
                         (@HeckeWeil.Money.payLeft 1 _ _ _ q7 q45) q152) q166 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q161 q167) :) :); (HeckeWeil.Money.refuteLt _ _ q169 :)
                       have q171 := HeckeWeil.Money.protectCut _ q170 (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.DB.floorA q7) (HeckeWeil.Money.DB.maxA q9 0)
                       have q172 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q6) _ _ _ (HeckeWeil.Money.Bridge.right q11) q64 q171
                       have q181 := fun (q173 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q174 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q176 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q173 :);
                         have q177 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                         (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q174 :); have q180 := (fun (q175 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
                         have q178 := (HeckeWeil.Money.stepTL _ _ _ q177 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
                         (@HeckeWeil.Money.payZero 10000 _) q175) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q176 q178) :) :); (HeckeWeil.Money.refuteLe _ _ q180 :)
                       have q182 := HeckeWeil.Money.protectCut _ q181 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                       have q183 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                       have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
                         (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                         (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                       have q185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q184
                       have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ q185 (@HeckeWeil.Money.NormLemma.ti1' _)
                       have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q186
                       have q188 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q187) (HeckeWeil.Money.NormLemma.rr q56)
                       have q189 := HeckeWeil.Money.Translate.yes _ _ q188 (Param.t_big p)
                       have q190 := HeckeWeil.Money.DB.mulPP _ _ q182 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q189)
                       have q191 := HeckeWeil.Money.DB.logPosLe _ _ q57 (HeckeWeil.Money.flipEq _ _ q62)
                       have q192 := HeckeWeil.Money.NormLemma.ticomm q56 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q193 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                       have q194 := HeckeWeil.Money.protectCut _ q149 q172 q190 q191 (HeckeWeil.Money.DB.rpLog _ _ _ q192 q193) log_one (HeckeWeil.Money.DB.powLog q5 110) (HeckeWeil.Money.DB.powLog q4 100)
                       have q207 := fun (q195 : q7 = q7) (q196 : q9 = q9) (q197 : q8 ≤ q7) (q198 : q9 ≤ q11) (q199 : 0 < q6) => have q201 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q9 q9
                         (HeckeWeil.Money.payNeg _ _ _ _ q156) q159 (@HeckeWeil.Money.flipEq q9 q9 q196)) (@HeckeWeil.Money.payLe 1 _ _ _ q8 q7 (@HeckeWeil.Money.payRight 1 _ _ _ q8 (@HeckeWeil.Money.payLeft 1 _ _ _ q8
                         (HeckeWeil.Money.payLeaf 1 1 q8))) (@HeckeWeil.Money.payLeft 1 _ q162 _ q7 q45) q197) :); have q202 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q7 q7 (@HeckeWeil.Money.payLeft 1 _ _ _ q7
                         (@HeckeWeil.Money.payRight 1 _ q47 _ q7 (HeckeWeil.Money.payLeaf 0 1 q7))) (@HeckeWeil.Money.payNeg 1 _ _ q6 (@HeckeWeil.Money.payLeft 1 _ _ _ q6 q38)) (@HeckeWeil.Money.weakenEq q7 q7 q195)) q201 :);
                         have q206 := (fun (q200 : q11 ≤ 0) => have q203 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q6 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q162 _ _ q6
                         (@HeckeWeil.Money.payLeft 1 _ _ q47 q6 (HeckeWeil.Money.payLeaf 0 1 q6))) q199) (@HeckeWeil.Money.payLe 1 _ _ _ q11 _ (@HeckeWeil.Money.payRight 1 _ _ _ q11 q164) (@HeckeWeil.Money.payZero 1 _) q200) :);
                         have q204 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q9 q11 (@HeckeWeil.Money.payRight 1 _ _ q162 q9 (@HeckeWeil.Money.payRight 1 _ _ _ q9 q157))
                         (HeckeWeil.Money.payRight _ _ _ q162 _ q164) q198) q203 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q202 q204) :) :); (HeckeWeil.Money.refuteLe _ _ q206 :)
                       have q208 := HeckeWeil.Money.protectCut _ q207 (HeckeWeil.Money.NormLemma.rr q7) (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.DB.floorA q7) (HeckeWeil.Money.DB.maxA q9 0) q64
                       have q209 := HeckeWeil.Money.Translate.twoP _ q87 (HeckeWeil.Money.protectCut _ q94 q194 q208)
                       have q210 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q70 q72) q74 q209
                       let q211 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2 q6 + q21)
                       let q212 := q30 + (q10 + HeckeWeil.Money.scale 1 q11)
                       have q213 := HeckeWeil.Money.payScale 1 2 (q211 + q212) (q73 + q212) q6 (@HeckeWeil.Money.payLeft 2 _ q73 _ q6 (@HeckeWeil.Money.payRight 2 _ q22 _ q6 (@HeckeWeil.Money.payLeft 2 _ _ q21 q6
                         (HeckeWeil.Money.payLeaf 2 2 q6))))
                       let q215 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q96
                       have q220 := fun (q214 : q215 < q89) (q216 : 0 < q11) => have q219 := (fun (q217 : q11 ≤ HeckeWeil.Money.scale 2 q6) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q11 q89
                         (HeckeWeil.Money.Bridge.right q11) _ _ q215 (@HeckeWeil.Money.Bridge.dyadic _ q6 q96 (HeckeWeil.Money.Bridge.right q6) 1) q216 q217) q214 :); (HeckeWeil.Money.refuteLe _ _ q219 :)
                       let q223 := q5 ^ 2
                       let q224 := q5 ^ 80
                       let q225 := q224⁻¹
                       let q226 := q223 * q225
                       let q227 := HeckeWeil.Money.NormLemma.qp 1 0 * q226
                       let q228 := log q227
                       let q229 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q228
                       let q230 := q5 ^ 76
                       let q231 := q230⁻¹
                       let q232 := log q231
                       let q234 := q5 ^ 390
                       let q235 := q234⁻¹
                       let q236 := q235 * q11
                       let q237 := log q236
                       let q240 := log q235
                       let q242 := log q226
                       let q243 := log (HeckeWeil.Money.NormLemma.qp 1 0) + q242
                       let q245 := log q223
                       let q246 := log q225
                       let q247 := q245 + q246
                       let q249 := log q234
                       let q252 := log q224
                       let q253 := -q252
                       let q255 := HeckeWeil.Money.scale 80 q105
                       let q257 := HeckeWeil.Money.scale 2 q105
                       let q259 := log q230
                       let q260 := -q259
                       let q262 := HeckeWeil.Money.scale 76 q105
                       let q265 := HeckeWeil.Money.scale 101 q259
                       let q266 := HeckeWeil.Money.scale 102 q252
                       let q267 := HeckeWeil.Money.scale 102 q245 + q266
                       let q268 := q265 + HeckeWeil.Money.scale 102 q232 + q267
                       have q269 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8270 q105) _ (HeckeWeil.Money.payLeaf 0 1 q96)
                       have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q269
                       let q271 := HeckeWeil.Money.scale 102 q242
                       let q272 := HeckeWeil.Money.scale 102 q246 + q271
                       let q273 := HeckeWeil.Money.scale 102 q228
                       let q274 := HeckeWeil.Money.scale 1 q249
                       let q275 := q273 + q274
                       let q276 := q272 + q275
                       let q277 := HeckeWeil.Money.scale 1 q240
                       let q278 := HeckeWeil.Money.scale 1 q237
                       let q279 := q277 + q278
                       let q280 := q112 + HeckeWeil.Money.scale 304 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       let q281 := q279 + q280
                       let q282 := q276 + q281
                       have q283 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q270)
                       let q284 := HeckeWeil.Money.scale 0 q96
                       have q285 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeaf 8270 110 q105)
                       have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q285
                       have q287 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q286)
                       let q288 := HeckeWeil.Money.scale 8270 q105 + q284
                       let q289 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q288
                       let q290 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + (HeckeWeil.Money.scale 8380 q105 + q284) + q268 + q282
                       have q291 := HeckeWeil.Money.payScale 1 110 (q289 + q268 + q282) q290 q105 q287
                       have q293 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeaf 704 7676 q105)
                       have q294 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q293
                       have q295 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q268 _ q294)
                       let q296 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + (HeckeWeil.Money.scale 704 q105 + q284)
                       have q297 := HeckeWeil.Money.payScale 101 76 (q296 + q268 + q282) q290 q105 q295
                       have q298 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 102 q232) _ (HeckeWeil.Money.payLeaf 101 101 q259)
                       have q299 := HeckeWeil.Money.payRight _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q298)
                       have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 202 q259) _ (HeckeWeil.Money.payLeaf 1 101 q232)
                       have q302 := HeckeWeil.Money.payRight _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q301)
                       have q303 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q232) _ (HeckeWeil.Money.payLeaf 101 101 q259)
                       have q304 := HeckeWeil.Money.payRight _ _ _ q296 _ (HeckeWeil.Money.payLeft _ _ _ q267 _ q303)
                       have q305 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q304)
                       let q307 := q265 + HeckeWeil.Money.scale 1 q232
                       let q308 := q307 + q267
                       have q309 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeaf 500 204 q105)
                       have q310 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q309
                       have q311 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q308 _ q310)
                       let q312 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + (HeckeWeil.Money.scale 500 q105 + q284)
                       have q313 := HeckeWeil.Money.payScale 102 2 (q312 + q308 + q282) (q296 + q308 + q282) q105 q311
                       have q314 := HeckeWeil.Money.payRight _ _ _ q312 _ (@HeckeWeil.Money.payRight 102 q267 _ q307 q245 (@HeckeWeil.Money.payLeft 102 _ _ q266 q245 (@HeckeWeil.Money.payLeaf 102 102 q245)))
                       let q317 := HeckeWeil.Money.scale 204 q245
                       have q318 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payLeaf 0 102 q252)
                       have q319 := HeckeWeil.Money.payRight _ _ _ q312 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q318)
                       let q320 := q307 + (q317 + HeckeWeil.Money.scale 0 q252)
                       have q321 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeaf 500 8160 q105)
                       have q322 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q321
                       have q323 := HeckeWeil.Money.payLeft _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q322)
                       let q324 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + (HeckeWeil.Money.scale 8660 q105 + q284)
                       have q325 := HeckeWeil.Money.payScale 102 80 (q312 + q320 + q282) (q324 + q320 + q282) q105 q323
                       have q327 := HeckeWeil.Money.payLeft _ _ _ q281 _ (@HeckeWeil.Money.payLeft 102 q272 _ q275 q246 (@HeckeWeil.Money.payLeft 102 _ _ q271 q246 (@HeckeWeil.Money.payLeaf 102 102 q246)))
                       let q328 := q307 + (q317 + q266)
                       let q329 := q324 + q328
                       have q331 := HeckeWeil.Money.payLeft _ _ _ q284 _ (HeckeWeil.Money.payLeaf 8270 390 q105)
                       have q332 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1)) _ q331
                       let q333 := HeckeWeil.Money.scale 204 q246 + q271
                       let q334 := q333 + q275 + q281
                       have q335 := HeckeWeil.Money.payLeft _ _ _ q334 _ (HeckeWeil.Money.payLeft _ _ _ q328 _ q332)
                       let q336 := q289 + q328
                       have q337 := HeckeWeil.Money.payScale 1 390 (q336 + q334) (q329 + q334) q105 q335
                       have q338 := HeckeWeil.Money.payLeft _ _ _ q281 _ (@HeckeWeil.Money.payRight 1 q275 _ q333 q249 (@HeckeWeil.Money.payRight 1 q274 _ q273 q249 (@HeckeWeil.Money.payLeaf 1 1 q249)))
                       have q340 := HeckeWeil.Money.payRight _ _ _ (q333 + (q273 + HeckeWeil.Money.scale 2 q249)) _ (@HeckeWeil.Money.payLeft 1 _ q279 q280 q240 (@HeckeWeil.Money.payLeft 1 _ q277 q278 q240
                         (@HeckeWeil.Money.payLeaf 0 1 q240)))
                       let q341 := HeckeWeil.Money.scale 0 q240 + q278 + q280
                       have q342 := HeckeWeil.Money.payLeft _ _ _ q341 _ (@HeckeWeil.Money.payRight 1 q275 _ q333 q249 (@HeckeWeil.Money.payRight 1 q274 _ q273 q249 (@HeckeWeil.Money.payLeaf 1 1 q249)))
                       have q343 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q336 _ q342)
                       have q346 := HeckeWeil.Money.payRight _ _ _ q289 _ (@HeckeWeil.Money.payRight 102 q267 _ q307 q245 (@HeckeWeil.Money.payLeft 102 _ q317 q266 q245 (@HeckeWeil.Money.payLeaf 102 102 q245)))
                       let q347 := q276 + q341
                       have q348 := HeckeWeil.Money.payLeft _ _ _ q275 _ (@HeckeWeil.Money.payLeft 102 _ _ q271 q246 (@HeckeWeil.Money.payLeaf 102 102 q246))
                       have q349 := HeckeWeil.Money.payRight _ _ _ q336 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q348)
                       have q350 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q346) q349
                       have q351 := HeckeWeil.Money.payLeft _ _ _ q341 _ (@HeckeWeil.Money.payLeft 102 q272 _ q275 q242 (@HeckeWeil.Money.payRight 102 q271 _ _ q242 (@HeckeWeil.Money.payLeaf 102 102 q242)))
                       have q352 := HeckeWeil.Money.payRight _ _ _ (q289 + q308) _ q351
                       have q354 := HeckeWeil.Money.payLeaf 204 102 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 304 (log 1)) _ q354
                       have q356 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q355)
                       have q357 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q347 _ q356) q352
                       have q358 := HeckeWeil.Money.payLeft _ _ _ q341 _ (@HeckeWeil.Money.payRight 102 q275 _ q272 q228 (@HeckeWeil.Money.payLeft 102 q273 _ q274 q228 (@HeckeWeil.Money.payLeaf 102 102 q228)))
                       let q359 := HeckeWeil.Money.scale 204 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q288 + q308
                       let q361 := q272 + (HeckeWeil.Money.scale 204 q228 + q274)
                       have q362 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q240) _ (HeckeWeil.Money.payLeaf 0 1 q237)
                       have q363 := HeckeWeil.Money.payRight _ _ _ q361 _ (HeckeWeil.Money.payLeft _ _ _ q280 _ q362)
                       have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q237) _ (HeckeWeil.Money.payLeaf 0 1 q240)
                       have q365 := HeckeWeil.Money.payRight _ _ _ q361 _ (HeckeWeil.Money.payLeft _ _ _ q280 _ q364)
                       have q366 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 304 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 1 1 q89)
                       have q367 := HeckeWeil.Money.payRight _ _ _ (q277 + HeckeWeil.Money.scale 0 q237) _ q366
                       have q368 := HeckeWeil.Money.payRight _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q367)
                       have q369 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q359 _ q365) q368
                       have q371 := HeckeWeil.Money.payLeaf 0 304 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q89) _ q371
                       have q373 := HeckeWeil.Money.payRight _ _ _ (q277 + HeckeWeil.Money.scale 0 q237) _ q372
                       have q374 := HeckeWeil.Money.payRight _ _ _ q359 _ (HeckeWeil.Money.payRight _ _ _ q361 _ q373)
                       have q375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 204 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 304 304 (log 1))
                       have q376 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q375)
                       let q377 := HeckeWeil.Money.scale 2 q89 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       let q378 := q361 + (q277 + HeckeWeil.Money.scale 0 q237 + q377)
                       let q381 := HeckeWeil.Money.scale 204 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 608 (log 1) + q288
                       have q382 := HeckeWeil.Money.payRight _ _ _ q381 _ (@HeckeWeil.Money.payLeft 1 _ q307 q267 q232 (@HeckeWeil.Money.payRight 1 _ _ q265 q232 (@HeckeWeil.Money.payLeaf 0 1 q232)))
                       let q383 := q265 + HeckeWeil.Money.scale 0 q232 + q267
                       have q384 := HeckeWeil.Money.payLeaf 204 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q385 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 608 (log 1)) _ q384
                       have q386 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q385)
                       let q387 := HeckeWeil.Money.scale 205 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 608 (log 1) + q288 + q383
                       have q388 := HeckeWeil.Money.payScale 1 1 (q381 + q383 + q378) (q387 + q378) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q378 _ q386)
                       have q389 := HeckeWeil.Money.payRight _ _ _ q387 _ (@HeckeWeil.Money.payRight 1 _ _ q361 q237 (@HeckeWeil.Money.payLeft 1 _ q279 q377 q237 (@HeckeWeil.Money.payRight 1 _ q278 q277 q237
                         (HeckeWeil.Money.payLeaf 0 1 q237))))
                       let q391 := q361 + (q279 + q377)
                       have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 205 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 304 304 (log 1))
                       have q393 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q392)
                       have q394 := HeckeWeil.Money.payLeaf 205 304 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 304 (log 1)) _ q394
                       have q396 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q395)
                       let q397 := HeckeWeil.Money.scale 509 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q288 + q383
                       have q398 := HeckeWeil.Money.payScale 304 1 (HeckeWeil.Money.scale 205 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q288 + q383 + q391) (q397 + q391) (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q391 _ q396)
                       have q399 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q398 (@HeckeWeil.Money.payRight 304 q391 _ q397 _ (@HeckeWeil.Money.payRight 304 _ _ q361 _ (@HeckeWeil.Money.payRight 304 q377 _ q279 _ q372)))
                       have q401 := HeckeWeil.Money.payLeaf 509 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 304 (log 1)) _ q401
                       have q403 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q288 _ q402)
                       let q404 := q361 + q281
                       have q405 := HeckeWeil.Money.payScale 1 1 (q397 + q404) (HeckeWeil.Money.scale 510 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q288 + q383 + q404) (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q404 _ q403)
                       have q406 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q405 (@HeckeWeil.Money.payLeft 1 _ _ q404 q96 (@HeckeWeil.Money.payLeft 1 _ _ q383 q96 (@HeckeWeil.Money.payRight 1 q288 _ _ q96 q269)))
                       have q408 := HeckeWeil.Money.payLeaf 306 204 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q409 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 304 (log 1)) _ q408
                       let q410 := HeckeWeil.Money.scale 8270 q105 + q114
                       have q411 := HeckeWeil.Money.payLeft _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q410 _ q409)
                       let q412 := HeckeWeil.Money.scale 306 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q410
                       let q413 := HeckeWeil.Money.scale 510 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 304 (log 1) + q410 + q383
                       have q414 := HeckeWeil.Money.payScale 102 2 (q412 + q383 + q282) (q413 + q282) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q282 _ q411)
                       have q415 := HeckeWeil.Money.payLeft _ _ _ q281 _ (@HeckeWeil.Money.payRight 102 q275 _ q272 q228 (@HeckeWeil.Money.payLeft 102 q273 _ q274 q228 (@HeckeWeil.Money.payLeaf 102 102 q228)))
                       have q416 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q414 (HeckeWeil.Money.payRight _ _ _ q413 _ q415)
                       have q417 := HeckeWeil.Money.payRight _ _ _ q412 _ (@HeckeWeil.Money.payLeft 102 _ _ q267 q232 (@HeckeWeil.Money.payRight 102 _ _ q265 q232 (@HeckeWeil.Money.payLeaf 0 102 q232)))
                       have q422 := fun (q221 : log 1 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q222 : q229 < q232) (q233 : q232 < HeckeWeil.Money.scale 1 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) + q237) (q238 : log (log (HeckeWeil.Money.NormLemma.qp 1 0)) < log 1) (q239 : q237 = q240 + q89) (q241 : q228 = q243) (q244 : q242 = q247) (q248 : q240 = -q249)
                         (q250 : q249 = HeckeWeil.Money.scale 390 q105) (q251 : q246 = q253) (q254 : q252 = q255) (q256 : q245 = q257) (q258 : q232 = q260) (q261 : q259 = q262) (q263 : q96 = q106) =>
                         have q292 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q283 q291 (HeckeWeil.Money.weakenEq _ _ q263) :); have q300 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q297 (HeckeWeil.Money.payLeft _ _ _ q282 _ q299)
                         (HeckeWeil.Money.flipEq _ _ q261) :); have q306 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q302) q305 (HeckeWeil.Money.weakenEq _ _ q258) :);
                         have q315 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 (HeckeWeil.Money.payLeft _ _ _ q282 _ q314) (HeckeWeil.Money.flipEq _ _ q256) :); have q316 := (HeckeWeil.Money.stepLL _ _ _
                         (HeckeWeil.Money.stepLL _ _ _ q292 q300) (HeckeWeil.Money.stepLL _ _ _ q306 q315) :); have q326 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q282 _ q319) q325
                         (HeckeWeil.Money.weakenEq _ _ q254) :); have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 102 _ _ q252 (@HeckeWeil.Money.payLeft 102 _ _ q282 q252
                         (@HeckeWeil.Money.payRight 102 q320 _ q324 q252 (HeckeWeil.Money.payRight _ _ _ q307 _ q318)))) (HeckeWeil.Money.payRight _ _ _ q329 _ q327) (HeckeWeil.Money.flipEq _ _ q251) :);
                         have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 (HeckeWeil.Money.payRight _ _ _ q336 _ q338) (HeckeWeil.Money.flipEq _ _ q250) :); have q344 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                         (HeckeWeil.Money.payRight _ _ _ q336 _ q340) q343 (@HeckeWeil.Money.weakenEq q240 _ q248) :); have q345 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q326 q330)
                         (HeckeWeil.Money.stepLL _ _ _ q339 q344) :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q350 q352 (HeckeWeil.Money.flipEq _ _ q244) :); have q360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q357
                         (HeckeWeil.Money.payRight _ _ _ q359 _ q358) (HeckeWeil.Money.flipEq _ _ q241) :); have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q359 _ q363) q369
                         (@HeckeWeil.Money.weakenEq q237 _ q239) :); have q379 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q374 (HeckeWeil.Money.payLeft _ _ _ q378 _ q376) q238 :); have q380 := (HeckeWeil.Money.stepLT _ _ _
                         (HeckeWeil.Money.stepLL _ _ _ q353 q360) (HeckeWeil.Money.stepLT _ _ _ q370 q379) :); have q390 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q382)
                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 q389) q233 :); have q400 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q391 _ q393) q399 q221 :); have q418 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q416
                         (HeckeWeil.Money.payLeft _ _ _ q282 _ q417) q222 :); have q421 := (fun (q264 : q89 ≤ q215) => have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q397 q89
                         (@HeckeWeil.Money.payRight 1 q281 _ q361 q89 (@HeckeWeil.Money.payRight 1 q280 _ q279 q89 q366))) q406 q264 :); have q419 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q390 q400)
                         (HeckeWeil.Money.stepLT _ _ _ q407 q418) :); have q420 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q316 q345) (HeckeWeil.Money.stepTT _ _ _ q380 q419) :); (HeckeWeil.Money.crash _ q420 :) :);
                         (HeckeWeil.Money.refuteLe _ _ q421 :)
                       have q423 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q429 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 19320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 13385692 5000 1)
                       have q433 := fun (q424 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q425 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q427 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1932 6931 _ _ _ (@HeckeWeil.Money.payLeft 13390692 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 0 13390692 _))) (@HeckeWeil.Money.payScale 1932 10000 _ _ _ (@HeckeWeil.Money.payRight 19320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19320000 19320000 _))) q424 :);
                         have q428 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1931 10000 _ _ _ (@HeckeWeil.Money.payRight 19310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                         (@HeckeWeil.Money.payScale 1931 6932 _ _ _ (@HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 13385692 _))) q425 :); have q432 := (fun (q426 : HeckeWeil.Money.scale 2 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 5000 2 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 19320000 10000 _))) q429 q426 :); have q431 := (HeckeWeil.Money.stepTT _ _ _ q427 (HeckeWeil.Money.stepTL _ _ _ q428 q430) :); (HeckeWeil.Money.crash _ q431 :) :);
                         (HeckeWeil.Money.refuteLe _ _ q432 :)
                       have q434 := HeckeWeil.Money.protectCut _ q433 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                       have q435 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                         (HeckeWeil.Money.Bridge.dyadic _ _ _ q423 1) HeckeWeil.Money.DB.onePos q434
                       let q438 := log q98
                       let q439 := q438 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       let q440 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q439
                       let q442 := log q56
                       let q443 := log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q442
                       let q461 := HeckeWeil.Money.scale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q98
                       let q462 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) + q461
                       let q463 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462
                       let q464 := HeckeWeil.Money.scale 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 q105
                       let q465 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q464
                       have q466 := HeckeWeil.Money.payLeaf 0 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q101
                       let q467 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q259
                       let q468 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q232
                       let q469 := q467 + q468
                       have q470 := HeckeWeil.Money.payRight _ _ _ q465 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q466)
                       let q471 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q252
                       let q472 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q245 + q471
                       let q473 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q246
                       let q474 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q242
                       let q475 := q474 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q228
                       let q476 := q473 + q475
                       let q477 := q472 + q476
                       let q478 := HeckeWeil.Money.scale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q100
                       let q479 := q478 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       let q480 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q438
                       let q481 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q442
                       let q482 := q481 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                       let q483 := q480 + q482
                       let q484 := q479 + q483
                       let q485 := q477 + q484
                       have q486 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q470)
                       let q487 := HeckeWeil.Money.scale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q101
                       let q488 := q487 + q469
                       let q489 := q465 + q488
                       let q490 := q463 + q489
                       let q491 := q490 + q485
                       have q492 := HeckeWeil.Money.payScale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 100
                         (q463 + (q465 + (q117 + q469)) + q485) q491 q101 q486
                       have q493 := HeckeWeil.Money.payLeaf 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q105
                       have q494 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q493
                       have q495 := HeckeWeil.Money.payLeft _ _ _ (q117 + q469) _ q494
                       have q496 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q495)
                       let q498 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (log 1) + HeckeWeil.Money.scale 232526284062641283366639315078374944494933333333333333333333333333333333333333333333333333333333331261152100280699272483190413080887177972285440 q105
                       have q499 := HeckeWeil.Money.payRight _ _ _ q498 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q469 q117 q259
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q467 q468 q259
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q259)))
                       have q500 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q499)
                       let q501 := HeckeWeil.Money.scale 0 q259
                       let q502 := q117 + (q501 + q468)
                       have q503 := HeckeWeil.Money.payLeaf 232526284062641283366639315078374944494933333333333333333333333333333333333333333333333333333333331261152100280699272483190413080887177972285440 215512165716594360193470584706786533922133333333333333333333333333333333333333333333333333333333331412775117333331033033200870660334457632849920 q105
                       have q504 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q503
                       have q505 := HeckeWeil.Money.payRight _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q502 _ q504)
                       let q506 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (log 1) + HeckeWeil.Money.scale 448038449779235643560109899785161478417066666666666666666666666666666666666666666666666666666666662673927217614030305516391283741221635605135360 q105
                       have q507 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 76 (q463 + (q498 + q502) + q485)
                         (q463 + (q506 + q502) + q485) q105 (HeckeWeil.Money.payLeft _ _ _ q485 _ q505)
                       have q509 := HeckeWeil.Money.payRight _ _ _ q506 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q469 q117 q259
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q501 q467 q468 q259
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q259)))
                       have q510 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q509)
                       have q511 := HeckeWeil.Money.payRight _ _ _ q506 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q469 _ q117 q232
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q468 _ q467 q232
                         (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q232)))
                       have q512 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q511)
                       have q514 := HeckeWeil.Money.payLeft _ _ _ q484 _
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q472 q476 q245
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q471 q245
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q245)))
                       let q515 := q467 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q232
                       let q516 := q117 + q515
                       let q517 := q463 + (q506 + q516)
                       have q518 := HeckeWeil.Money.payRight _ _ _ q463 _
                         (@HeckeWeil.Money.payLeft 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q506 _ q516 q105
                         (@HeckeWeil.Money.payRight 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 _ _ _ q105
                         (@HeckeWeil.Money.payLeaf 448038449779235643560109899785161478417066666666666666666666666666666666666666666666666666666666662673927217614030305516391283741221635605135360 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q105)))
                       let q519 := HeckeWeil.Money.scale 0 q245
                       let q520 := q519 + q471
                       let q521 := q520 + q476 + q484
                       let q522 := q463 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (log 1) + HeckeWeil.Money.scale 453709822561251284617832809909024281941333333333333333333333333333333333333333333333333333333333329290052878596486385333054464548072542384947200 q105 + q516) + q521
                       have q523 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2 (q517 + q521) q522 q105
                         (HeckeWeil.Money.payLeft _ _ _ q521 _ q518)
                       have q525 := HeckeWeil.Money.payRight _ _ _ q463 _
                         (@HeckeWeil.Money.payLeft 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 q465 _ q516 q105
                         (@HeckeWeil.Money.payRight 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 q464 _ _ q105
                         (@HeckeWeil.Money.payLeaf 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 226854911280625642308916404954512140970666666666666666666666666666666666666666666666666666666666664645026439298243192666527232274036271192473600 q105)))
                       let q526 := q465 + q516
                       let q527 := q463 + q526
                       have q528 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 80 (q527 + q521) q522 q105
                         (HeckeWeil.Money.payLeft _ _ _ q521 _ q525)
                       have q529 := HeckeWeil.Money.payLeft _ _ _ q484 _
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q520 _ q476 q252
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q471 _ q519 q252
                         (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q252)))
                       have q533 := HeckeWeil.Money.payRight _ _ _
                         (q519 + HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q252) _
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q473 q475 q246
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q246))
                       have q534 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q533)
                       let q535 := HeckeWeil.Money.scale 0 q246
                       have q536 := HeckeWeil.Money.payLeft _ _ _ (q535 + q475) _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q471 _ q519 q252
                         (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q252))
                       have q537 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payLeft _ _ _ q484 _ q536)
                       have q539 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                       have q540 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q539
                       have q541 := HeckeWeil.Money.payLeft _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q462 _ q540)
                       let q542 := q520 + (q535 + q475)
                       let q543 := q542 + q484
                       let q544 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462
                       let q545 := q544 + q526
                       let q546 := q545 + q543
                       have q547 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q546 (q527 + q543) 1
                         (HeckeWeil.Money.payLeft _ _ _ q543 _ q541)
                       have q548 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                       have q549 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q548
                       have q550 := HeckeWeil.Money.payLeft _ _ _ q526 _ (HeckeWeil.Money.payLeft _ _ _ q462 _ q549)
                       have q551 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q546
                         (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462 + q526 + q543)
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q543 _ q550)
                       have q553 := HeckeWeil.Money.payRight _ _ _ q479 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q482 _ q480 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q481 _
                         (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                       have q554 := HeckeWeil.Money.payRight _ _ _ q545 _ (HeckeWeil.Money.payRight _ _ _ q542 _ q553)
                       have q556 := HeckeWeil.Money.payRight _ _ _ q544 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q465 _ q516 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q464 _
                         (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                       let q557 := q480 + (q481 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                       let q558 := q542 + (q479 + q557)
                       let q560 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q464
                       let q561 := q560 + q516
                       have q562 := HeckeWeil.Money.payLeaf 0 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q98
                       have q563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q562
                       have q564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q563
                       have q565 := HeckeWeil.Money.payLeft _ _ _ q558 _ (HeckeWeil.Money.payLeft _ _ _ q561 _ q564)
                       have q566 := HeckeWeil.Money.payRight _ _ _ q542 _
                         (@HeckeWeil.Money.payLeft 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q479 _ q557 q100
                         (@HeckeWeil.Money.payLeft 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q478 _ _ q100
                         (@HeckeWeil.Money.payLeaf 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q100)))
                       let q567 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q129) + q561
                       have q571 := HeckeWeil.Money.payRight _ _ _ q520 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q475 q535 q242
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q474 _ q242
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q242)))
                       let q572 := HeckeWeil.Money.scale 1134274556403128211544582024772560704853333333333333333333333333333333333333333333333333333333333323225132196491215963332636161370181355962368000 q100
                       let q573 := q572 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       let q574 := q573 + q557
                       have q575 := HeckeWeil.Money.payRight _ _ _ q567 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q571)
                       let q576 := HeckeWeil.Money.scale 0 q242
                       have q577 := HeckeWeil.Money.payLeft _ _ _
                         (q535 + (q576 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q228)) _
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q519 _ q471 q245
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q245))
                       have q578 := HeckeWeil.Money.payRight _ _ _ q567 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q577)
                       have q579 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q246
                       have q580 := HeckeWeil.Money.payLeft _ _ _
                         (q576 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q228) _ q579
                       have q581 := HeckeWeil.Money.payLeft _ _ _ q574 _ (HeckeWeil.Money.payRight _ _ _ q472 _ q580)
                       have q582 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q578 (HeckeWeil.Money.payRight _ _ _ q567 _ q581)
                       have q584 := HeckeWeil.Money.payRight _ _ _ q472 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q473 q228
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q576 q228
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q228)))
                       have q585 := HeckeWeil.Money.payRight _ _ _ q567 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q584)
                       have q586 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q587 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q586)
                       let q588 := HeckeWeil.Money.scale 0 q228
                       have q589 := HeckeWeil.Money.payLeft _ _ _ (q472 + (q473 + (q576 + q588)) + q574) _ (HeckeWeil.Money.payLeft _ _ _ q561 _ q587)
                       have q590 := HeckeWeil.Money.payRight _ _ _ q472 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q473 q242
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q576 q474 q588 q242
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q242)))
                       let q591 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q129)
                       let q592 := q591 + q561
                       have q593 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payLeft _ _ _ q574 _ q590)
                       let q595 := q472 + (q473 + (q474 + q588))
                       have q596 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q597 := HeckeWeil.Money.payLeft _ _ _ (q480 + (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ q572 _ q596)
                       have q598 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q597)
                       have q599 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q442
                       have q600 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q599
                       have q601 := HeckeWeil.Money.payRight _ _ _ q573 _ (HeckeWeil.Money.payRight _ _ _ q480 _ q600)
                       have q602 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q601)
                       let q603 := q572 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       have q604 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q438
                       have q605 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q604
                       have q606 := HeckeWeil.Money.payRight _ _ _ q595 _ (HeckeWeil.Money.payRight _ _ _ q603 _ q605)
                       let q608 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q438
                       have q609 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                       have q610 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q442) _ q609
                       have q611 := HeckeWeil.Money.payRight _ _ _ q603 _ (HeckeWeil.Money.payRight _ _ _ q608 _ q610)
                       have q612 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q611)
                       have q613 := HeckeWeil.Money.payRight _ _ _ q595 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q603 q442
                         (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q482 q608 q442 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q481 _ q442 q599)))
                       have q615 := HeckeWeil.Money.payLeaf 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q100
                       have q616 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q615
                       have q617 := HeckeWeil.Money.payLeft _ _ _ (q608 + q482) _ q616
                       have q618 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payRight _ _ _ q595 _ q617)
                       let q619 := q478 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                       let q620 := q595 + (q619 + (q608 + q482))
                       have q621 := HeckeWeil.Money.payLeft _ _ _ q620 _
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q561 _ q591 q101
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q516 _ q560 q101
                         (@HeckeWeil.Money.payLeft 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q117 q487 q515 q101 q466)))
                       let q624 := q560 + (q487 + q515)
                       have q625 := HeckeWeil.Money.payLeaf 0 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 q98
                       have q626 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q625
                       have q627 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q626
                       have q628 := HeckeWeil.Money.payLeft _ _ _ q620 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q627)
                       let q630 := HeckeWeil.Money.scale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 q98
                       let q631 := HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333384396332168400639786289635840949425656561664 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) + q630
                       let q632 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q631 + q624
                       have q633 := HeckeWeil.Money.payRight _ _ _ q632 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q595 q438
                         (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q483 _ q619 q438 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q480 q608 q482 q438 q604)))
                       have q634 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
                       have q635 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q634
                       have q636 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q631 _ q635)
                       have q637 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q633 (HeckeWeil.Money.payLeft _ _ _ q620 _ q636)
                       have q638 := HeckeWeil.Money.payLeaf 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920 75482795759870253719299608918944551738015744
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q639 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q638)
                       have q640 := HeckeWeil.Money.payLeft _ _ _ q620 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q639)
                       let q641 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333308913536408530386066990026922004873918545920
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q630) + q624 + q620
                       have q642 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q641
                         (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q631 + q624 + q620) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q640
                       have q643 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q637 (HeckeWeil.Money.payNeg _ _ _ _ q642)
                       let q644 := q619 + q483
                       let q645 := q595 + q644
                       have q646 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q632 + q645) q641 q439 q643
                       have q647 := HeckeWeil.Money.payLeaf 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 1733 q98
                       have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333384396332168400639786289635840949425656561664 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q647
                       have q649 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q648
                       have q650 := HeckeWeil.Money.payLeft _ _ _ q645 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q649)
                       have q652 := HeckeWeil.Money.payRight _ _ _ q487 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q468 _ q467 q232
                         (@HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q232))
                       let q653 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333384396332168400639786289635840949425656561664
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461)
                       have q654 := HeckeWeil.Money.payRight _ _ _ q653 _ (HeckeWeil.Money.payRight _ _ _ q560 _ q652)
                       let q655 := q560 + q488
                       have q656 := HeckeWeil.Money.payLeaf 11342745564031282115445820247725607048533333333333333333333333333333333333333333333333333333333333384396332168400639786289635840949425656561664 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q656)
                       have q658 := HeckeWeil.Money.payLeft _ _ _ q645 _ (HeckeWeil.Money.payLeft _ _ _ q655 _ q657)
                       let q659 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461)
                       let q660 := q659 + q655
                       have q661 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2 (q653 + q655 + q645) (q660 + q645)
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) q658
                       have q662 := HeckeWeil.Money.payRight _ _ _ q472 _
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ q475 q473 q228
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q588 _ q474 q228
                         (@HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q228)))
                       have q663 := HeckeWeil.Money.payRight _ _ _ q660 _ (HeckeWeil.Money.payLeft _ _ _ q644 _ q662)
                       have q665 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
                       have q666 := HeckeWeil.Money.payLeft _ _ _ q488 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q665)
                       let q667 := q477 + q644
                       have q668 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payRight _ _ _ q659 _ q666)
                       have q669 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000000521993150856719602952816647800332436373504 1179418683747972714364056389358508620906496
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q670 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q669)
                       have q671 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q670)
                       let q672 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000001701411834604692317316873037158841057280000
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461) + q489
                       have q673 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q659 + q489 + q667) (q672 + q667) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q671
                       have q674 := HeckeWeil.Money.payLeft _ _ _ q483 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q478 _ q596)
                       have q675 := HeckeWeil.Money.payRight _ _ _ q672 _ (HeckeWeil.Money.payRight _ _ _ q477 _ q674)
                       have q677 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q678 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q677)
                       have q679 := HeckeWeil.Money.payLeft _ _ _ q485 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q678)
                       let q680 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q462 + q489 + q485
                       have q681 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q680 (q672 + q485) (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) q679
                       have q682 := HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                       have q683 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q682
                       have q684 := HeckeWeil.Money.payLeft _ _ _ q489 _ (HeckeWeil.Money.payLeft _ _ _ q462 _ q683)
                       have q685 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q680 q491 1
                         (HeckeWeil.Money.payLeft _ _ _ q485 _ q684)
                       have q690 := fun (q436 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q437 : q440 ≤ q98) (q441 : q438 = q443) (q444 : 0 < q98)
                         (q445 : q228 = q243) (q446 : q242 = q247) (q447 : q100 ≤ q101) (q448 : q100 = q98) (q449 : log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q442) (q450 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q451 : log 1 = 0) (q452 : log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                         (q453 : HeckeWeil.Money.scale 1
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                         (q454 : q246 = q253) (q455 : q252 = q255) (q456 : q245 = q257) (q457 : q232 = q260) (q458 : q259 = q262) (q459 : q105 = q108) => have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q492 q496
                         (HeckeWeil.Money.flipEq _ _ q459) :); have q508 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q507 (HeckeWeil.Money.weakenEq _ _ q458) :); have q513 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                         (HeckeWeil.Money.payNeg _ _ _ _ q510) q512 (HeckeWeil.Money.flipEq _ _ q457) :); have q524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q517 _ q514) q523
                         (HeckeWeil.Money.weakenEq _ _ q456) :); have q530 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q528 (HeckeWeil.Money.payRight _ _ _ q527 _ q529) (HeckeWeil.Money.flipEq _ _ q455) :);
                         have q531 := (HeckeWeil.Money.stepLL _ _ _ q513 (HeckeWeil.Money.stepLL _ _ _ q524 q530) :); have q532 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q497 q508) q531 :);
                         have q538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q534 (HeckeWeil.Money.payNeg _ _ _ _ q537) (HeckeWeil.Money.weakenEq _ _ q454) :); have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q547 q551
                         (@HeckeWeil.Money.flipEq _ _ q453) :); have q555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q543 _ q550) q554 (@HeckeWeil.Money.flipEq _ _ q452) :);
                         have q559 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q558 _ q556) (HeckeWeil.Money.flipEq _ _ q451) :);
                         have q568 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q565 (HeckeWeil.Money.payRight _ _ _ q567 _ q566) (HeckeWeil.Money.flipEq _ _ q448) :); have q569 := (HeckeWeil.Money.stepLL _ _ _ q555
                         (HeckeWeil.Money.stepLL _ _ _ q559 q568) :); have q570 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q538 q552) q569 :); have q583 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q575 q582
                         (HeckeWeil.Money.weakenEq _ _ q446) :); have q594 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q585 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q589 q593) (HeckeWeil.Money.weakenEq _ _ q445) :);
                         have q607 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 q602) (HeckeWeil.Money.payRight _ _ _ q592 _ q606) (HeckeWeil.Money.flipEq _ _ q441) :);
                         have q614 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q612 (HeckeWeil.Money.payRight _ _ _ q592 _ q613) q449 :); have q622 := (HeckeWeil.Money.stepLL _ _ _ q614 (HeckeWeil.Money.payLe _ _ _ _ _ _ q618 q621 q447) :);
                         have q623 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q583 q594) (HeckeWeil.Money.stepLL _ _ _ q607 q622) :); have q629 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                         (@HeckeWeil.Money.payZero 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 _) q628 q444 :);
                         have q651 := (HeckeWeil.Money.stepTL _ _ _ q629 (HeckeWeil.Money.payLe _ _ _ _ _ _ q646 q650 q437) :); have q676 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q668 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q673 q675) q436 :);
                         have q686 := (HeckeWeil.Money.stepLT _ _ _ q676 (HeckeWeil.Money.payLt _ _ _ _ _ _ q681 q685 q450) :); have q689 := (fun (q460 : q232 ≤ q229) => have q664 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                         (HeckeWeil.Money.payLeft _ _ _ q645 _ q654) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q661 q663) q460 :); have q687 := (HeckeWeil.Money.stepTT _ _ _ q651 (HeckeWeil.Money.stepLT _ _ _ q664 q686) :);
                         have q688 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q532 q570) (HeckeWeil.Money.stepLT _ _ _ q623 q687) :); (HeckeWeil.Money.crash _ q688 :) :); (HeckeWeil.Money.refuteLe _ _ q689 :)
                       have q695 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 88630000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2500 1)
                       have q700 := fun (q691 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q692 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q694 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q691 :);
                         have q697 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44310000 _)))
                         (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 2500 30715692 _))) q692 :); have q699 := (fun (q693 : HeckeWeil.Money.scale 4 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q696 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 88630000 10000 _))) q695 q693 :); have q698 := (HeckeWeil.Money.stepTT _ _ _ q694 (HeckeWeil.Money.stepTT _ _ _ q696 q697) :); (HeckeWeil.Money.crash _ q698 :) :);
                         (HeckeWeil.Money.refuteLt _ _ q699 :)
                       have q701 := HeckeWeil.Money.protectCut _ q700 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                       have q702 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                         (HeckeWeil.Money.Bridge.dyadic _ _ _ q423 2) HeckeWeil.Money.DB.onePos q701
                       have q703 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.evenPos _ 100 q63)
                       have q704 := HeckeWeil.Money.DB.evenPos _ 80 (HeckeWeil.Money.DB.evenPos _ 100 q63)
                       have q705 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q224) q704
                       have q706 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q226) (HeckeWeil.Money.DB.mulPP _ _ q703 q705)
                       have q707 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q703 q705)
                       have q708 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                       have q709 := HeckeWeil.Money.protectCut _ q690 q702 (@HeckeWeil.Money.Bridge.tangent _ q98 q438 (@HeckeWeil.Money.Bridge.right q98) 128 q190) (HeckeWeil.Money.DB.mulLogP _ _ q190) q190
                         (HeckeWeil.Money.DB.mulLogP _ _ q706) q707 q191 (HeckeWeil.Money.DB.rpLog _ _ _ q192 q193) (@HeckeWeil.Money.DB.logPosLe _ q56 (@exp_pos _) q189) HeckeWeil.Money.LogConst.upper log_one (@log_exp _) q708
                         (log_inv q224) (HeckeWeil.Money.DB.powLog q5 80) (HeckeWeil.Money.DB.powLog q5 2) (log_inv q230) (HeckeWeil.Money.DB.powLog q5 76) (HeckeWeil.Money.DB.powLog q4 100)
                       have q710 := HeckeWeil.Money.DB.evenPos _ 76 (HeckeWeil.Money.DB.evenPos _ 100 q63)
                       have q711 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q230) q710
                       let q713 := q236 + q227
                       let q715 := q227 + q713
                       let q718 := HeckeWeil.Money.scale 4 q227
                       let q720 := HeckeWeil.Money.scale 2 q236
                       let q721 := HeckeWeil.Money.scale 2 q715
                       have q722 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q713 + (q721 + HeckeWeil.Money.scale 2 q231)) _ (@HeckeWeil.Money.payRight 2 q720 _ q718 q236 (@HeckeWeil.Money.payLeaf 2 2 q236))
                       let q723 := HeckeWeil.Money.scale 4 q236
                       have q724 := HeckeWeil.Money.payLeft _ _ _ q723 _ (HeckeWeil.Money.payLeaf 4 2 q227)
                       have q725 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q713 + (q721 + HeckeWeil.Money.scale 2 q231)) _ q724
                       have q727 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q231) _ (HeckeWeil.Money.payLeaf 0 2 q715)
                       have q728 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q713) _ q727
                       have q729 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 q227 + q723) _ q728
                       have q730 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q713 + (HeckeWeil.Money.scale 0 q715 + HeckeWeil.Money.scale 2 q231)) _ (@HeckeWeil.Money.payLeft 2 _ _ q723 q227
                         (@HeckeWeil.Money.payLeaf 6 2 q227))
                       let q731 := HeckeWeil.Money.scale 8 q227 + q723
                       have q732 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q715 + HeckeWeil.Money.scale 2 q231) _ (HeckeWeil.Money.payLeaf 0 2 q713)
                       have q733 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q730 (HeckeWeil.Money.payRight _ _ _ q731 _ q732)
                       let q735 := HeckeWeil.Money.scale 2 q713
                       have q736 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q715) _ (HeckeWeil.Money.payLeaf 0 2 q231)
                       have q737 := HeckeWeil.Money.payRight _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q735 _ q736)
                       let q739 := q718 + q723
                       let q740 := q735 + (q721 + HeckeWeil.Money.scale 0 q231)
                       have q741 := HeckeWeil.Money.payScale 1 4 (q739 + q740) (q731 + q740) q227 (@HeckeWeil.Money.payLeft 4 _ q731 _ q227 (@HeckeWeil.Money.payLeft 4 q718 _ q723 q227 (@HeckeWeil.Money.payLeaf 4 4 q227)))
                       have q742 := HeckeWeil.Money.payRight _ _ _ q739 _ (@HeckeWeil.Money.payRight 1 _ _ q735 q231 (@HeckeWeil.Money.payRight 1 _ _ q721 q231 (@HeckeWeil.Money.payLeaf 0 1 q231)))
                       let q743 := q718 + q720
                       let q744 := q735 + (q721 + HeckeWeil.Money.scale 1 q231)
                       have q745 := HeckeWeil.Money.payScale 1 2 (q743 + q744) (q739 + q744) q236 (@HeckeWeil.Money.payLeft 2 _ q739 _ q236 (@HeckeWeil.Money.payRight 2 q720 q723 q718 q236 (@HeckeWeil.Money.payLeaf 2 2 q236)))
                       have q746 := HeckeWeil.Money.payRight _ _ _ q743 _ (@HeckeWeil.Money.payRight 1 _ _ q735 q231 (@HeckeWeil.Money.payRight 1 _ _ q721 q231 (@HeckeWeil.Money.payLeaf 1 1 q231)))
                       have q750 := fun (q712 : q713 = q713) (q714 : q715 = q715) (q716 : q231 < q715) (q717 : q718 ≤ q231) => have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q713
                         (@HeckeWeil.Money.payLeft 2 _ _ _ q713 (@HeckeWeil.Money.payLeaf 0 2 q713))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q722 q725) (HeckeWeil.Money.weakenEq _ _ q712) :);
                         have q734 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q729 q733 (HeckeWeil.Money.weakenEq _ _ q714) :); have q738 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q737 (@HeckeWeil.Money.payRight 2 _ _ q731 q715
                         (@HeckeWeil.Money.payRight 2 _ _ q735 q715 (@HeckeWeil.Money.payLeft 2 _ q721 _ q715 (HeckeWeil.Money.payLeaf 0 2 q715)))) q716 :); have q749 := (fun (q719 : q720 ≤ q231) =>
                         have q747 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q741 q742 q717) (HeckeWeil.Money.payLe _ _ _ _ _ _ q745 q746 q719) :); have q748 := (HeckeWeil.Money.stepLT _ _ _
                         (HeckeWeil.Money.stepLL _ _ _ q726 q734) (HeckeWeil.Money.stepTL _ _ _ q738 q747) :); (HeckeWeil.Money.crash _ q748 :) :); (HeckeWeil.Money.refuteLe _ _ q749 :)
                       have q751 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 80 :)
                       have q752 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q82 (Nat.cast (OfNat.ofNat (nat_lit 80)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 80) (@HeckeWeil.Money.NormLemma.tr _ _ q224
                         (@HeckeWeil.Money.NormLemma.co₂ _ q82 q5 _ _ q79 (@HeckeWeil.Money.NormLemma.qp_nat 79)) (@HeckeWeil.Money.NormLemma.rpnat q5 79))
                       have q753 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q752)
                       have q754 := HeckeWeil.Money.NormLemma.tr _ _ _ q753 (HeckeWeil.Money.NormLemma.ti1' q225)
                       have q755 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q82 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2) (@HeckeWeil.Money.NormLemma.tr _ _ q223
                         (@HeckeWeil.Money.NormLemma.co₂ _ q82 q5 _ _ q79 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q5 1))
                       have q756 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q751 q754) q755
                       have q757 := HeckeWeil.Money.NormLemma.tr _ _ _ q756 (HeckeWeil.Money.NormLemma.ticomm q225 q223)
                       have q758 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q757
                       have q759 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 390 :)
                       have q760 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q82 (Nat.cast (OfNat.ofNat (nat_lit 390)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 390) (@HeckeWeil.Money.NormLemma.tr _ _ q234
                         (@HeckeWeil.Money.NormLemma.co₂ _ q82 q5 _ _ q79 (@HeckeWeil.Money.NormLemma.qp_nat 389)) (@HeckeWeil.Money.NormLemma.rpnat q5 389))
                       have q761 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q760)
                       have q762 := HeckeWeil.Money.NormLemma.tr _ _ _ q761 (HeckeWeil.Money.NormLemma.ti1' q235)
                       have q763 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q86) (HeckeWeil.Money.NormLemma.tr _ _ _ q759 q762)
                       have q764 := HeckeWeil.Money.NormLemma.tr _ _ _ q763 (HeckeWeil.Money.NormLemma.ticomm q11 q235)
                       have q765 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q764 q758
                       have q766 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q758 q765
                       have q767 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 76 :)
                       have q768 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q82 (Nat.cast (OfNat.ofNat (nat_lit 76)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 76) (@HeckeWeil.Money.NormLemma.tr _ _ q230
                         (@HeckeWeil.Money.NormLemma.co₂ _ q82 q5 _ _ q79 (@HeckeWeil.Money.NormLemma.qp_nat 75)) (@HeckeWeil.Money.NormLemma.rpnat q5 75))
                       have q769 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q768)
                       have q770 := HeckeWeil.Money.NormLemma.tr _ _ _ q769 (HeckeWeil.Money.NormLemma.ti1' q231)
                       have q771 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q766 (HeckeWeil.Money.NormLemma.tr _ _ _ q767 q770)
                       have q778 := fun (q773 : q229 ≤ q232) (q774 : 0 < q231) => have q777 := (fun (q775 : q231 < q718) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q231 q232
                         (HeckeWeil.Money.Bridge.right q231) _ q718 q229 (@HeckeWeil.Money.Bridge.dyadic _ q227 q228 (@HeckeWeil.Money.Bridge.right q227) 2) q774 q775) q773 :); (HeckeWeil.Money.refuteLt _ _ q777 :)
                       have q805 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q806 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q805)
                       let q807 := q595 + (q603 + (q608 + (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                       have q808 := HeckeWeil.Money.payLeft _ _ _ q807 _ (HeckeWeil.Money.payLeft _ _ _ q561 _ q806)
                       let q809 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) + q129
                       let q810 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q809 + q561 + q807
                       have q811 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q810 (q592 + q807) (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) q808
                       have q812 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                       have q813 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q812
                       have q814 := HeckeWeil.Money.payLeft _ _ _ q561 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q813)
                       let q815 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q809
                       have q816 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q810 (q815 + q561 + q807) 1
                         (HeckeWeil.Money.payLeft _ _ _ q807 _ q814)
                       have q820 := HeckeWeil.Money.payRight _ _ _ q815 _
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q516 _ q560 q101
                         (@HeckeWeil.Money.payLeft 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q117 q487 q515 q101 q466))
                       have q822 := HeckeWeil.Money.payLeft _ _ _ q620 _
                         (@HeckeWeil.Money.payLeft 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 q815 _ q624 q98
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 q809 _ _ q98
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 q129 q630 _ q98 q625)))
                       let q824 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333383545626251098293627631199322370005127921664 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) + q630
                       have q825 := HeckeWeil.Money.payRight _ _ _
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q824 + q624) _
                         (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q644 _ q595 q438 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q483 _ q619 q438
                         (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q480 q608 q482 q438 q604)))
                       have q826 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                       have q827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q826
                       have q828 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q824 _ q827)
                       have q829 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q825 (HeckeWeil.Money.payLeft _ _ _ q620 _ q828)
                       have q830 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 75482795759870253719299608918944551738015744
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q831 := HeckeWeil.Money.payRight _ _ _
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q630 _ q830)
                       have q832 := HeckeWeil.Money.payLeft _ _ _ q620 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q831)
                       let q833 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q630) + q624 + q620
                       have q834 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q833
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q824 + q624 + q620) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q832
                       have q835 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q829 (HeckeWeil.Money.payNeg _ _ _ _ q834)
                       have q836 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q824 + q624 + q645) q833 q439 q835
                       have q837 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333383545626251098293627631199322370005127921664 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0))) _ q647
                       have q838 := HeckeWeil.Money.payRight _ _ _
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q837
                       have q839 := HeckeWeil.Money.payLeft _ _ _ q645 _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q838)
                       have q840 := HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333383545626251098293627631199322370005127921664 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q841 := HeckeWeil.Money.payRight _ _ _
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q840)
                       have q842 := HeckeWeil.Money.payLeft _ _ _ q645 _ (HeckeWeil.Money.payLeft _ _ _ q655 _ q841)
                       let q843 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461)
                       have q844 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333383545626251098293627631199322370005127921664
                         (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q461) + q655 + q645) (q843 + q655 + q645) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q842
                       have q845 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q844
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q645 q667 _ q228
                         (HeckeWeil.Money.payLeft _ _ _ q644 _ q662))
                       have q847 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                         (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q848 := HeckeWeil.Money.payRight _ _ _
                         (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q461 _ q847)
                       have q849 := HeckeWeil.Money.payLeft _ _ _ q667 _ (HeckeWeil.Money.payLeft _ _ _ q489 _ q848)
                       have q850 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q843 + q489 + q667) (q490 + q667) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q849
                       have q851 := HeckeWeil.Money.payRight _ _ _ q490 _ (HeckeWeil.Money.payRight _ _ _ q477 _ q674)
                       have q859 := fun (q779 : q105 = q108 → q259 = q262 → q232 = q260 → q245 = q257 → q252 = q255 → q246 = q253 → q100 = q98 → q242 = q247 → q228 = q243 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) → q100 ≤ q101 → 0 < q98 → q232 < q229 → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q780 : q440 ≤ q98) (q781 : q438 = q443) (q782 : 0 < q98)
                         (q783 : q228 = q243) (q784 : q242 = q247) (q785 : q100 ≤ q101) (q786 : q100 = q98) (q787 : log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q442) (q788 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q789 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q790 : log 1 = 0) (q791 : log (rexp
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                         (q792 : HeckeWeil.Money.scale 1
                         (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                         (q793 : q246 = q253) (q794 : q252 = q255) (q795 : q245 = q257) (q796 : q232 = q260) (q797 : q259 = q262) (q798 : q105 = q108) (q799 : @LT.lt ℝ _ 0 1) => have q801 := (HeckeWeil.Money.stepLL _ _ _
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ q260 q232
                         (HeckeWeil.Money.payNeg _ _ _ _ q510) q512 (@HeckeWeil.Money.flipEq q232 q260 q796)) (@HeckeWeil.Money.stepLL _ q522 _
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q522 q245 q257
                         (HeckeWeil.Money.payRight _ _ _ q517 _ q514) q523 (@HeckeWeil.Money.weakenEq q245 q257 q795))
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q522 _ _ q255 q252 q528
                         (HeckeWeil.Money.payRight _ _ _ q527 _ q529) (@HeckeWeil.Money.flipEq q252 q255 q794))) :); have q802 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL q491 _ _
                         (@HeckeWeil.Money.payLe 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q491 _ _ q108 q105 q492 q496
                         (@HeckeWeil.Money.flipEq q105 q108 q798))
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ q259 q262 q500 q507
                         (@HeckeWeil.Money.weakenEq q259 q262 q797))) q801 :); have q803 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 589709341873986357182028194679254310453248 _ q546 _ _ _
                         (HeckeWeil.Money.payLeft _ _ _ q543 _ q550) q554 (@HeckeWeil.Money.flipEq _ _ q791)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 589709341873986357182028194679254310453248 _ _ _ _ _
                         (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q558 _ q556) (@HeckeWeil.Money.flipEq _ _ q790))
                         (@HeckeWeil.Money.payLe 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 _ _ _ q98 q100 q565
                         (HeckeWeil.Money.payRight _ _ _ q567 _ q566) (@HeckeWeil.Money.flipEq q100 q98 q786))) :); have q804 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ q246 q253 q534
                         (HeckeWeil.Money.payNeg _ _ _ _ q537) (@HeckeWeil.Money.weakenEq q246 q253 q793)) (@HeckeWeil.Money.payLe 589709341873986357182028194679254310453248 _ q546 _ _ _ q547 q551
                         (@HeckeWeil.Money.flipEq _ _ q792))) q803 :); have q817 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q811 q816 q788)
                         (@HeckeWeil.Money.payLe 589709341873986357182028194679254310453248 _ _ _ _ q442 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q807 _ _ (HeckeWeil.Money.payRight _ _ _ q595 _ q611))
                         (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ q442 q613) q787) :); have q818 := (HeckeWeil.Money.stepLT _ _ _
                         (@HeckeWeil.Money.payLe 589709341873986357182028194679254310453248 _ _ _ q443 q438 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 q602) (HeckeWeil.Money.payRight _ _ _ q592 _ q606)
                         (@HeckeWeil.Money.flipEq q438 q443 q781)) q817 :); have q819 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ q242 q247 q575 q582
                         (@HeckeWeil.Money.weakenEq q242 q247 q784))
                         (@HeckeWeil.Money.payLe 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ _ q228 q243 q585
                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q589 q593) (@HeckeWeil.Money.weakenEq q228 q243 q783))) q818 :); have q821 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                         (@HeckeWeil.Money.payRight 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184000 q620 _ _ q100
                         (HeckeWeil.Money.payRight _ _ _ q595 _ q617)) (HeckeWeil.Money.payLeft _ _ _ q620 _ q820) q785 :); have q823 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                         (@HeckeWeil.Money.payZero 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981182267 _) q822 q782 :); have q858 := (fun
                         (q800 : q232 < q229) => have q846 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                         (@HeckeWeil.Money.payLeft 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 _ _ q645 q232
                         (@HeckeWeil.Money.payRight 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q655 q624 _ q232
                         (HeckeWeil.Money.payRight _ _ _ q560 _ q652))) q845 q800 :); have q852 := (q779 q798 q797 q796 q795 q794 q793 q786 q784 q783 q789 q785 q782 q800 :); have q853 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                         (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q423 2) q799 q852 :); have q854 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                         (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q667 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q489 q655 q843 _ q666))
                         (HeckeWeil.Money.payPlus _ _ _ _ _ _ q850 q851) q853 :); have q855 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q836 q839 q780) (HeckeWeil.Money.stepTL _ _ _ q846 q854) :);
                         have q856 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q821 q823) q855 :); have q857 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q802 q804)
                         (HeckeWeil.Money.stepTT _ _ _ q819 q856) :); (HeckeWeil.Money.crash _ q857 :) :); (HeckeWeil.Money.refuteLt _ _ q858 :)
                       let q874 := HeckeWeil.Money.scale 1181600 q98
                       let q875 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q874
                       let q876 := HeckeWeil.Money.scale 6931 1 + q875
                       let q877 := HeckeWeil.Money.scale 5908 q259
                       have q878 := HeckeWeil.Money.payLeft _ _ _ q877 _ (HeckeWeil.Money.payLeaf 0 1181600 q101)
                       have q879 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 472640 q105) _ q878
                       let q880 := HeckeWeil.Money.scale 5908 q252
                       let q881 := HeckeWeil.Money.scale 5908 q245 + q880
                       let q882 := HeckeWeil.Money.scale 5908 q232 + q881
                       let q883 := HeckeWeil.Money.scale 5908 q246
                       let q884 := HeckeWeil.Money.scale 5908 q242
                       let q885 := q883 + q884
                       let q886 := HeckeWeil.Money.scale 5908 q228
                       let q887 := HeckeWeil.Money.scale 1181600 q100
                       let q888 := q886 + q887
                       let q889 := q885 + q888
                       let q890 := q882 + q889
                       have q891 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q879)
                       let q892 := q117 + q877
                       let q893 := HeckeWeil.Money.scale 472640 q105 + q892
                       let q894 := q876 + q893
                       let q895 := HeckeWeil.Money.scale 472640 q105 + (HeckeWeil.Money.scale 1181600 q101 + q877)
                       have q896 := HeckeWeil.Money.payScale 11816 100 (q894 + q890) (q876 + q895 + q890) q101 q891
                       have q897 := HeckeWeil.Money.payLeft _ _ _ q890 _ (@HeckeWeil.Money.payRight 11816 q893 _ q876 q105 (@HeckeWeil.Money.payLeft 11816 _ _ q892 q105 (@HeckeWeil.Money.payLeaf 472640 11816 q105)))
                       have q899 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeaf 0 5908 q259)
                       have q900 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 484456 q105) _ q899
                       have q901 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q900)
                       let q902 := q117 + q501
                       have q903 := HeckeWeil.Money.payLeft _ _ _ q902 _ (HeckeWeil.Money.payLeaf 484456 449008 q105)
                       have q904 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q903)
                       have q905 := HeckeWeil.Money.payScale 5908 76 (q876 + (HeckeWeil.Money.scale 484456 q105 + q902) + q890) (q876 + (HeckeWeil.Money.scale 933464 q105 + q902) + q890) q105 q904
                       have q907 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 933464 q105) _ q899
                       have q908 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payRight _ _ _ q876 _ q907)
                       let q909 := q876 + (HeckeWeil.Money.scale 933464 q105 + q892)
                       have q910 := HeckeWeil.Money.payRight _ _ _ q909 _ (@HeckeWeil.Money.payLeft 5908 q882 _ q889 q232 (@HeckeWeil.Money.payLeft 5908 _ _ q881 q232 (@HeckeWeil.Money.payLeaf 5908 5908 q232)))
                       let q913 := HeckeWeil.Money.scale 11816 q232
                       have q914 := HeckeWeil.Money.payRight _ _ _ q913 _ (@HeckeWeil.Money.payLeft 5908 q519 _ q880 q245 (@HeckeWeil.Money.payLeaf 0 5908 q245))
                       have q915 := HeckeWeil.Money.payRight _ _ _ q909 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q914)
                       let q916 := q913 + (q519 + q880)
                       let q917 := q916 + q889
                       have q918 := HeckeWeil.Money.payLeft _ _ _ q917 _ (@HeckeWeil.Money.payRight 11816 _ _ q876 q105 (@HeckeWeil.Money.payLeft 11816 _ _ q892 q105 (@HeckeWeil.Money.payLeaf 933464 11816 q105)))
                       let q919 := q876 + (HeckeWeil.Money.scale 945280 q105 + q892) + q917
                       have q920 := HeckeWeil.Money.payScale 5908 2 (q909 + q917) q919 q105 q918
                       have q922 := HeckeWeil.Money.payLeft _ _ _ q917 _ (@HeckeWeil.Money.payRight 472640 q893 _ q876 q105 (@HeckeWeil.Money.payLeft 472640 _ _ q892 q105 (@HeckeWeil.Money.payLeaf 472640 472640 q105)))
                       have q923 := HeckeWeil.Money.payScale 5908 80 (q894 + q917) q919 q105 q922
                       have q924 := HeckeWeil.Money.payLeft _ _ _ q889 _ (@HeckeWeil.Money.payRight 5908 _ _ q913 q252 (@HeckeWeil.Money.payRight 5908 q880 _ q519 q252 (@HeckeWeil.Money.payLeaf 5908 5908 q252)))
                       have q926 := HeckeWeil.Money.payRight _ _ _ (q913 + (q519 + HeckeWeil.Money.scale 11816 q252)) _ (@HeckeWeil.Money.payLeft 5908 _ q885 q888 q246 (@HeckeWeil.Money.payLeft 5908 q535 q883 q884 q246
                         (@HeckeWeil.Money.payLeaf 0 5908 q246)))
                       let q927 := q535 + q884 + q888
                       have q928 := HeckeWeil.Money.payLeft _ _ _ q927 _ (@HeckeWeil.Money.payRight 5908 _ _ q913 q252 (@HeckeWeil.Money.payRight 5908 q880 _ q519 q252 (@HeckeWeil.Money.payLeaf 5908 5908 q252)))
                       have q929 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q894 _ q928)
                       have q931 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1181600 q98)
                       have q932 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q931
                       have q933 := HeckeWeil.Money.payLeft _ _ _ (q916 + q927) _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q932)
                       have q934 := HeckeWeil.Money.payRight _ _ _ (q535 + q884) _ (@HeckeWeil.Money.payRight 1181600 q887 _ q886 q100 (@HeckeWeil.Money.payLeaf 1181600 1181600 q100))
                       let q935 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q129) + q893
                       have q936 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q916 _ q934)
                       have q939 := HeckeWeil.Money.payRight _ _ _ q535 _ (HeckeWeil.Money.payLeaf 0 5908 q242)
                       let q940 := HeckeWeil.Money.scale 2363200 q100
                       have q941 := HeckeWeil.Money.payLeft _ _ _ (q886 + q940) _ q939
                       have q942 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q916 _ q941)
                       let q943 := q913 + q881
                       have q944 := HeckeWeil.Money.payLeft _ _ _ q576 _ (HeckeWeil.Money.payLeaf 0 5908 q246)
                       have q945 := HeckeWeil.Money.payLeft _ _ _ (q886 + q940) _ q944
                       have q946 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q943 _ q945)
                       have q947 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 5908 _ _ q935 q245 (@HeckeWeil.Money.payLeft 5908 q916 _ _ q245 q914)) q946
                       have q949 := HeckeWeil.Money.payLeft _ _ _ q940 _ (HeckeWeil.Money.payLeaf 0 5908 q228)
                       have q950 := HeckeWeil.Money.payRight _ _ _ (q883 + q576) _ q949
                       have q951 := HeckeWeil.Money.payRight _ _ _ q935 _ (HeckeWeil.Money.payRight _ _ _ q943 _ q950)
                       have q952 := HeckeWeil.Money.payLeaf 27724 5908 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q953 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q952)
                       let q954 := q588 + q940
                       have q955 := HeckeWeil.Money.payLeft _ _ _ (q943 + (q883 + q576 + q954)) _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q953)
                       let q956 := HeckeWeil.Money.scale 33632 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q129
                       let q957 := HeckeWeil.Money.scale 6931 1 + q956 + q893
                       have q958 := HeckeWeil.Money.payRight _ _ _ q957 _ (@HeckeWeil.Money.payRight 5908 _ _ q943 q242 (@HeckeWeil.Money.payLeft 5908 _ q885 q954 q242 (@HeckeWeil.Money.payRight 5908 q576 q884 q883 q242
                         (HeckeWeil.Money.payLeaf 0 5908 q242))))
                       let q960 := q943 + (q885 + q954)
                       have q961 := HeckeWeil.Money.payLeft _ _ _ q956 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                       have q962 := HeckeWeil.Money.payLeft _ _ _ q960 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q961)
                       let q963 := HeckeWeil.Money.scale 0 1 + q956 + q893 + q960
                       have q964 := HeckeWeil.Money.payScale 1 6931 q963 (q957 + q960) 1 q962
                       have q965 := HeckeWeil.Money.payLeaf 33632 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q966 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q129 _ q965)
                       have q967 := HeckeWeil.Money.payLeft _ _ _ q960 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q966)
                       let q968 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 43632 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q129)
                       let q969 := q968 + q893
                       have q970 := HeckeWeil.Money.payScale 1 10000 q963 (q969 + q960) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q967
                       have q972 := HeckeWeil.Money.payRight _ _ _ q943 _ (@HeckeWeil.Money.payRight 1181600 _ q954 q885 q100 (@HeckeWeil.Money.payRight 1181600 q887 q940 q588 q100 (@HeckeWeil.Money.payLeaf 1181600 1181600 q100)))
                       let q974 := q885 + (q588 + q887)
                       let q975 := q943 + q974
                       have q976 := HeckeWeil.Money.payLeft _ _ _ q975 _ (@HeckeWeil.Money.payLeft 1181600 q968 _ q895 q98 (@HeckeWeil.Money.payRight 1181600 _ _ _ q98 (@HeckeWeil.Money.payRight 1181600 q129 q874 _ q98
                         (HeckeWeil.Money.payLeaf 0 1181600 q98))))
                       have q978 := HeckeWeil.Money.payLeft _ _ _ q974 _ (@HeckeWeil.Money.payLeft 5908 _ q913 q881 q232 (@HeckeWeil.Money.payLeaf 5908 5908 q232))
                       let q979 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 43632 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q874) + q895
                       have q980 := HeckeWeil.Money.payLeaf 43632 11816 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q981 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q874 _ q980)
                       let q982 := q882 + q974
                       have q983 := HeckeWeil.Money.payLeft _ _ _ q982 _ (HeckeWeil.Money.payLeft _ _ _ q895 _ q981)
                       let q984 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q874) + q895
                       have q985 := HeckeWeil.Money.payScale 5908 2 (q979 + q982) (q984 + q982) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q983
                       have q986 := HeckeWeil.Money.payRight _ _ _ q882 _ (@HeckeWeil.Money.payRight 5908 _ q888 q885 q228 (@HeckeWeil.Money.payLeft 5908 q588 q886 q887 q228 (HeckeWeil.Money.payLeaf 0 5908 q228)))
                       have q987 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q985 (HeckeWeil.Money.payRight _ _ _ q984 _ q986)
                       have q989 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                       have q990 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q874 _ q989)
                       have q991 := HeckeWeil.Money.payLeft _ _ _ q890 _ (HeckeWeil.Money.payLeft _ _ _ q895 _ q990)
                       have q992 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q875 + q895 + q890) (q984 + q890) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q991
                       have q998 := fun (q860 : q105 = q108) (q861 : q259 = q262) (q862 : q232 = q260) (q863 : q245 = q257) (q864 : q252 = q255) (q865 : q246 = q253) (q866 : q100 = q98) (q867 : q242 = q247) (q868 : q228 = q243)
                         (q869 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q870 : q100 ≤ q101) (q871 : 0 < q98) (q872 : q232 < q229) =>
                         have q898 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q896 q897 (HeckeWeil.Money.flipEq _ _ q860) :); have q906 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q901 q905 (HeckeWeil.Money.weakenEq _ _ q861) :);
                         have q911 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q908) q910 (HeckeWeil.Money.flipEq _ _ q862) :); have q912 := (HeckeWeil.Money.stepLL _ _ _ q898
                         (HeckeWeil.Money.stepLL _ _ _ q906 q911) :); have q921 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q915 q920 (HeckeWeil.Money.weakenEq _ _ q863) :); have q925 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q923
                         (HeckeWeil.Money.payRight _ _ _ q894 _ q924) (HeckeWeil.Money.flipEq _ _ q864) :); have q930 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q894 _ q926) q929
                         (HeckeWeil.Money.weakenEq _ _ q865) :); have q937 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q933 q936 (HeckeWeil.Money.flipEq _ _ q866) :); have q938 := (HeckeWeil.Money.stepLL _ _ _
                         (HeckeWeil.Money.stepLL _ _ _ q921 q925) (HeckeWeil.Money.stepLL _ _ _ q930 q937) :); have q948 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q942 q947 (HeckeWeil.Money.weakenEq _ _ q867) :);
                         have q959 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q951 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q955 q958) (HeckeWeil.Money.weakenEq _ _ q868) :); have q971 := (HeckeWeil.Money.stepLT _ _ _ q959
                         (HeckeWeil.Money.payLt _ _ _ _ _ _ q964 q970 q869) :); have q973 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q969 _ q972) (@HeckeWeil.Money.payLeft 1181600 q969 _ _ q101
                         (@HeckeWeil.Money.payRight 1181600 q893 q895 q968 q101 q879)) q870 :); have q977 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1181600 _) q976 q871 :);
                         have q988 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q979 _ q978) q987 q872 :); have q997 := (fun (q873 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                         have q993 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q992 (@HeckeWeil.Money.payLeft 6931 _ _ q890 _ (@HeckeWeil.Money.payLeft 6931 _ q876 q895 _ (@HeckeWeil.Money.payLeft 6931 _ _ q875 _
                         (HeckeWeil.Money.payLeaf 0 6931 1)))) q873 :); have q994 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q973 q977) (HeckeWeil.Money.stepTT _ _ _ q988 q993) :);
                         have q995 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q948 q971) q994 :); have q996 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q912 q938) q995 :);
                         (HeckeWeil.Money.crash _ q996 :) :); (HeckeWeil.Money.refuteLt _ _ q997 :)
                       have q999 := HeckeWeil.Money.protectCut _ q859 (HeckeWeil.Money.protectCut _ q998) (@HeckeWeil.Money.Bridge.tangent _ q98 q438 (@HeckeWeil.Money.Bridge.right q98) 128 q190) (HeckeWeil.Money.DB.mulLogP _ _ q190) q190
                         (HeckeWeil.Money.DB.mulLogP _ _ q706) q707 q191 (HeckeWeil.Money.DB.rpLog _ _ _ q192 q193) (@HeckeWeil.Money.DB.logPosLe _ q56 (@exp_pos _) q189) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one
                         (@log_exp _) q708 (log_inv q224) (HeckeWeil.Money.DB.powLog q5 80) (HeckeWeil.Money.DB.powLog q5 2) (log_inv q230) (HeckeWeil.Money.DB.powLog q5 76) (HeckeWeil.Money.DB.powLog q4 100) HeckeWeil.Money.DB.onePos
                       have q1010 := fun (q1002 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1003 : HeckeWeil.Money.scale 10000 (log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1005 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3068 6931 _ _ _ (@HeckeWeil.Money.payLeft 21264308 _ _ _ _
                         (@HeckeWeil.Money.payLeaf 10000 21264308 _))) (@HeckeWeil.Money.payScale 3068 10000 _ _ _ (@HeckeWeil.Money.payRight 30680000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30690000 30680000 _))) q1002 :);
                         have q1006 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 3069 10000 _ _ _ (@HeckeWeil.Money.payRight 30690000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                         (@HeckeWeil.Money.payScale 3069 6932 _ _ _ (@HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 21274308 _))) q1003 :); have q1009 := (fun (q1004 : 1 ≤ log
                         (HeckeWeil.Money.NormLemma.qp 1 0)) => have q1007 := (HeckeWeil.Money.stepTL _ _ _ q1006 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payLeft 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 21274308 10000 _))
                         (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 30680000 10000 _)) q1004) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q1005 q1007) :) :); (HeckeWeil.Money.refuteLe _ _ q1009 :)
                       have q1011 := HeckeWeil.Money.protectCut _ q1010 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                       have q1012 := HeckeWeil.Money.Bridge.cmpLt _ _ _ q423 _ _ _ (HeckeWeil.Money.Bridge.right 1) q182 q1011
                       have q1013 := HeckeWeil.Money.DB.evenPos _ 390 (HeckeWeil.Money.DB.evenPos _ 100 q63)
                       have q1014 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q234) q1013
                       have q1015 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q1014 q208)
                       have q1018 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 2 q6 + HeckeWeil.Money.scale 2 q7)) _ (@HeckeWeil.Money.payLeft 2 q30 _ q12 q8 (HeckeWeil.Money.payLeaf 0 2 q8))
                       have q1019 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q6 + HeckeWeil.Money.scale 2 q7) _ (HeckeWeil.Money.payLeaf 0 2 1)
                       have q1020 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1018 (HeckeWeil.Money.payLeft _ _ _ q13 _ q1019)
                       have q1021 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q211 _ q7 (@HeckeWeil.Money.payRight 2 _ _ _ q7 (@HeckeWeil.Money.payRight 2 _ q21 _ q7 (HeckeWeil.Money.payLeaf 2 2 q7)))) q1020
                         (HeckeWeil.Money.DB.floorB q7)
                       have q1024 := fun (q1 : (¬q3 ≤ 1 / Param.P p ^ 76 :)) => have q772 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q771 q1) :); have q1000 := (HeckeWeil.Money.protectCut _ q750
                         (HeckeWeil.Money.NormLemma.rr q713) (HeckeWeil.Money.NormLemma.rr q715) q772 (HeckeWeil.Money.protectCut _ q778 q999 q711) :); have q1001 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
                         (HeckeWeil.Money.Bridge.right q231) _ q720 _ (@HeckeWeil.Money.Bridge.dyadic _ q236 q237 (@HeckeWeil.Money.Bridge.right q236) 1) q711 q1000 :);
                         have q1016 := (HeckeWeil.Money.protectCut _ q422 q435 q709 q1001 q1012 q1015 (HeckeWeil.Money.DB.mulLogP _ _ q706) q707 (log_inv q234) (HeckeWeil.Money.DB.powLog q5 390) (log_inv q224)
                         (HeckeWeil.Money.DB.powLog q5 80) (HeckeWeil.Money.DB.powLog q5 2) (log_inv q230) (HeckeWeil.Money.DB.powLog q5 76) (HeckeWeil.Money.DB.powLog q5 110) :); have q1017 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q213
                         (@HeckeWeil.Money.payRight 1 q212 _ q211 q11 (@HeckeWeil.Money.payRight 1 _ q12 q30 q11 (@HeckeWeil.Money.payRight 1 _ _ q10 q11 (HeckeWeil.Money.payLeaf 1 1 q11))))
                         (HeckeWeil.Money.protectCut _ q220 q1016 q208) :); have q1022 := (HeckeWeil.Money.stepLT _ _ _ q210 (HeckeWeil.Money.stepTT _ _ _ q1017 q1021) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q68 q1022) :)
                       exact Classical.byContradiction q1024))

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
