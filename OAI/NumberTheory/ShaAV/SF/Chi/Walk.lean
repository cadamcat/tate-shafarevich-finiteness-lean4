-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Chi.Pair
public import OAI.NumberTheory.ShaFiniteness.Chi.Burst
public import OAI.NumberTheory.ShaAV.SF.Activation.Day

/- Modified from ShaFiniteness.Chi.Walk; see also credits in ShaFiniteness. -/

/-!
# Path through the marker charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.SceneV
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

lemma branch_route (x : c.S.State) (g t σ) :
    c.P.branch σ (cut (c.P.route g (c.showFlag x)) t) =
    c.P.branch σ (c.S.realize c.slot (cut (c.S.meter.act (g σ) x) t)) := by
  rw [← c.cut_show, c.show_act, c.P.cut_route, c.P.cut_route,
    c.P.branch_act _ (d.script.rat_gates _), c.P.branch_act _ (d.script.rat_gates _)]
  rfl

lemma split_route (x : c.S.State) (g t) :
    c.P.Split (cut (c.P.route g (c.showFlag x)) t) := by
  rw [c.P.cut_route, c.cut_show]
  exact (c.S.tie.split _ (c.S.good _)).map (d.script.rat_gates _)

lemma cal_route (x : c.S.State) (g t) :
    c.P.Cal (cut (c.P.route g (c.showFlag x)) t) := by
  refine c.full.cal_split (c.split_route x g t) fun σ => ?_
  rw [c.branch_route]
  exact c.S.tie.cal_branch _ _ (c.S.good _)

variable (w : FinEmb d.K d.arena.p)

abbrev L := c.P.base (c.day w).v

abbrev R (x : ℝ) := c.P.shift (c.day w).v x (c.L w)

def cuts (v : VPlace d.K d.arena.p) (i : Fin c.dose.g.n) : c.S.tape.Cut :=
  (cut (c.dose.Q v) (c.dose.g i.succ) : c.S.states).val

/-- Path of lattices ending at the charged lattice. -/
def walk (j : Fin (c.dose.g.n + 1)) :=
  c.S.bases (c.dose.g.rush c.cuts j) c.slot (c.day w).v

lemma walk_zero : c.walk w 0 = c.L w := by rw [walk, Levels.rush_zero]; rfl

lemma walk_last : c.walk w (Fin.last _) = (c.day w).lat := by
  have e : c.dose.hist = c.dose.g.rounds c.cuts := c.S.charges_eq ..
  unfold walk
  rw [← Levels.rounds, ← e]
  rfl

namespace Duo
variable {c} (m : c.Duo)

abbrev A (t) := c.P.red (c.day w).v (cut (m.fst w) t)

abbrev B (t : ℝ) := c.P.red (c.day w).v (cut (m.snd w) (-t))

lemma calA (t) : c.P.Cal (cut (m.fst w) t) := c.cal_route ..

lemma calB (t : ℝ) : c.P.Cal (cut (m.snd w) (-t)) := c.cal_route ..

open Chi (multV pullV)

lemma path :
    Chi.Track (c.P.flow (c.day w).v) c.dose.g (c.walk w)
      (fun i => m.A w (pullV u c.q (c.dose.g i.succ))) := by
  refine c.S.track c.slot d.arena.unram w c.dose.g c.cuts
    (fun _ _ => c.S.tie.split _ (c.S.good _)) _
    (fun _ => c.split_route _ _ _) (fun _ => (m.calA w _).stable) fun i σ => ?_
  rw [fst, src, c.branch_route, cuts, c.cut_dose, m.send]
  rfl

include m in
lemma shrink : (c.day w).lat ≤ c.L w := by
  rw [← c.walk_last, ← c.walk_zero]
  exact (m.path w).shrink _

structure Sampler (t x : ℝ) : Prop where
  weighted : Chi.Weighted (c.day w).lat (m.A w t) (c.R w x)
  lo : c.cash - t * multV u c.q ≤ x
  hi : x ≤ c.cash - t * multV u c.q + scale c.q
  nonneg : 0 ≤ x
  bound : x ≤ 3 * c.cash

set_option maxHeartbeats 4000000 in
lemma sample {t} (ht : t ∈ Set.Icc (-u.P) u.P) :
    ∃ x, m.Sampler w t x := by
  let z := t * multV u c.q - c.cash
  (suffices q0 : Levels.lo (dose c).g ≤ z ∧ z ≤ Levels.hi (dose c).g → ∃ x, Sampler w m t x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @ActDataV.nf u d
      have q2 := @ActDataV.gal u d
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q4 := @congrArg _ Prop _ _ (fun _a => Levels.lo (dose c).g = -(2 * _a)) (@cash_eq qi1 qi2 u d c)
      have q5 := @congrArg _ Prop _ _ (fun _a => _a ≤ z ∧ z ≤ Levels.hi (dose c).g) (Eq.mpr (id q4) (Chi.loV u c.q))
      have q6 := @FS.Dose.hi (ActDataV.script d) qi1 qi2 c.S.toFS d.arena.p (dose c)
      have q7 := @congrArg _ Prop _ _ (fun _a => -(2 * cash c) ≤ z ∧ z ≤ _a) q6
      let q10 : ℝ := Nat.cast u.base.t
      let q11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q10)
      let q12 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q10
      let q14 : ℝ := Nat.cast (Param.r u.base)
      let q15 := Real.log q14
      have q18 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q11) _ (HeckeWeil.Money.payLeaf 0 1 q12)
      have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q18
      have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q12) _ (HeckeWeil.Money.payLeaf 1 1 q11)
      have q21 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q20
      have q27 := fun (q9 : q11 = q12) (q13 : q11 ≤ q15) (q16 : 0 < q12) => have q22 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q19 q21 (HeckeWeil.Money.flipEq _ _ q9) :); have q23 := (HeckeWeil.Money.stepLL _ _ _ q22
        (@HeckeWeil.Money.payLe 1 _ _ _ q11 q15 q21 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q13) :); have q26 := (fun (q17 : q15 ≤ 0) => have q24 := (HeckeWeil.Money.stepTL _ _ _
        (@HeckeWeil.Money.payLt 0 _ _ _ _ q12 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q12 q18) q16) (@HeckeWeil.Money.payLe 1 _ _ _ q15 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15))
        (@HeckeWeil.Money.payZero 1 _) q17) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q23 q24) :) :); (HeckeWeil.Money.refuteLe _ _ q26 :)
      have q28 := HeckeWeil.Money.NormLemma.ticomm q10 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q29 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q30 := HeckeWeil.Money.DB.rpPos _ q10 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q10 q10
        (@HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.rr q10)))
      have q32 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) q31
      have q33 := HeckeWeil.Money.Translate.yes _ _ q32 (Param.r_eq u.base)
      have q34 := HeckeWeil.Money.DB.logPosLe _ _ q30 (HeckeWeil.Money.flipEq _ _ q33)
      have q43 := fun (q35 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q36 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q38 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q35 :);
        have q39 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q36 :); have q42 := (fun (q37 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q40 := (HeckeWeil.Money.stepTL _ _ _ q39
        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q37) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepTT _ _ _ q38 q40) :) :); (HeckeWeil.Money.refuteLe _ _ q42 :)
      have q44 := HeckeWeil.Money.protectCut _ q43 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q46 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q47 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q46
      have q48 := HeckeWeil.Money.NormLemma.tr _ _ _ q47 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q48
      have q50 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q49) (HeckeWeil.Money.NormLemma.rr q10)
      have q51 := HeckeWeil.Money.Translate.yes _ _ q50 (Param.t_big u.base)
      have q52 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q51
      have q53 := HeckeWeil.Money.protectCut _ q27 (HeckeWeil.Money.DB.rpLog _ _ _ q28 q29) q34 (HeckeWeil.Money.DB.mulPP _ _ q44 q52)
      have q54 := HeckeWeil.Money.stepTL _ _ _ q30 (HeckeWeil.Money.flipEq _ _ q33)
      have q55 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
        (@HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _ (HeckeWeil.Money.NormLemma.rr q14) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q14 99))
      have q56 := HeckeWeil.Money.Translate.r_le _ _ _ _ q55 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
      have q57 := HeckeWeil.Money.Translate.yes _ _ q56 (@And.left _ _ (@ParamV.P_bounds u))
      have q58 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q54) q57
      have q59 := HeckeWeil.Money.DB.mulPP _ _ q53 (HeckeWeil.Money.DB.mulPP _ _ q58 (scale_pos c.q))
      let q62 := ParamV.P u ^ 2
      let q63 := scale c.q
      let q64 := q62 * q63
      let q65 := q15 * q64
      let q66 := HeckeWeil.Money.NormLemma.qp 199 0 * q65
      let q67 := ParamV.P u * q63
      let q68 := q15 * q67
      let q69 := t * q68
      let q70 := HeckeWeil.Money.NormLemma.qp 99 0 * q69
      let q71 := -q70
      let q72 := HeckeWeil.Money.scale 2 q71
      let q74 := Real.log q70
      let q75 := Real.log q69
      let q77 := Real.log q68
      let q80 := Real.log q64
      let q81 := Real.log q62
      let q82 := Real.log q63
      let q85 := Real.log q67
      let q86 := Real.log (ParamV.P u)
      let q94 := HeckeWeil.Money.scale 1 q82
      let q95 := HeckeWeil.Money.scale 1 q85 + q94
      let q96 := HeckeWeil.Money.scale 1 q77
      let q97 := HeckeWeil.Money.scale 1 q75
      let q98 := q96 + (q97 + HeckeWeil.Money.scale 1 (Real.log t))
      let q99 := q95 + q98
      have q100 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 2 q86)
      let q101 := Real.log q15
      let q102 := HeckeWeil.Money.scale 1 q101
      let q103 := HeckeWeil.Money.scale 1 (Real.log 1) + q102
      have q104 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q100)
      let q105 := HeckeWeil.Money.scale 1 q74
      let q106 := q105 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q107 := HeckeWeil.Money.scale 1 q81
      let q108 := HeckeWeil.Money.scale 1 (Real.log q65)
      let q109 := HeckeWeil.Money.scale 1 q80 + q108
      let q110 := q107 + q109
      let q111 := HeckeWeil.Money.scale 1 (Real.log q66)
      let q112 := q111 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      let q113 := q112 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q114 := q106 + q110 + q113
      let q115 := HeckeWeil.Money.scale 0 q86
      let q116 := q115 + HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q117 := q116 + q103 + q99
      have q118 := HeckeWeil.Money.payScale 1 2 (q117 + q114) (HeckeWeil.Money.scale 2 q86 + HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q103 + q99 + q114) q86 (HeckeWeil.Money.payLeft _ _ _ q114 _ q104)
      have q119 := HeckeWeil.Money.payLeft _ _ _ q113 _ (@HeckeWeil.Money.payRight 1 q110 _ q106 q81 (@HeckeWeil.Money.payLeft 1 q107 _ q109 q81 (@HeckeWeil.Money.payLeaf 1 1 q81)))
      let q121 := HeckeWeil.Money.scale 2 q81 + q109
      let q122 := q106 + q121
      have q123 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q124 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q123
      have q125 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q124)
      have q126 := HeckeWeil.Money.payScale 1 1 (q117 + (q122 + (q112 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log
        (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q117 + (q122 + (q112 + (HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q117 _ q125)
      have q127 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
      have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q127
      have q129 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q128
      have q130 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q129)
      have q131 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q126 (HeckeWeil.Money.payRight _ _ _ q117 _ q130)
      have q132 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      have q133 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q111 _ q132)
      have q134 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payRight _ _ _ q122 _ q133)
      have q136 := HeckeWeil.Money.payLeaf 0 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q137 := HeckeWeil.Money.scale 0 (Real.log 1) + q102
      have q138 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q136)
      let q139 := q111 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      let q140 := q122 + (q139 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))))
      have q141 := HeckeWeil.Money.payLeft _ _ _ q140 _ (HeckeWeil.Money.payLeft _ _ _ q99 _ q138)
      let q142 := q115 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q137 + q99
      have q143 := HeckeWeil.Money.payScale 1 3 (q142 + q140) (q116 + q137 + q99 + q140) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q141
      have q144 := HeckeWeil.Money.payLeft _ _ _ q102 _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
      have q145 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payRight _ _ _ q116 _ q144)
      have q146 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q143 (HeckeWeil.Money.payLeft _ _ _ q140 _ q145)
      have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q128
      have q148 := HeckeWeil.Money.payRight _ _ _ q122 _ (HeckeWeil.Money.payRight _ _ _ q139 _ q147)
      let q151 := q139 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      have q152 := HeckeWeil.Money.payLeft _ _ _ q151 _ (@HeckeWeil.Money.payLeft 1 _ q106 q121 _ (@HeckeWeil.Money.payRight 1 _ _ q105 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
      let q153 := q105 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q154 := q153 + q121
      have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q123
      have q156 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q139 _ q155)
      let q157 := q139 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q158 := q154 + q157
      let q159 := q142 + q158
      have q160 := HeckeWeil.Money.payScale 1 1 (q142 + (q154 + q151)) q159 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q142 _ q156)
      have q161 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q161
      have q163 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q162
      have q164 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payRight _ _ _ q139 _ q163)
      have q165 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q160 (HeckeWeil.Money.payRight _ _ _ q142 _ q164)
      have q167 := HeckeWeil.Money.payLeaf 0 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q168 := HeckeWeil.Money.payLeft _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q115 _ q167)
      have q169 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q99 _ q168)
      let q170 := q115 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q171 := HeckeWeil.Money.payScale 1 2 q159 (q170 + q137 + q99 + q158) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q169
      have q172 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q171 (@HeckeWeil.Money.payLeft 1 _ _ q158 _ (@HeckeWeil.Money.payLeft 1 _ _ q99 _ (@HeckeWeil.Money.payRight 1 q137 q103 q170 _ q144)))
      have q174 := HeckeWeil.Money.payRight _ _ _ (q170 + q103) _ (@HeckeWeil.Money.payLeft 1 _ q95 q98 q85 (@HeckeWeil.Money.payLeft 1 _ _ q94 q85 (@HeckeWeil.Money.payLeaf 0 1 q85)))
      let q175 := HeckeWeil.Money.scale 0 q85 + q94
      let q176 := q175 + q98
      have q177 := HeckeWeil.Money.payLeft _ _ _ q176 _ (@HeckeWeil.Money.payLeft 1 q170 _ q103 q86 (@HeckeWeil.Money.payLeft 1 q115 _ _ q86 (@HeckeWeil.Money.payLeaf 0 1 q86)))
      let q178 := HeckeWeil.Money.scale 1 q86
      let q179 := q178 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      let q180 := q179 + q103
      have q181 := HeckeWeil.Money.payRight _ _ _ q180 _ (@HeckeWeil.Money.payLeft 1 q175 _ q98 q82 (@HeckeWeil.Money.payRight 1 q94 _ _ q82 (@HeckeWeil.Money.payLeaf 1 1 q82)))
      have q182 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q177) (HeckeWeil.Money.payLeft _ _ _ q158 _ q181)
      have q184 := HeckeWeil.Money.payLeft _ _ _ q109 _ (HeckeWeil.Money.payLeaf 1 1 q81)
      have q185 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q153 _ q184)
      let q186 := q180 + q176
      have q187 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q186 _ q185) (HeckeWeil.Money.payLeft _ _ _ q158 _ q181)
      have q188 := HeckeWeil.Money.payRight _ _ _ q153 _ (@HeckeWeil.Money.payRight 1 q109 _ q107 q80 (@HeckeWeil.Money.payLeft 1 _ _ q108 q80 (@HeckeWeil.Money.payLeaf 1 1 q80)))
      have q189 := HeckeWeil.Money.payRight _ _ _ q186 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q188)
      have q192 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q75)
      have q193 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q96 _ q192)
      let q194 := q107 + (HeckeWeil.Money.scale 2 q80 + q108)
      let q195 := q153 + q194 + q157
      have q196 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q193)
      have q197 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q75) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
      have q198 := HeckeWeil.Money.payRight _ _ _ q175 _ (HeckeWeil.Money.payRight _ _ _ q96 _ q197)
      have q199 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q198)
      have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q75 + HeckeWeil.Money.scale 2 (Real.log t)) _ (HeckeWeil.Money.payLeaf 1 1 q77)
      have q201 := HeckeWeil.Money.payRight _ _ _ q180 _ (HeckeWeil.Money.payRight _ _ _ q175 _ q200)
      have q202 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q199 (HeckeWeil.Money.payLeft _ _ _ q195 _ q201)
      let q204 := q96 + (HeckeWeil.Money.scale 0 q75 + HeckeWeil.Money.scale 2 (Real.log t))
      have q205 := HeckeWeil.Money.payLeft _ _ _ (q175 + q204) _ (@HeckeWeil.Money.payRight 1 q103 _ q179 q101 (@HeckeWeil.Money.payRight 1 q102 _ _ q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
      have q206 := HeckeWeil.Money.payLeft _ _ _ q204 _ (@HeckeWeil.Money.payLeft 1 _ _ q94 q85 (@HeckeWeil.Money.payLeaf 0 1 q85))
      let q207 := q179 + (HeckeWeil.Money.scale 1 (Real.log 1) + HeckeWeil.Money.scale 2 q101)
      have q208 := HeckeWeil.Money.payLeft _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q207 _ q206)
      have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q195 _ q205) q208
      have q211 := HeckeWeil.Money.payLeft _ _ _ q157 _ (@HeckeWeil.Money.payLeft 1 _ q153 q194 q74 (@HeckeWeil.Money.payLeft 1 _ q105 _ q74 (@HeckeWeil.Money.payLeaf 0 1 q74)))
      let q212 := q207 + (q95 + q204)
      have q213 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q214 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q74) _ q213
      have q215 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payLeft _ _ _ q194 _ q214)
      have q216 := HeckeWeil.Money.payRight _ _ _ q207 _ (@HeckeWeil.Money.payRight 1 q204 _ q95 q75 (@HeckeWeil.Money.payRight 1 _ _ q96 q75 (@HeckeWeil.Money.payLeft 1 _ q97 _ q75 (HeckeWeil.Money.payLeaf 0 1 q75))))
      let q217 := HeckeWeil.Money.scale 0 q74 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q218 := HeckeWeil.Money.payLeft _ _ _ (q217 + q194 + q157) _ q216
      have q219 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q212 _ q215) q218
      let q222 := q95 + (q96 + (q97 + HeckeWeil.Money.scale 2 (Real.log t)))
      have q223 := HeckeWeil.Money.payLeft _ _ _ q222 _ (@HeckeWeil.Money.payRight 1 q103 _ q179 q101 (@HeckeWeil.Money.payRight 1 q102 _ _ q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
      let q224 := q217 + q110
      have q225 := HeckeWeil.Money.payLeft _ _ _ (q224 + q157) _ q223
      have q226 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payRight 1 q109 _ q107 q80 (@HeckeWeil.Money.payLeft 1 _ _ q108 q80 (@HeckeWeil.Money.payLeaf 1 1 q80)))
      have q227 := HeckeWeil.Money.payRight _ _ _ (q207 + q222) _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q226)
      have q228 := HeckeWeil.Money.payRight _ _ _ q217 _ (@HeckeWeil.Money.payRight 1 q109 _ q107 _ (@HeckeWeil.Money.payRight 1 q108 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      let q229 := q180 + q222
      have q230 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q157 _ q228)
      have q236 := fun (q231 : 0 < q68) (q232 : 0 ≤ q67) => have q235 := (fun (q233 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q233 q232) q231 :); (HeckeWeil.Money.refuteLe _ _ q235 :)
      have q240 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q229 _ (@HeckeWeil.Money.payRight 1 q113 q157 q224 _ (@HeckeWeil.Money.payLeft 1 q112 q139 _ _ (HeckeWeil.Money.payRight _ _ _ q111 _ q132)))) q230
      have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q66))
      have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q241
      have q243 := HeckeWeil.Money.payRight _ _ _ q229 _ (HeckeWeil.Money.payRight _ _ _ q224 _ q242)
      have q247 := HeckeWeil.Money.payLeft _ _ _ q222 _ (@HeckeWeil.Money.payLeft 1 q179 _ q103 _ (@HeckeWeil.Money.payRight 1 _ _ q178 _ (@HeckeWeil.Money.payLeaf 2 1 _)))
      let q248 := q224 + q113
      let q249 := q178 + HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q103
      let q250 := q249 + q222
      have q251 := HeckeWeil.Money.payScale 1 1 (q229 + q248) (q250 + q248) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q248 _ q247)
      have q252 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q74)
      have q253 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q110 _ q252)
      have q254 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 (HeckeWeil.Money.payRight _ _ _ q250 _ q253)
      have q256 := HeckeWeil.Money.payRight _ _ _ q249 _ (@HeckeWeil.Money.payRight 1 q98 _ q95 _ (@HeckeWeil.Money.payRight 1 _ _ q96 _ (@HeckeWeil.Money.payRight 1 _ _ q97 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t)))))
      have q257 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1 1 q86)
      have q258 := HeckeWeil.Money.payLeft _ _ _ q99 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q257)
      have q264 := fun (q259 : q69 < 0) (q260 : 0 ≤ q68) => have q263 := (fun (q261 : 0 ≤ t) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q261 q260) q259 :); (HeckeWeil.Money.refuteLe _ _ q263 :)
      have q271 := fun (q60 : -t ≤ ParamV.P u) (q61 : q66 < q72) (q73 : q74 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q75) (q76 : q75 = Real.log t + q77) (q78 : q69 < 0) (q79 : q80 = q81 + q82) (q83 : 0 < q64) (q84 : q85 = q86 + q82)
        (q87 : 0 ≤ q67) (q88 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q89 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q90 : Real.log (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
        (q91 : Real.log (HeckeWeil.Money.NormLemma.qp 199 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) (q92 : q81 = HeckeWeil.Money.scale 2 q86) =>
        have q120 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q118 (HeckeWeil.Money.payRight _ _ _ q117 _ q119) (HeckeWeil.Money.flipEq _ _ q92) :); have q135 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q131 q134 (@HeckeWeil.Money.flipEq _ _ q91) :);
        have q149 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q146 (HeckeWeil.Money.payRight _ _ _ q142 _ q148) (@HeckeWeil.Money.flipEq _ _ q90) :); have q150 := (HeckeWeil.Money.stepLL _ _ _ q120 (HeckeWeil.Money.stepLL _ _ _ q135 q149) :);
        have q166 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q142 _ q152) q165 (@HeckeWeil.Money.weakenEq _ _ q89) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q142 _ q164) q172 (@HeckeWeil.Money.weakenEq _ _ q88) :); have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q174) q182 (@HeckeWeil.Money.weakenEq q85 _ q84) :);
        have q190 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q187 q189 (@HeckeWeil.Money.flipEq q80 _ q79) :); have q191 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q166 q173) (HeckeWeil.Money.stepLL _ _ _ q183 q190) :);
        have q203 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q202 (@HeckeWeil.Money.weakenEq q75 _ q76) :); have q220 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q212 _ q211) q219
        (@HeckeWeil.Money.weakenEq q74 _ q73) :); have q270 := (fun (q93 : 0 < q68) => have q210 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q195 _ q201) q209 (@HeckeWeil.Money.weakenEq q77 _
        (@HeckeWeil.Money.DB.mulLogP q15 q67 q93)) :); have q221 := (HeckeWeil.Money.stepLL _ _ _ q203 (HeckeWeil.Money.stepLL _ _ _ q210 q220) :); have q237 := (HeckeWeil.Money.DB.mulPP _ _
        (HeckeWeil.Money.protectCut _ q236 q93 q87) q83 :); have q238 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q237) :); have q239 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q225 q227) q230 q238 :); have q244 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 199 0 q65) q237 :); have q245 := (HeckeWeil.Money.flipEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q244) :); have q246 := (HeckeWeil.Money.stepLL _ _ _ q239 (HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q243 q245) :); have q255 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q243 q254
        (@HeckeWeil.Money.Bridge.cmpLt _ q66 _ (@HeckeWeil.Money.Bridge.right q66) _ q72 _ (@HeckeWeil.Money.Bridge.dyadic _ q71 q74 (@HeckeWeil.Money.Bridge.left q70) 1) q244 q61) :); have q265 := (HeckeWeil.Money.protectCut _ q264 q78
        (HeckeWeil.Money.relax _ _ q93) :); have q266 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.left t) _ _ _ (HeckeWeil.Money.Bridge.right (ParamV.P u)) q265 q60 :); have q267 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payLeft _ _ _ q114 _ q256) (HeckeWeil.Money.payLeft _ _ _ q114 _ q258) q266 :); have q268 := (HeckeWeil.Money.stepLT _ _ _ q246 (HeckeWeil.Money.stepTL _ _ _ q255 q267) :); have q269 := (HeckeWeil.Money.stepLT _ _ _
        (HeckeWeil.Money.stepLL _ _ _ q150 q191) (HeckeWeil.Money.stepLT _ _ _ q221 q268) :); (HeckeWeil.Money.crash _ q269 :) :); (HeckeWeil.Money.refuteLt _ _ q270 :)
      have q275 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 t + HeckeWeil.Money.scale 1 (-ParamV.P u)) _ (HeckeWeil.Money.payLeaf 1 1 (ParamV.P u))
      have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ (HeckeWeil.Money.payLeaf 1 1 (-ParamV.P u))
      have q277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (ParamV.P u)) _ q276
      have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (-ParamV.P u)) _ (HeckeWeil.Money.payLeaf 1 1 t)
      have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (ParamV.P u)) _ q280
      have q285 := fun (q272 : -ParamV.P u = -ParamV.P u) (q273 : -ParamV.P u ≤ t) => have q278 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q275) q277 (HeckeWeil.Money.flipEq _ _ q272) :);
        have q279 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q277 (@HeckeWeil.Money.payRight 1 _ _ _ t (@HeckeWeil.Money.payLeft 1 _ _ _ t (@HeckeWeil.Money.payLeaf 1 1 t))) q273 :); have q284 := (fun (q274 : ParamV.P u < -t) =>
        have q282 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (HeckeWeil.Money.payLeaf 1 1 (ParamV.P u))) (HeckeWeil.Money.payNeg _ _ _ _ q281) q274 :); have q283 := (HeckeWeil.Money.stepLT _ _ _ q278
        (HeckeWeil.Money.stepLT _ _ _ q279 q282) :); (HeckeWeil.Money.crash _ q283 :) :); (HeckeWeil.Money.refuteLt _ _ q284 :)
      have q286 := HeckeWeil.Money.protectCut _ q285 (HeckeWeil.Money.NormLemma.rr (-ParamV.P u)) (And.left ht)
      let q288 := HeckeWeil.Money.NormLemma.qp 99 0 * q65
      let q289 := HeckeWeil.Money.scale 1 q288
      let q290 := HeckeWeil.Money.scale 100 q65
      let q292 := -q288
      let q294 := q70 + q292
      let q296 := HeckeWeil.Money.scale 1 q66
      let q297 := HeckeWeil.Money.scale 200 q65
      let q299 := -q66
      let q302 := HeckeWeil.Money.scale 2 q299
      let q303 := HeckeWeil.Money.scale 2 q292
      let q304 := q303 + HeckeWeil.Money.scale 2 q294
      let q305 := q302 + HeckeWeil.Money.scale 2 q70 + q304
      let q306 := HeckeWeil.Money.scale 2 q66
      have q307 := HeckeWeil.Money.payLeft _ _ _ q306 _ (HeckeWeil.Money.payLeaf 0 2 q288)
      have q308 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q307)
      let q309 := HeckeWeil.Money.scale 0 q288 + q306
      let q310 := q297 + q309 + q305
      let q311 := HeckeWeil.Money.scale 2 q288
      let q312 := q311 + q306
      let q313 := q297 + q312
      have q314 := HeckeWeil.Money.payScale 2 1 q310 (q313 + q305) q288 q308
      let q315 := HeckeWeil.Money.scale 400 q65
      have q316 := HeckeWeil.Money.payScale 2 100 q310 (q315 + q309 + q305) q65 (@HeckeWeil.Money.payLeft 200 _ _ q305 q65 (@HeckeWeil.Money.payLeft 200 q297 _ q309 q65 (@HeckeWeil.Money.payLeaf 200 200 q65)))
      let q318 := q315 + q312
      have q319 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q294) _ (HeckeWeil.Money.payLeaf 2 2 q292)
      have q320 := HeckeWeil.Money.payRight _ _ _ (q302 + HeckeWeil.Money.scale 2 q70) _ q319
      have q322 := HeckeWeil.Money.payRight _ _ _ q318 _ (@HeckeWeil.Money.payLeft 2 _ _ q304 q70 (@HeckeWeil.Money.payRight 2 _ _ q302 q70 (@HeckeWeil.Money.payLeaf 0 2 q70)))
      have q323 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q322 (HeckeWeil.Money.payRight _ _ _ q318 _ q320)
      let q324 := HeckeWeil.Money.scale 0 q70
      let q325 := q302 + q324
      have q326 := HeckeWeil.Money.payRight _ _ _ q325 _ (@HeckeWeil.Money.payRight 2 _ _ q303 q294 (@HeckeWeil.Money.payLeaf 2 2 q294))
      let q329 := q303 + HeckeWeil.Money.scale 4 q294
      let q330 := q325 + q329
      let q331 := q313 + q330
      have q332 := HeckeWeil.Money.payScale 1 200 q331 (q318 + q330) q65 (@HeckeWeil.Money.payLeft 200 q313 q318 _ q65 (@HeckeWeil.Money.payLeft 200 q297 q315 q312 q65 (@HeckeWeil.Money.payLeaf 200 200 q65)))
      have q333 := HeckeWeil.Money.payLeft _ _ _ q330 _ (@HeckeWeil.Money.payRight 1 q312 _ q297 q66 (@HeckeWeil.Money.payRight 1 q306 _ q311 q66 (@HeckeWeil.Money.payLeaf 2 1 q66)))
      let q334 := q297 + (q311 + HeckeWeil.Money.scale 3 q66)
      have q335 := HeckeWeil.Money.payScale 1 1 q331 (q334 + q330) q66 q333
      have q337 := HeckeWeil.Money.payRight _ _ _ q334 _ (@HeckeWeil.Money.payLeft 2 _ q325 q329 q299 (@HeckeWeil.Money.payLeft 2 _ q302 q324 q299 (@HeckeWeil.Money.payLeaf 0 2 q299)))
      have q338 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q299 + q324 + q329) _ (@HeckeWeil.Money.payRight 2 _ _ q297 q66 (@HeckeWeil.Money.payRight 2 q296 _ q311 q66 (@HeckeWeil.Money.payLeaf 1 2 q66)))
      let q340 := q297 + (q311 + q296)
      have q341 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q299 + q324) _ (@HeckeWeil.Money.payRight 2 _ _ q303 q294 (@HeckeWeil.Money.payLeaf 2 2 q294))
      have q342 := HeckeWeil.Money.payRight _ _ _ q340 _ (@HeckeWeil.Money.payLeft 2 _ q325 q304 q299 (@HeckeWeil.Money.payLeft 2 _ q302 q324 q299 (@HeckeWeil.Money.payLeaf 0 2 q299)))
      have q344 := HeckeWeil.Money.payRight _ _ _ q340 _ (@HeckeWeil.Money.payLeft 2 q325 _ q304 q70 (@HeckeWeil.Money.payRight 2 q324 _ q302 q70 (@HeckeWeil.Money.payLeaf 0 2 q70)))
      have q345 := HeckeWeil.Money.payScale 1 2 (q340 + q305) (q340 + (q325 + q304)) q71 (HeckeWeil.Money.payNeg _ _ _ _ q344)
      have q346 := HeckeWeil.Money.payLeft _ _ _ q305 _ (@HeckeWeil.Money.payRight 1 _ q312 q297 q66 (@HeckeWeil.Money.payRight 1 q296 q306 q311 q66 (@HeckeWeil.Money.payLeaf 1 1 q66)))
      have q351 := fun (q287 : q289 = q290) (q291 : q292 = q292) (q293 : q294 = q294) (q295 : q296 = q297) (q298 : q299 = q299) (q300 : q294 < q299) => have q317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q316
        (HeckeWeil.Money.weakenEq _ _ q287) :); have q321 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q288 (@HeckeWeil.Money.payLeft 2 _ _ q305 q288 (@HeckeWeil.Money.payRight 2 q309 q312 q315 q288 q307)))
        (HeckeWeil.Money.payRight _ _ _ q318 _ q320) (HeckeWeil.Money.flipEq _ _ q291) :); have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q323 (HeckeWeil.Money.payRight _ _ _ q318 _ q326) (HeckeWeil.Money.flipEq _ _ q293) :);
        have q328 := (HeckeWeil.Money.stepLL _ _ _ q317 (HeckeWeil.Money.stepLL _ _ _ q321 q327) :); have q336 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q332 q335 (HeckeWeil.Money.flipEq _ _ q295) :);
        have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q337 (HeckeWeil.Money.payNeg _ _ _ _ q338) (HeckeWeil.Money.weakenEq _ _ q298) :); have q343 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q340 _ q341) q342 q300 :); have q350 := (fun (q301 : q72 ≤ q66) => have q347 := (HeckeWeil.Money.stepTL _ _ _ q343 (HeckeWeil.Money.payLe _ _ _ _ _ _ q345 q346 q301) :);
        have q348 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q336 q339) q347 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q328 q348) :) :); (HeckeWeil.Money.refuteLe _ _ q350 :)
      have q352 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1)
      have q353 := HeckeWeil.Money.NormLemma.tr _ _ _ q352 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1)
      have q354 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2) q353
      have q355 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q63) q354
      have q356 := HeckeWeil.Money.NormLemma.tr _ _ _ q355 (HeckeWeil.Money.NormLemma.ticomm q63 q62)
      have q357 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q356 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q15 _))
      have q358 := HeckeWeil.Money.NormLemma.tr _ _ _ q357 (@HeckeWeil.Money.NormLemma.tr _ _ q288 (@HeckeWeil.Money.NormLemma.ticomm q64 _) (@HeckeWeil.Money.NormLemma.tiass _ q15 q64))
      have q359 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q358
      have q360 := HeckeWeil.Money.NormLemma.tr _ _ _ q359 (@HeckeWeil.Money.NormLemma.tr _ _ q66 (@HeckeWeil.Money.NormLemma.tiass' _ _ q65) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q65 q65
        (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl) (@HeckeWeil.Money.NormLemma.rr q65)))
      have q361 := HeckeWeil.Money.Translate.rsub (t * multV u c.q) (cash c)
      have q362 := HeckeWeil.Money.NormLemma.ticomm q63 (ParamV.P u)
      have q363 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q362 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ _ (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.qp_nat 99))
        (@HeckeWeil.Money.NormLemma.ticomm q15 _))
      have q364 := HeckeWeil.Money.NormLemma.tr _ _ _ q363 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q67 _) (@HeckeWeil.Money.NormLemma.tiass _ q15 q67))
      have q365 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q364
      have q366 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (@HeckeWeil.Money.NormLemma.tr _ _ q70 (@HeckeWeil.Money.NormLemma.tiass _ q68 t) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q69
        (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q68 t)))
      have q367 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q365 q366) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q358)
      let q368 := t * (q63 * ParamV.P u * (q15 * 100)) + -(q63 * ParamV.P u ^ 2 * (q15 * 100))
      have q369 := HeckeWeil.Money.Translate.r_le (-(2 * cash c)) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q360) (HeckeWeil.Money.NormLemma.tr _ q368 _ q361 q367)
      have q372 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 q58) (scale_pos c.q)
      have q373 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 199 0 q65) (HeckeWeil.Money.DB.mulPP _ _ q53 q372)
      have q387 := fun (q374 : q289 = q290) (q375 : q292 = q292) (q376 : q294 = q294) (q377 : q296 = q297) (q378 : q299 = q299) (q379 : q294 < q299) => have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q288
        (@HeckeWeil.Money.payLeft 2 _ q318 q305 q288 (@HeckeWeil.Money.payRight 2 q309 q312 q315 q288 q307))) (HeckeWeil.Money.payRight _ _ _ q318 _ q320) (HeckeWeil.Money.flipEq _ _ q375) :); have q382 := (HeckeWeil.Money.stepLL _ _ _ q381
        (@HeckeWeil.Money.payLe 2 _ _ _ q294 q294 q323 (HeckeWeil.Money.payRight _ _ _ q318 _ q326) (@HeckeWeil.Money.flipEq q294 q294 q376)) :); have q383 := (HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 2 _ q310 _ q289 q290 q314 q316 (@HeckeWeil.Money.weakenEq q289 q290 q374)) q382 :); have q386 := (fun (q380 : q72 < q66) => have q384 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 1 _ q331 _ q297 q296 q332 q335 (@HeckeWeil.Money.flipEq q296 q297 q377)) (@HeckeWeil.Money.payLe 2 _ _ _ q299 q299 q337 (HeckeWeil.Money.payNeg _ _ _ _ q338) (@HeckeWeil.Money.weakenEq q299 q299 q378)))
        (@HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 1 _ _ _ q294 q299 (HeckeWeil.Money.payRight _ _ _ q340 _ q341) q342 q379) (@HeckeWeil.Money.payLt 0 _ _ _ q72 q66 q345 q346 q380)) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepLT _ _ _ q383 q384) :) :); (HeckeWeil.Money.refuteLt _ _ q386 :)
      have q394 := fun (q390 : q70 < 0) => have q393 := (fun (q391 : 0 ≤ q69) => have q392 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q69) q391 :); (HeckeWeil.Money.absurdLe _ _ q392 q390 :) :);
        (HeckeWeil.Money.refuteLe _ _ q393 :)
      have q396 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q58 (scale_pos c.q))
      have q397 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q14 50) q57
      have q398 := HeckeWeil.Money.DB.mulNN _ _ q397 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
      have q400 := fun (q8 : ¬-(2 * cash c) ≤ z) => have q370 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q369 q8) :); have q371 := (HeckeWeil.Money.protectCut _ q351 (HeckeWeil.Money.DB.mulScale 99 0 q65)
        (HeckeWeil.Money.NormLemma.rr q292) (HeckeWeil.Money.NormLemma.rr q294) (HeckeWeil.Money.DB.mulScale 199 0 q65) (HeckeWeil.Money.NormLemma.rr q299) q370 :); have q388 := (HeckeWeil.Money.protectCut _ q387
        (HeckeWeil.Money.DB.mulScale 99 0 q65) (HeckeWeil.Money.NormLemma.rr q292) (HeckeWeil.Money.NormLemma.rr q294) (HeckeWeil.Money.DB.mulScale 199 0 q65) (HeckeWeil.Money.NormLemma.rr q299) q370 :);
        have q389 := (HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q66) _ q72 _ (@HeckeWeil.Money.Bridge.dyadic _ q71 q74 (@HeckeWeil.Money.Bridge.left q70) 1) q373 q388 :); have q395 := (HeckeWeil.Money.DB.mulLogM _ _
        (HeckeWeil.Money.protectCut _ q394 q389) :); have q399 := (HeckeWeil.Money.protectCut _ q271 q286 q371 (HeckeWeil.Money.DB.mulLogM _ _ q389) q395 (HeckeWeil.Money.protectCut _ q394 q389)
        (HeckeWeil.Money.DB.mulLogP _ _ q372) q372 q396 q398 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl)
        (HeckeWeil.Money.LogConst.splitLog 199 24 1 7 rfl) (HeckeWeil.Money.DB.powLog (ParamV.P u) 2) :); (HeckeWeil.Money.badPair _ _ q59 q399 :)
      let q402 := q63 * t
      let q403 := HeckeWeil.Money.scale 1 (Real.log q402)
      let q404 := q102 + q403
      let q405 := q115 + q404
      let q406 := ParamV.P u * q402
      let q407 := Real.log q406
      let q408 := HeckeWeil.Money.scale 1 q407
      let q409 := q94 + (HeckeWeil.Money.scale 1 (Real.log t) + q408)
      let q410 := q405 + q409
      let q411 := q15 * q406
      let q412 := Real.log q411
      let q413 := HeckeWeil.Money.scale 1 q412
      let q414 := HeckeWeil.Money.NormLemma.qp 99 0 * q411
      let q415 := Real.log q414
      let q416 := HeckeWeil.Money.scale 1 q415 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q417 := q413 + q416
      let q418 := q15 * q63
      let q419 := HeckeWeil.Money.scale 1 (Real.log q418)
      let q420 := q107 + q419
      let q421 := q62 * q418
      let q422 := HeckeWeil.Money.scale 1 (Real.log q421)
      let q423 := HeckeWeil.Money.NormLemma.qp 99 0 * q421
      let q424 := Real.log q423
      let q425 := q422 + HeckeWeil.Money.scale 1 q424
      let q426 := q420 + q425
      let q427 := q417 + q426
      let q428 := HeckeWeil.Money.scale 2 q86 + q404 + q409
      have q429 := HeckeWeil.Money.payScale 1 2 (q410 + q427) (q428 + q427) q86 (@HeckeWeil.Money.payLeft 2 _ _ _ q86 (@HeckeWeil.Money.payLeft 2 _ _ _ q86 (@HeckeWeil.Money.payLeft 2 q115 _ _ q86 (HeckeWeil.Money.payLeaf 0 2 q86))))
      have q430 := HeckeWeil.Money.payRight _ _ _ q410 _ (@HeckeWeil.Money.payRight 1 q426 _ q417 q81 (@HeckeWeil.Money.payLeft 1 q420 _ q425 q81 (@HeckeWeil.Money.payLeft 1 q107 _ q419 q81 (HeckeWeil.Money.payLeaf 1 1 q81))))
      have q431 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog (ParamV.P u) 2)
      have q432 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q407)
      have q433 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q94 _ q432)
      let q434 := HeckeWeil.Money.scale 2 q81 + q419 + q425
      let q435 := q417 + q434
      have q436 := HeckeWeil.Money.payLeft _ _ _ q404 _ (HeckeWeil.Money.payLeaf 0 1 q86)
      let q437 := HeckeWeil.Money.scale 0 q407
      have q438 := HeckeWeil.Money.payLeft _ _ _ (q94 + (HeckeWeil.Money.scale 1 (Real.log t) + q437)) _ q436
      have q439 := HeckeWeil.Money.payLeft _ _ _ (q94 + (HeckeWeil.Money.scale 1 (Real.log t) + q437)) _ (@HeckeWeil.Money.payRight 1 q404 _ q178 _ (@HeckeWeil.Money.payRight 1 q403 _ q102 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      have q440 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q438) (HeckeWeil.Money.payLeft _ _ _ q435 _ q439)
      let q442 := -q423
      let q443 := q414 + q442
      let q444 := HeckeWeil.Money.scale 1 q423
      let q445 := HeckeWeil.Money.scale 100 q421
      let q446 := HeckeWeil.Money.scale 1 q414
      let q447 := HeckeWeil.Money.scale 100 q411
      have q459 := fun (q441 : q406 ≤ 0 → 0 < q63 → 0 < q443 → q443 = q443 → q442 = q442 → q444 = q445 → 0 ≤ q62 → q446 = q447 → q418 < 0) (q448 : 0 ≤ q418) (q449 : 0 < q63) (q450 : 0 < q443) (q451 : q443 = q443) (q452 : q442 = q442)
        (q453 : q444 = q445) (q454 : 0 ≤ q62) (q455 : q446 = q447) => have q458 := (fun (q456 : q406 ≤ 0) => HeckeWeil.Money.badPair _ _ (q441 q456 q449 q450 q451 q452 q453 q454 q455) q448 :); (HeckeWeil.Money.refuteLe _ _ q458 :)
      let q469 := HeckeWeil.Money.scale 1 q442 + HeckeWeil.Money.scale 1 q443
      let q470 := q444 + q469
      have q471 := HeckeWeil.Money.payLeft _ _ _ q470 _ (@HeckeWeil.Money.payRight 1 _ _ q447 q414 (@HeckeWeil.Money.payLeft 1 _ q446 q445 q414 (@HeckeWeil.Money.payLeaf 0 1 q414)))
      let q472 := HeckeWeil.Money.scale 0 q414
      let q473 := q472 + q445
      let q474 := q447 + q473 + q470
      have q475 := HeckeWeil.Money.payScale 1 1 q474 (q447 + (q446 + q445) + q470) q414 q471
      let q476 := HeckeWeil.Money.scale 200 q411
      let q477 := q476 + q473 + q470
      have q478 := HeckeWeil.Money.payScale 1 100 q474 q477 q411 (@HeckeWeil.Money.payLeft 100 _ _ q470 q411 (@HeckeWeil.Money.payLeft 100 q447 _ q473 q411 (@HeckeWeil.Money.payLeaf 100 100 q411)))
      have q480 := HeckeWeil.Money.payLeft _ _ _ q470 _ (@HeckeWeil.Money.payRight 100 _ q473 q476 q421 (@HeckeWeil.Money.payRight 100 _ q445 q472 q421 (@HeckeWeil.Money.payLeaf 0 100 q421)))
      let q481 := HeckeWeil.Money.scale 0 q421
      let q482 := q476 + (q472 + q481)
      let q483 := q482 + q470
      have q484 := HeckeWeil.Money.payScale 1 100 q483 q477 q421 q480
      have q485 := HeckeWeil.Money.payScale 1 1 q483 (q482 + (HeckeWeil.Money.scale 2 q423 + q469)) q423 (@HeckeWeil.Money.payRight 1 q470 _ q482 q423 (@HeckeWeil.Money.payLeft 1 q444 _ q469 q423 (@HeckeWeil.Money.payLeaf 1 1 q423)))
      have q487 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q443) _ (HeckeWeil.Money.payLeaf 0 1 q442)
      have q488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q423) _ q487
      have q489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 1 q443) _ (HeckeWeil.Money.payLeaf 1 1 q423)
      have q490 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q482 _ q489)
      have q493 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q442) _ (HeckeWeil.Money.payLeaf 0 1 q443)
      have q494 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payRight _ _ _ q444 _ q493)
      have q495 := HeckeWeil.Money.payLeft _ _ _ (q444 + (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 0 q443)) _ (@HeckeWeil.Money.payRight 1 _ _ q476 q414 (@HeckeWeil.Money.payLeft 1 q472 q446 q481 q414
        (@HeckeWeil.Money.payLeaf 0 1 q414)))
      have q496 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q495 (@HeckeWeil.Money.payRight 1 _ _ _ q442 (@HeckeWeil.Money.payRight 1 _ _ q444 q442 (@HeckeWeil.Money.payLeft 1 _ _ _ q442 (HeckeWeil.Money.payLeaf 0 1 q442))))
      let q498 := q476 + (q446 + q481)
      have q499 := HeckeWeil.Money.payZero 1 (q498 + (q444 + (HeckeWeil.Money.scale 1 q442 + HeckeWeil.Money.scale 0 q443)))
      have q500 := HeckeWeil.Money.payRight _ _ _ q498 _ (@HeckeWeil.Money.payRight 1 _ q469 q444 q443 (@HeckeWeil.Money.payRight 1 _ _ _ q443 (HeckeWeil.Money.payLeaf 0 1 q443)))
      have q502 := HeckeWeil.Money.payLeft _ _ _ q470 _ (@HeckeWeil.Money.payRight 100 _ _ q476 q421 (@HeckeWeil.Money.payRight 100 q481 q445 q446 q421 (@HeckeWeil.Money.payLeaf 0 100 q421)))
      have q509 := fun (q504 : 0 ≤ q418) (q505 : 0 < q63) => have q508 := (fun (q506 : q15 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q506 q505) q504 :); (HeckeWeil.Money.refuteLt _ _ q508 :)
      have q511 := HeckeWeil.Money.payLeft _ _ _ (q446 + q445) _ (HeckeWeil.Money.payLeaf 100 100 q411)
      have q512 := HeckeWeil.Money.payZero 100 (q447 + (q446 + q445) + q470)
      have q517 := fun (q460 : q406 ≤ 0) (q461 : 0 < q63) (q462 : 0 < q443) (q463 : q443 = q443) (q464 : q442 = q442) (q465 : q444 = q445) (q466 : 0 ≤ q62) (q467 : q446 = q447) => have q479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q475 q478
        (HeckeWeil.Money.weakenEq _ _ q467) :); have q486 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q484 q485 (HeckeWeil.Money.flipEq _ _ q465) :); have q491 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q482 _ q488) q490 (HeckeWeil.Money.weakenEq _ _ q464) :); have q492 := (HeckeWeil.Money.stepLL _ _ _ q479 (HeckeWeil.Money.stepLL _ _ _ q486 q491) :);
        have q497 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q494 q496 (HeckeWeil.Money.weakenEq _ _ q463) :); have q501 := (HeckeWeil.Money.stepLT _ _ _ q497 (HeckeWeil.Money.payLt _ _ _ _ _ _ q499 q500 q462) :); have q516 := (fun
        (q468 : 0 ≤ q418) => have q503 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q502 (HeckeWeil.Money.DB.mulNN _ _ q466 q468) :); have q510 := (HeckeWeil.Money.DB.mulNB _ _
        (HeckeWeil.Money.protectCut _ q509 q468 q461) q460 :); have q513 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q470 _ q511) q512 q510 :); have q514 := (HeckeWeil.Money.stepTL _ _ _ q501
        (HeckeWeil.Money.stepLL _ _ _ q503 q513) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q492 q514) :) :); (HeckeWeil.Money.refuteLe _ _ q516 :)
      have q526 := fun (q518 : 0 < q12) (q519 : q11 ≤ q15) (q520 : q11 = q12) => have q522 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q12 q11 q19 q21 (@HeckeWeil.Money.flipEq q11 q12 q520))
        (@HeckeWeil.Money.payLe 1 _ _ _ q11 q15 q21 (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) q519) :); have q525 := (fun (q521 : q15 < 0) => have q523 := (HeckeWeil.Money.stepTT _ _ _
        (@HeckeWeil.Money.payLt 0 _ _ _ q15 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q15 (@HeckeWeil.Money.payLeaf 1 1 q15)) (@HeckeWeil.Money.payZero 1 _) q521) (@HeckeWeil.Money.payLt 0 _ _ _ _ q12 (@HeckeWeil.Money.payZero 1 _) q19 q518) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q522 q523) :) :); (HeckeWeil.Money.refuteLt _ _ q525 :)
      have q527 := HeckeWeil.Money.protectCut _ q526 (HeckeWeil.Money.DB.mulPP _ _ q44 q52) q34 (HeckeWeil.Money.DB.rpLog _ _ _ q28 q29)
      have q528 := HeckeWeil.Money.DB.mulNN _ _ q527 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
      have q529 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q68 t
      have q530 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
      have q531 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q530 (@HeckeWeil.Money.NormLemma.tr _ _ q411 (@HeckeWeil.Money.NormLemma.tiass q15 q67 t) (@HeckeWeil.Money.NormLemma.co₂ _ q15 q15 _ q406
        (@HeckeWeil.Money.NormLemma.rr q15) (@HeckeWeil.Money.NormLemma.tiass _ q63 t)))
      have q532 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (HeckeWeil.Money.NormLemma.tr _ _ _ q529 q531)
      have q533 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q15 q64
      have q534 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q15 q64) (@HeckeWeil.Money.NormLemma.tr _ _ q421 (@HeckeWeil.Money.NormLemma.tiass q62 q63 q15) (@HeckeWeil.Money.NormLemma.co₂ _ q62 q62 _ q418
        (@HeckeWeil.Money.NormLemma.rr q62) (@HeckeWeil.Money.NormLemma.ticomm q63 q15)))
      have q535 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q530 q534
      have q536 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q64 _) (HeckeWeil.Money.NormLemma.tr _ _ _ q533 q535)
      have q537 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q357 q536)
      have q538 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q365 q532) q537
      have q539 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ q368 _ q361 q538) (HeckeWeil.Money.NormLemma.rr 0)
      let q545 := q178 + q404
      have q546 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log t) + q437) _ (HeckeWeil.Money.payLeaf 1 1 q82)
      have q547 := HeckeWeil.Money.payLeft _ _ _ q435 _ (HeckeWeil.Money.payRight _ _ _ q545 _ q546)
      have q548 := HeckeWeil.Money.payLeft _ _ _ q437 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
      have q549 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q82) _ q548
      have q550 := HeckeWeil.Money.payLeft _ _ _ q435 _ (HeckeWeil.Money.payRight _ _ _ q545 _ q549)
      have q556 := fun (q551 : 0 < q406) (q552 : 0 ≤ ParamV.P u) => have q555 := (fun (q553 : q402 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q552 q553) q551 :); (HeckeWeil.Money.refuteLe _ _ q555 :)
      let q559 := HeckeWeil.Money.scale 2 q82 + (HeckeWeil.Money.scale 2 (Real.log t) + q437)
      have q560 := HeckeWeil.Money.payRight _ _ _ (q545 + q559) _ (@HeckeWeil.Money.payLeft 1 _ q417 q434 q412 (@HeckeWeil.Money.payLeft 1 _ q413 q416 q412 (@HeckeWeil.Money.payLeaf 0 1 q412)))
      have q561 := HeckeWeil.Money.payLeft _ _ _ q559 _ (@HeckeWeil.Money.payRight 1 q404 _ q178 q101 (@HeckeWeil.Money.payLeft 1 q102 _ q403 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
      let q562 := HeckeWeil.Money.scale 0 q412 + q416 + q434
      let q563 := q178 + (HeckeWeil.Money.scale 2 q101 + q403)
      have q564 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q407)
      have q565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q82) _ q564
      have q566 := HeckeWeil.Money.payLeft _ _ _ q562 _ (HeckeWeil.Money.payRight _ _ _ q563 _ q565)
      have q567 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q562 _ q561) q566
      have q579 := fun (q568 : q446 = q447) (q569 : q444 = q445) (q570 : q442 = q442) (q571 : q443 = q443) (q572 : 0 < q443) (q573 : 0 ≤ q421) => have q575 := (HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 1 _ q474 q477 q446 q447 q475 q478 (@HeckeWeil.Money.weakenEq q446 q447 q568)) (@HeckeWeil.Money.stepLL q477 _ _ (@HeckeWeil.Money.payLe 1 q477 q483 _ q445 q444 q484 q485
        (@HeckeWeil.Money.flipEq q444 q445 q569)) (@HeckeWeil.Money.payLe 1 _ _ _ q442 q442 (HeckeWeil.Money.payRight _ _ _ q482 _ q488) q490 (@HeckeWeil.Money.weakenEq q442 q442 q570))) :); have q578 := (fun (q574 : q411 ≤ 0) =>
        have q576 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q443 q443 q494 q496 (@HeckeWeil.Money.weakenEq q443 q443 q571)) (@HeckeWeil.Money.payLt 0 _ _ _ _ q443 q499 q500 q572))
        (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ _ q421 (@HeckeWeil.Money.payZero 100 _) q502 q573) (@HeckeWeil.Money.payLe 100 _ _ _ q411 _ (HeckeWeil.Money.payLeft _ _ _ q470 _ q511) q512 q574)) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q575 q576) :) :); (HeckeWeil.Money.refuteLe _ _ q578 :)
      have q580 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN (ParamV.P u) 1) q528
      have q583 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q415)
      have q584 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q412) _ q583
      let q585 := HeckeWeil.Money.scale 2 (Real.log t) + q408
      let q586 := q563 + (HeckeWeil.Money.scale 2 q82 + q585)
      have q587 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q584)
      have q588 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q589 := HeckeWeil.Money.scale 0 q415
      have q590 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q412) _ (HeckeWeil.Money.payRight _ _ _ q589 _ q588)
      have q591 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q590)
      have q592 := HeckeWeil.Money.payLeft _ _ _ (q589 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q412)
      have q593 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payLeft _ _ _ q434 _ q592)
      let q599 := q94 + q585
      have q600 := HeckeWeil.Money.payLeft _ _ _ q599 _ (@HeckeWeil.Money.payRight 1 q404 _ q178 q101 (@HeckeWeil.Money.payLeft 1 q102 _ q403 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
      let q601 := q413 + (q589 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
      let q602 := q601 + q434
      have q603 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q600) (@HeckeWeil.Money.payLeft 1 _ q586 q602 q82 (@HeckeWeil.Money.payRight 1 q599 _ q563 q82 (@HeckeWeil.Money.payLeft 1 q94 _ q585 q82
        (HeckeWeil.Money.payLeaf 1 1 q82))))
      have q604 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q81) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q418))
      have q605 := HeckeWeil.Money.payRight _ _ _ q601 _ (HeckeWeil.Money.payLeft _ _ _ q425 _ q604)
      let q606 := q545 + q599
      have q612 := fun (q607 : 0 < q411) (q608 : 0 ≤ q406) => have q611 := (fun (q609 : q15 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q609 q608) q607 :); (HeckeWeil.Money.refuteLe _ _ q611 :)
      have q617 := HeckeWeil.Money.payRight _ _ _ q601 _ (@HeckeWeil.Money.payLeft 1 q420 _ q425 q81 (@HeckeWeil.Money.payLeft 1 q107 _ q419 q81 (HeckeWeil.Money.payLeaf 1 1 q81)))
      have q618 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q606 _ q617) (HeckeWeil.Money.payRight _ _ _ q606 _ q605)
      have q619 := HeckeWeil.Money.payRight _ _ _ q601 _ (@HeckeWeil.Money.payRight 1 q425 _ q420 _ (@HeckeWeil.Money.payLeft 1 q422 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      have q621 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q606 _ (@HeckeWeil.Money.payLeft 1 _ q601 q426 _ (@HeckeWeil.Money.payRight 1 _ _ q413 _ (HeckeWeil.Money.payRight _ _ _ q589 _ q588))))
        (HeckeWeil.Money.payRight _ _ _ q606 _ q619)
      let q622 := q413 + (q589 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
      have q623 := HeckeWeil.Money.payRight _ _ _ q622 _ (@HeckeWeil.Money.payRight 1 q425 _ q420 q424 (@HeckeWeil.Money.payRight 1 _ _ q422 q424 (@HeckeWeil.Money.payLeaf 1 1 q424)))
      have q628 := HeckeWeil.Money.payRight _ _ _ q545 _ (@HeckeWeil.Money.payRight 1 _ q585 q94 _ (@HeckeWeil.Money.payLeft 1 _ _ q408 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))))
      let q629 := q622 + (q420 + (q422 + HeckeWeil.Money.scale 2 q424))
      have q635 := fun (q630 : 0 < q402) (q631 : 0 ≤ q63) => have q634 := (fun (q632 : t ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q631 q632) q630 :); (HeckeWeil.Money.refuteLe _ _ q634 :)
      have q643 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 1 q443) _ (@HeckeWeil.Money.payRight 1 _ q444 q446 q423 (@HeckeWeil.Money.payLeaf 0 1 q423))
      have q645 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q423) _ (HeckeWeil.Money.payLeaf 1 1 q414)
      have q646 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q442 + HeckeWeil.Money.scale 0 q443) _ q645
      have q647 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q443) _ (HeckeWeil.Money.payLeaf 0 1 q442)
      have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q414 + HeckeWeil.Money.scale 0 q423) _ q647
      have q654 := fun (q639 : q442 = q442) (q640 : q443 = q443) (q641 : 0 < q443) => have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q469 _ q442 q487) (HeckeWeil.Money.payNeg _ _ _ _ q643)
        (HeckeWeil.Money.weakenEq _ _ q639) :); have q649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q443 q493) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q646 q648) (HeckeWeil.Money.weakenEq _ _ q640) :);
        have q653 := (fun (q642 : q414 ≤ q423) => have q650 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q469 q414 q645) (@HeckeWeil.Money.payLeft 1 _ _ q469 q423 (@HeckeWeil.Money.payRight 1 _ q444 q446 q423
        (@HeckeWeil.Money.payLeaf 0 1 q423))) q642 :); have q651 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q443 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ q469 _ q443
        (@HeckeWeil.Money.payRight 1 _ _ _ q443 (HeckeWeil.Money.payLeaf 0 1 q443))) q641) q650 :); have q652 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q644 q649) q651 :); (HeckeWeil.Money.crash _ q652 :) :);
        (HeckeWeil.Money.refuteLe _ _ q653 :)
      have q661 := fun (q401 : ¬z ≤ 0) => have q540 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q539 q401) :); have q541 := (HeckeWeil.Money.protectCut _ q459 (HeckeWeil.Money.protectCut _ q517) q528
        (scale_pos c.q) q540 (HeckeWeil.Money.NormLemma.rr q443) (HeckeWeil.Money.NormLemma.rr q442) (HeckeWeil.Money.DB.mulScale 99 0 q421) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 1) (HeckeWeil.Money.DB.mulScale 99 0 q411) :);
        have q542 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q541) :); have q543 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q433) q440 q542 :);
        have q544 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q429 q430 q431) q543 :); have q557 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q556 q541 q397) :);
        have q558 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q439) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q547 q550) (HeckeWeil.Money.weakenEq _ _ q557) :); have q581 := (HeckeWeil.Money.protectCut _ q579
        (HeckeWeil.Money.DB.mulScale 99 0 q411) (HeckeWeil.Money.DB.mulScale 99 0 q421) (HeckeWeil.Money.NormLemma.rr q442) (HeckeWeil.Money.NormLemma.rr q443) q540 q580 :); have q582 := (HeckeWeil.Money.weakenEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q581) :); have q594 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q411) q581 :); have q595 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q594) :);
        have q596 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q587 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q591 q593) q595 :); have q597 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q567 q582) q596 :);
        have q598 := (HeckeWeil.Money.stepLL _ _ _ q544 (HeckeWeil.Money.stepLL _ _ _ q558 q597) :); have q613 := (HeckeWeil.Money.protectCut _ q612 q581 (HeckeWeil.Money.relax _ _ q541) :); have q614 := (HeckeWeil.Money.DB.mulPP _ _ q613
        (scale_pos c.q) :); have q615 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q614) :); have q616 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q603 (HeckeWeil.Money.payRight _ _ _ q606 _ q605) q615 :);
        have q620 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q618 (HeckeWeil.Money.payRight _ _ _ q606 _ q619) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP q62 q418 (@HeckeWeil.Money.DB.mulPP q62 q418
        (HeckeWeil.Money.DB.evenPos _ 2 q58) q614))) :); have q624 := (HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 q58) q614 :); have q625 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q421) q624 :);
        have q626 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q625) :); have q627 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q621 (HeckeWeil.Money.payRight _ _ _ q606 _ q623) q626 :);
        have q636 := (HeckeWeil.Money.protectCut _ q635 (HeckeWeil.Money.protectCut _ q556 q541 q397) (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q637 := (HeckeWeil.Money.DB.logPosLe _ _ q636 (And.right ht) :);
        have q638 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q628) (@HeckeWeil.Money.payLeft 1 _ q428 q629 q86 (@HeckeWeil.Money.payLeft 1 q545 _ q409 q86 (@HeckeWeil.Money.payLeft 1 q178 _ q404 q86
        (HeckeWeil.Money.payLeaf 1 1 q86)))) q637 :); have q655 := (HeckeWeil.Money.protectCut _ q654 (HeckeWeil.Money.NormLemma.rr q442) (HeckeWeil.Money.NormLemma.rr q443) q540 :); have q656 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
        (HeckeWeil.Money.Bridge.right q423) _ _ _ (HeckeWeil.Money.Bridge.right q414) q625 q655 :); have q657 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q629 q428 q424 q623)
        (@HeckeWeil.Money.payRight 1 _ q427 q428 q415 (@HeckeWeil.Money.payLeft 1 q622 q417 q426 q415 (@HeckeWeil.Money.payRight 1 _ q416 q413 q415 q583))) q656 :); have q658 := (HeckeWeil.Money.stepLT _ _ _ q627
        (HeckeWeil.Money.stepLT _ _ _ q638 q657) :); have q659 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q616 q620) q658 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q598 q659) :)
      have q662 := And.intro (Classical.byContradiction q400) (Classical.byContradiction q661)
      exact q0 (Eq.mpr (id q5) (Eq.mpr (id q7) q662))); intro hz)
  obtain ⟨x,hx,kx,wt⟩ := (m.path w).weighted (c.P.stable_red _ (m.calA w t).stable) hz.1 hz.2
    (fun i h => c.P.red_mono _ (antitone_cut _ (by
      rw [pullV, div_le_iff₀ (Chi.mult_posV ..), ← c.cash_eq, ← le_sub_iff_add_le]
      exact h))) (fun i h => c.P.red_mono _ (antitone_cut _ (by
        rw [pullV, le_div_iff₀ (Chi.mult_posV ..), ← c.cash_eq, ← sub_le_iff_le_add]
        exact h.le)))
  rw [c.walk_last, c.walk_zero] at wt
  rw [c.dose.hi] at hx kx
  have hm : c.dose.g.mesh ≤ scale c.q / u.P ^ 2 := Chi.meshV ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := t * multV u c.q
   let q3 := HeckeWeil.Money.scale 1 x
   let q4 : ℝ := Nat.cast (Param.r u.base)
   let q5 := Real.log q4
   let q6 := ParamV.P u ^ 2
   let q7 := scale c.q
   let q8 := q5 * (q6 * q7)
   let q9 := HeckeWeil.Money.NormLemma.qp 99 0 * q8
   let q10 := -q9
   let q11 := HeckeWeil.Money.scale 1 q10
   let q12 := ParamV.P u * q7
   let q13 := t * (q5 * q12)
   let q14 := HeckeWeil.Money.NormLemma.qp 99 0 * q13
   let q15 := q14 + q10
   let q16 := HeckeWeil.Money.scale 1 q15
   let q17 := -q15
   let q18 := HeckeWeil.Money.scale 1 q17
   let q19 := q16 + q18
   let q20 := q3 + q11 + q19
   let q21 := HeckeWeil.Money.scale 1 q9
   let q22 := HeckeWeil.Money.scale 1 q14
   let q23 := q21 + q22
   let q24 := -q14
   let q25 := q9 + q24
   have q26 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q25) _ (HeckeWeil.Money.payLeaf 0 1 q24)
   have q27 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q26)
   have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 1 q25) _ (@HeckeWeil.Money.payRight 1 _ q22 q21 q14 (@HeckeWeil.Money.payLeaf 0 1 q14))
   have q29 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q28)
   have q30 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q24)
   let q31 := HeckeWeil.Money.scale 0 q14
   have q32 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q24) _ (HeckeWeil.Money.payLeaf 0 1 q25)
   have q33 := HeckeWeil.Money.payLeft _ _ _ q20 _ (HeckeWeil.Money.payRight _ _ _ (q21 + q31) _ q32)
   have q34 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q24 + HeckeWeil.Money.scale 0 q25) _ (@HeckeWeil.Money.payLeft 1 q21 _ q31 q9 (@HeckeWeil.Money.payLeaf 1 1 q9))
   have q35 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q20 _ q34) (@HeckeWeil.Money.payLeft 1 _ _ q20 q24 (@HeckeWeil.Money.payRight 1 _ _ _ q24 (@HeckeWeil.Money.payLeft 1 _ _ _ q24
     (HeckeWeil.Money.payLeaf 0 1 q24))))
   have q36 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q25)
   let q37 := HeckeWeil.Money.scale 1 q24
   let q38 := q37 + HeckeWeil.Money.scale 0 q25
   have q39 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q9 + q31 + q38) _ (@HeckeWeil.Money.payLeft 1 _ _ q19 q10 (@HeckeWeil.Money.payRight 1 _ q11 q3 q10 (@HeckeWeil.Money.payLeaf 0 1 q10)))
   let q40 := q3 + HeckeWeil.Money.scale 0 q10
   have q41 := HeckeWeil.Money.payLeft _ _ _ (q40 + q19) _ (@HeckeWeil.Money.payLeft 1 _ _ q38 q9 (@HeckeWeil.Money.payLeft 1 q21 _ q31 q9 (@HeckeWeil.Money.payLeaf 1 1 q9)))
   have q42 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q10)
   have q43 := HeckeWeil.Money.payLe _ _ _ _ _ _ q39 (HeckeWeil.Money.payNeg _ _ _ _ q41) q42
   have q44 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q33 q35 q36) q43
   have q45 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q27 q29 q30) q44
   have q46 := HeckeWeil.Money.payRight _ _ _ (q21 + q31 + q38) _ (@HeckeWeil.Money.payRight 1 _ q19 q40 q15 (@HeckeWeil.Money.payLeft 1 _ q16 q18 q15 (@HeckeWeil.Money.payLeaf 0 1 q15)))
   have q47 := HeckeWeil.Money.payLeft _ _ _ (q40 + (HeckeWeil.Money.scale 0 q15 + q18)) _ (@HeckeWeil.Money.payLeft 1 _ q23 q38 q14 (@HeckeWeil.Money.payRight 1 q31 q22 q21 q14 (@HeckeWeil.Money.payLeaf 0 1 q14)))
   let q48 := q23 + q38
   have q49 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q15 + q18) _ (@HeckeWeil.Money.payRight 1 _ q11 q3 q10 (@HeckeWeil.Money.payLeaf 0 1 q10))
   have q50 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q47 (HeckeWeil.Money.payRight _ _ _ q48 _ q49)
   have q51 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q15)
   have q52 := HeckeWeil.Money.payRight _ _ _ (q3 + q11) _ (@HeckeWeil.Money.payLeft 1 _ q16 q18 q15 (@HeckeWeil.Money.payLeaf 0 1 q15))
   have q53 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q48 _ q52)
   have q54 := HeckeWeil.Money.payRight _ _ _ (q3 + q11) _ (@HeckeWeil.Money.payRight 1 q18 _ q16 q17 (@HeckeWeil.Money.payLeaf 1 1 q17))
   have q55 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q17)
   have q56 := HeckeWeil.Money.payLe _ _ _ _ _ _ q53 (HeckeWeil.Money.payRight _ _ _ q48 _ q54) q55
   have q57 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q46 q50 q51) q56
   have q58 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 1 x)
   have q59 := HeckeWeil.Money.payLeft _ _ _ (q16 + HeckeWeil.Money.scale 2 q17) _ q58
   have q60 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q61 := HeckeWeil.Money.NormLemma.tr _ _ _ q60 (HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1)
   have q62 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2) q61
   have q63 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q7) q62
   have q64 := HeckeWeil.Money.NormLemma.tr _ _ _ q63 (HeckeWeil.Money.NormLemma.ticomm q7 q6)
   have q65 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q64 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q5 _))
   have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ q65 (@HeckeWeil.Money.NormLemma.tr _ _ q9 (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tiass _ q5 _))
   have q67 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm q7 (ParamV.P u)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _))
   have q68 := HeckeWeil.Money.NormLemma.tr _ _ _ q67 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q12 _) (@HeckeWeil.Money.NormLemma.tiass _ q5 q12))
   have q69 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q68
   have q70 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (@HeckeWeil.Money.NormLemma.tr _ _ q14 (@HeckeWeil.Money.NormLemma.tiass _ _ t) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q13
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ t)))
   have q71 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q69 q70)
   have q72 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q66 q71
   let q73 := q7 * ParamV.P u ^ 2 * (q5 * 100)
   let q74 := q7 * ParamV.P u
   let q75 := t * (q74 * (q5 * 100))
   have q76 := HeckeWeil.Money.NormLemma.tr _ (q73 + -q75) _ (HeckeWeil.Money.Translate.rsub (cash c) q2) q72
   have q77 := HeckeWeil.Money.Translate.r_le _ _ _ _ q76 (HeckeWeil.Money.NormLemma.rr x)
   let q80 := q37 + HeckeWeil.Money.scale 1 q25
   let q81 := q23 + q80
   have q82 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q11) _ (@HeckeWeil.Money.payRight 1 q18 _ q16 q17 (@HeckeWeil.Money.payLeaf 1 1 q17))
   have q83 := HeckeWeil.Money.NormLemma.tr _ (q75 + -q73) _ (HeckeWeil.Money.Translate.rsub q2 (cash c)) (@HeckeWeil.Money.NormLemma.co₂ _ q75 q14 _ q10 (HeckeWeil.Money.NormLemma.tr _ _ _ q69 q70)
     (@HeckeWeil.Money.NormLemma.co _ q73 q9 q66))
   have q84 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q83)
   have q85 := HeckeWeil.Money.NormLemma.tr _ _ _ q84 (HeckeWeil.Money.NormLemma.pl0' q17)
   have q86 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rsub _ _) q85
   have q87 := HeckeWeil.Money.Translate.r_le _ _ _ _ q86 (HeckeWeil.Money.NormLemma.rr x)
   have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q81 _ q82) (@HeckeWeil.Money.payRight 1 _ q20 q81 x (@HeckeWeil.Money.payLeft 1 _ _ q19 x q58)) (HeckeWeil.Money.Translate.yes _ _ q87 hx)
   have q91 := fun (q1 : ¬cash c - q2 ≤ x) => have q78 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q77 q1) :); have q79 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q48 _ q59)
     (@HeckeWeil.Money.payLeft 1 q48 _ _ q25 (@HeckeWeil.Money.payRight 1 q38 _ q23 q25 (@HeckeWeil.Money.payRight 1 _ _ q37 q25 (HeckeWeil.Money.payLeaf 0 1 q25)))) q78 :); have q89 := (HeckeWeil.Money.stepLT _ _ _ q57
     (HeckeWeil.Money.stepTL _ _ _ q79 q88) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q45 q89) :)
   have q101 := fun (q93 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q94 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q96 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q93 :); have q97 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q94 :); have q100 := (fun (q95 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q98 := (HeckeWeil.Money.stepTL _ _ _ q97 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q95) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q96 q98) :) :);
     (HeckeWeil.Money.refuteLe _ _ q100 :)
   have q102 := HeckeWeil.Money.protectCut _ q101 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q103 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q104 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q105 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q104
   have q106 := HeckeWeil.Money.NormLemma.tr _ _ _ q105 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q107 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q106
   let q108 : ℝ := Nat.cast u.base.t
   have q109 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q107) (HeckeWeil.Money.NormLemma.rr q108)
   have q110 := HeckeWeil.Money.Translate.yes _ _ q109 (Param.t_big u.base)
   have q111 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q110
   let q113 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q108)
   let q114 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q108
   have q117 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q113) _ (HeckeWeil.Money.payLeaf 0 1 q114)
   have q118 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q117
   let q119 := HeckeWeil.Money.scale 0 q114
   have q120 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payLeaf 1 1 q113)
   have q121 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q120
   have q126 := fun (q112 : q113 = q114) (q115 : q113 ≤ q5) => have q122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q118 q121 (HeckeWeil.Money.flipEq _ _ q112) :); have q125 := (fun (q116 : q5 < q114) =>
     have q123 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q113 q5 q121 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q115) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q114
     (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q118 q116) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q122 q123) :) :); (HeckeWeil.Money.refuteLt _ _ q125 :)
   have q127 := HeckeWeil.Money.NormLemma.ticomm q108 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q128 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q129 := HeckeWeil.Money.DB.rpPos _ q108 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q130 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q108 q108
     (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q108)))
   have q131 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q130
   have q132 := HeckeWeil.Money.Translate.yes _ _ q131 (Param.r_eq u.base)
   have q133 := HeckeWeil.Money.DB.logPosLe _ _ q129 (HeckeWeil.Money.flipEq _ _ q132)
   have q134 := HeckeWeil.Money.protectCut _ q126 (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) q133
   have q135 := HeckeWeil.Money.Bridge.pay _ _ _ (@HeckeWeil.Money.Bridge.right _) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q102 q111) q134
   let q137 := Real.log q7
   let q138 := q6⁻¹ * q7
   let q139 := Real.log q138
   let q141 := Real.log q6⁻¹
   let q142 := q141 + q137
   let q144 := Real.log (q4 ^ 100)
   let q145 := Real.log (ParamV.P u)
   let q147 := HeckeWeil.Money.scale 100 q5
   let q149 := Real.log q6
   let q150 := -q149
   let q152 := HeckeWeil.Money.scale 2 q145
   let q154 := HeckeWeil.Money.scale 1 q137
   let q155 := HeckeWeil.Money.scale 2 q144
   let q156 := HeckeWeil.Money.scale 1 q139 + q155
   let q157 := q154 + HeckeWeil.Money.scale 1 q141 + q156
   let q158 := HeckeWeil.Money.scale 1 q149
   have q159 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payLeaf 0 2 q145)
   let q160 := HeckeWeil.Money.scale 200 q5
   have q161 := HeckeWeil.Money.payLeft _ _ _ q157 _ (HeckeWeil.Money.payRight _ _ _ q160 _ q159)
   let q162 := HeckeWeil.Money.scale 0 q145
   let q163 := q162 + q158
   let q164 := q160 + q163
   let q165 := q160 + (q152 + q158)
   have q166 := HeckeWeil.Money.payScale 1 2 (q164 + q157) (q165 + q157) q145 q161
   have q167 := HeckeWeil.Money.payLeft _ _ _ q157 _ (@HeckeWeil.Money.payRight 1 q163 _ q160 q149 (@HeckeWeil.Money.payRight 1 q158 _ q162 q149 (@HeckeWeil.Money.payLeaf 1 1 q149)))
   have q169 := HeckeWeil.Money.payRight _ _ _ (q160 + (q162 + HeckeWeil.Money.scale 2 q149)) _ (@HeckeWeil.Money.payLeft 1 _ _ q156 q141 (@HeckeWeil.Money.payRight 1 _ _ q154 q141 (@HeckeWeil.Money.payLeaf 0 1 q141)))
   let q170 := HeckeWeil.Money.scale 0 q141
   let q171 := q154 + q170 + q156
   have q172 := HeckeWeil.Money.payLeft _ _ _ q171 _ (@HeckeWeil.Money.payRight 1 q163 _ q160 q149 (@HeckeWeil.Money.payRight 1 q158 _ q162 q149 (@HeckeWeil.Money.payLeaf 1 1 q149)))
   let q174 := HeckeWeil.Money.scale 0 q5
   let q175 := q174 + q163
   have q176 := HeckeWeil.Money.payScale 2 100 (q175 + q171) (q164 + q171) q5 (@HeckeWeil.Money.payLeft 200 _ q164 q171 q5 (@HeckeWeil.Money.payLeft 200 _ q160 q163 q5 (@HeckeWeil.Money.payLeaf 0 200 q5)))
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q139) _ (HeckeWeil.Money.payLeaf 2 2 q144)
   have q178 := HeckeWeil.Money.payRight _ _ _ (q154 + q170) _ q177
   have q181 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q144) _ (HeckeWeil.Money.payLeaf 0 1 q139)
   have q182 := HeckeWeil.Money.payRight _ _ _ (q154 + q170) _ q181
   have q183 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeaf 0 1 q141)
   let q184 := HeckeWeil.Money.scale 0 q139
   have q185 := HeckeWeil.Money.payLeft _ _ _ (q184 + HeckeWeil.Money.scale 4 q144) _ q183
   have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q141) _ (HeckeWeil.Money.payLeaf 1 1 q137)
   have q187 := HeckeWeil.Money.payLeft _ _ _ (q184 + HeckeWeil.Money.scale 4 q144) _ q186
   have q188 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q175 _ q185) (HeckeWeil.Money.payRight _ _ _ q175 _ q187)
   have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q137 + HeckeWeil.Money.scale 1 q141) _ (@HeckeWeil.Money.payRight 2 q155 _ q184 q144 (HeckeWeil.Money.payLeaf 2 2 q144))
   have q191 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q137 + HeckeWeil.Money.scale 1 q141 + (q184 + q155)) _ (@HeckeWeil.Money.payRight 2 q163 _ q174 q145 q159)
   have q193 := HeckeWeil.Money.payZero 200 (q174 + (q152 + q158) + (HeckeWeil.Money.scale 2 q137 + HeckeWeil.Money.scale 1 q141 + (q184 + q155)))
   have q194 := HeckeWeil.Money.payLeft _ _ _ (q152 + q158) _ (HeckeWeil.Money.payLeaf 0 200 q5)
   have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q137 + HeckeWeil.Money.scale 1 q141 + (q184 + q155)) _ q194
   have q201 := fun (q136 : q137 ≤ q139) (q140 : q139 = q142) (q143 : q144 ≤ q145) (q146 : q144 = q147) (q148 : q141 = q150) (q151 : q149 = q152) => have q168 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q167
     (HeckeWeil.Money.flipEq _ _ q151) :); have q173 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q169 (HeckeWeil.Money.payNeg _ _ _ _ q172) (HeckeWeil.Money.weakenEq _ _ q148) :); have q179 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q176
     (HeckeWeil.Money.payRight _ _ _ q175 _ q178) (HeckeWeil.Money.flipEq _ _ q146) :); have q180 := (HeckeWeil.Money.stepLL _ _ _ q168 (HeckeWeil.Money.stepLL _ _ _ q173 q179) :); have q189 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q175 _ q182) q188 (HeckeWeil.Money.weakenEq _ _ q140) :); have q192 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q175 _ q190) q191 q143 :);
     have q196 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q165 q137 (@HeckeWeil.Money.payLeft 1 _ _ _ q137 q186)) (@HeckeWeil.Money.payRight 1 _ q157 q165 q139 (@HeckeWeil.Money.payRight 1 _ q156 _ q139
     (@HeckeWeil.Money.payLeft 1 q184 _ q155 q139 (HeckeWeil.Money.payLeaf 0 1 q139)))) q136 :); have q200 := (fun (q153 : 0 < q5) => have q197 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q193 q195 q153) q196 :);
     have q198 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q189 q192) q197 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q180 q198) :) :); (HeckeWeil.Money.refuteLt _ _ q200 :)
   let q205 := q25 + q7
   have q210 := @ActDataV.nf u d
   have q211 := @ActDataV.gal u d
   let q212 := Levels.mesh (dose c).g
   let q213 := q17 + q212
   let q218 := q11 + q16
   let q219 := HeckeWeil.Money.scale 1 q205 + q218
   let q220 := HeckeWeil.Money.scale 1 q138
   let q221 := HeckeWeil.Money.scale 1 q213 + q220
   let q222 := q18 + HeckeWeil.Money.scale 1 q212 + q221
   let q223 := q219 + q222
   have q224 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q7 + q21)) _ (@HeckeWeil.Money.payLeft 1 q22 _ q80 q14 (@HeckeWeil.Money.payLeaf 1 1 q14))
   have q225 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q224)
   let q226 := HeckeWeil.Money.scale 2 q14
   have q227 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q25) _ (HeckeWeil.Money.payLeaf 1 1 q24)
   have q228 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q7 + q21)) _ (HeckeWeil.Money.payRight _ _ _ q226 _ q227)
   let q230 := q226 + q80
   have q231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q7) _ (HeckeWeil.Money.payLeaf 0 1 q9)
   have q232 := HeckeWeil.Money.payLeft _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q3 _ q231)
   have q233 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q232) (HeckeWeil.Money.payLeft _ _ _ q223 _ q228)
   let q234 := HeckeWeil.Money.scale 0 q9
   have q235 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q7 + q234)) _ (@HeckeWeil.Money.payRight 1 q80 _ q226 q25 (@HeckeWeil.Money.payRight 1 _ _ q37 q25 (@HeckeWeil.Money.payLeaf 1 1 q25)))
   let q237 := q3 + (HeckeWeil.Money.scale 0 q7 + q234)
   have q238 := HeckeWeil.Money.payRight _ _ _ q237 _ (@HeckeWeil.Money.payRight 1 q80 _ q226 q25 (@HeckeWeil.Money.payRight 1 _ _ q37 q25 (@HeckeWeil.Money.payLeaf 1 1 q25)))
   have q239 := HeckeWeil.Money.payLeft _ _ _ (q226 + (q37 + HeckeWeil.Money.scale 2 q25)) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q7 (@HeckeWeil.Money.payLeft 1 _ _ q234 q7 (@HeckeWeil.Money.payLeaf 0 1 q7)))
   have q240 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q238) (HeckeWeil.Money.payLeft _ _ _ q223 _ q239)
   have q241 := HeckeWeil.Money.payRight _ _ _ (q237 + q230) _ (@HeckeWeil.Money.payLeft 1 q219 _ q222 q205 (@HeckeWeil.Money.payLeft 1 _ _ q218 q205 (@HeckeWeil.Money.payLeaf 1 1 q205)))
   let q243 := HeckeWeil.Money.scale 2 q205
   let q244 := q243 + q218
   let q245 := q244 + q222
   have q246 := HeckeWeil.Money.payLeft _ _ _ q245 _ (@HeckeWeil.Money.payLeft 1 q237 _ q230 q9 (@HeckeWeil.Money.payRight 1 _ _ q3 q9 (@HeckeWeil.Money.payRight 1 q234 q21 _ q9 (HeckeWeil.Money.payLeaf 0 1 q9))))
   have q247 := HeckeWeil.Money.payLeft _ _ _ q222 _ (@HeckeWeil.Money.payRight 1 q218 _ q243 q10 (@HeckeWeil.Money.payLeft 1 q11 _ q16 q10 (@HeckeWeil.Money.payLeaf 1 1 q10)))
   let q248 := q3 + (HeckeWeil.Money.scale 0 q7 + q21)
   have q249 := HeckeWeil.Money.payRight _ _ _ (q248 + q230) _ q247
   have q251 := HeckeWeil.Money.payLeft _ _ _ q245 _ (@HeckeWeil.Money.payRight 1 _ q230 q248 q14 (@HeckeWeil.Money.payLeft 1 q22 q226 q80 q14 (@HeckeWeil.Money.payLeaf 1 1 q14)))
   have q252 := HeckeWeil.Money.payLeft _ _ _ q222 _ (@HeckeWeil.Money.payRight 1 q218 _ q243 q15 (@HeckeWeil.Money.payRight 1 q16 _ q11 q15 (@HeckeWeil.Money.payLeaf 1 1 q15)))
   let q253 := q22 + q80
   let q254 := q248 + q253
   have q258 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q212) _ (HeckeWeil.Money.payLeaf 0 1 q17)
   have q259 := HeckeWeil.Money.payRight _ _ _ (q243 + (q11 + HeckeWeil.Money.scale 2 q15)) _ (HeckeWeil.Money.payLeft _ _ _ q221 _ q258)
   let q260 := HeckeWeil.Money.scale 0 q17
   have q261 := HeckeWeil.Money.payLeft _ _ _ (q260 + HeckeWeil.Money.scale 1 q212 + q221) _ (@HeckeWeil.Money.payRight 1 q218 _ q243 q15 (@HeckeWeil.Money.payRight 1 q16 _ q11 q15 (@HeckeWeil.Money.payLeaf 1 1 q15)))
   have q262 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q254 _ q261)
   have q264 := HeckeWeil.Money.payRight _ _ _ (q260 + HeckeWeil.Money.scale 1 q212) _ (@HeckeWeil.Money.payLeft 1 _ _ q220 q213 (@HeckeWeil.Money.payLeaf 0 1 q213))
   have q265 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q244 _ q264)
   have q266 := HeckeWeil.Money.payRight _ _ _ q18 _ (HeckeWeil.Money.payLeaf 1 1 q212)
   let q267 := HeckeWeil.Money.scale 0 q213
   have q268 := HeckeWeil.Money.payLeft _ _ _ (q267 + q220) _ q266
   have q269 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q244 _ q268)
   have q270 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q254 q17 (@HeckeWeil.Money.payRight 1 _ _ q244 q17 (@HeckeWeil.Money.payLeft 1 _ _ _ q17 q258))) q269
   have q272 := HeckeWeil.Money.payLeft _ _ _ (q18 + HeckeWeil.Money.scale 2 q212 + (q267 + q220)) _ (@HeckeWeil.Money.payLeft 1 _ q243 q218 q205 (@HeckeWeil.Money.payLeaf 1 1 q205))
   have q273 := HeckeWeil.Money.payLeft _ _ _ (q219 + (q18 + HeckeWeil.Money.scale 2 q212 + (q267 + q220))) _ (@HeckeWeil.Money.payLeft 1 q248 _ q253 x (@HeckeWeil.Money.payLeft 1 q3 _ _ x (@HeckeWeil.Money.payLeaf 1 1 x)))
   have q276 := HeckeWeil.Money.payRight _ _ _ (q18 + HeckeWeil.Money.scale 2 q212) _ (@HeckeWeil.Money.payLeft 1 q267 _ q220 q213 (@HeckeWeil.Money.payLeaf 0 1 q213))
   have q277 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q219 _ q276)
   have q278 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q213) _ (HeckeWeil.Money.payLeaf 1 1 q138)
   have q279 := HeckeWeil.Money.payRight _ _ _ (q18 + HeckeWeil.Money.scale 1 q212) _ q278
   have q280 := HeckeWeil.Money.payRight _ _ _ q254 _ (HeckeWeil.Money.payRight _ _ _ q219 _ q279)
   have q282 := HeckeWeil.Money.payLeft _ _ _ q253 _ (@HeckeWeil.Money.payRight 1 _ _ q3 q7 (@HeckeWeil.Money.payLeft 1 _ _ q21 q7 (@HeckeWeil.Money.payLeaf 0 1 q7)))
   have q287 := fun (q202 : q24 = q24) (q203 : q25 = q25) (q204 : q205 = q205) (q206 : q10 = q10) (q207 : q15 = q15) (q208 : q17 = q17) (q209 : q213 = q213) (q214 : q205 < x) (q215 : x ≤ q213) (q216 : q212 ≤ q138) =>
     have q229 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q225 (HeckeWeil.Money.payLeft _ _ _ q223 _ q228) (HeckeWeil.Money.flipEq _ _ q202) :); have q236 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q233 (HeckeWeil.Money.payLeft _ _ _ q223 _ q235)
     (HeckeWeil.Money.flipEq _ _ q203) :); have q242 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q241 (HeckeWeil.Money.flipEq _ _ q204) :); have q250 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q246) q249
     (HeckeWeil.Money.flipEq _ _ q206) :); have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q251 q249) (HeckeWeil.Money.payRight _ _ _ q254 _ q252) (HeckeWeil.Money.flipEq _ _ q207) :);
     have q256 := (HeckeWeil.Money.stepLL _ _ _ q242 (HeckeWeil.Money.stepLL _ _ _ q250 q255) :); have q257 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q229 q236) q256 :); have q263 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q254 _ q259) q262 (HeckeWeil.Money.weakenEq _ _ q208) :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q265 q270 (HeckeWeil.Money.weakenEq _ _ q209) :); have q274 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q254 _ q272) q273 q214 :); have q275 := (HeckeWeil.Money.stepLT _ _ _ q263 (HeckeWeil.Money.stepLT _ _ _ q271 q274) :); have q281 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 1 q223 _ q254 q212 (@HeckeWeil.Money.payRight 1 q222 _ q219 q212 (@HeckeWeil.Money.payLeft 1 _ _ q221 q212 q266))) q280 q216 :); have q286 := (fun (q217 : q138 < q7) =>
     have q283 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q280 (HeckeWeil.Money.payLeft _ _ _ q223 _ q282) q217 :); have q284 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 q277 q215)
     (HeckeWeil.Money.stepLT _ _ _ q281 q283) :); have q285 := (HeckeWeil.Money.stepLT _ _ _ q257 (HeckeWeil.Money.stepTT _ _ _ q275 q284) :); (HeckeWeil.Money.crash _ q285 :) :); (HeckeWeil.Money.refuteLt _ _ q286 :)
   have q289 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le x _ x q213 (HeckeWeil.Money.NormLemma.rr x) (@HeckeWeil.Money.NormLemma.co₂ _ _ q17 q212 q212 q86 (@HeckeWeil.Money.NormLemma.rr q212))) kx
   have q290 := HeckeWeil.Money.Translate.rdiv q7 (ParamV.P u ^ 2 :)
   have q291 := HeckeWeil.Money.NormLemma.tr _ _ _ q290 (@HeckeWeil.Money.NormLemma.tr _ _ q138 (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.co _ _ q6 q62))
     (@HeckeWeil.Money.NormLemma.ticomm q7 _))
   have q292 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q212) q291
   have q295 := HeckeWeil.Money.stepTL _ _ _ q129 (HeckeWeil.Money.flipEq _ _ q132)
   have q296 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (HeckeWeil.Money.NormLemma.rr q4) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q4 99))
   have q297 := HeckeWeil.Money.Translate.r_le _ _ _ _ q296 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q298 := HeckeWeil.Money.Translate.yes _ _ q297 (@And.left _ _ (@ParamV.P_bounds u))
   have q299 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q295) q298
   have q300 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q6) (HeckeWeil.Money.DB.evenPos _ 2 q299)
   have q301 := HeckeWeil.Money.DB.mulPP _ _ q300 (scale_pos c.q)
   have q302 := HeckeWeil.Money.DB.logPosLe _ _ (HeckeWeil.Money.DB.evenPos _ 100 q295) q298
   have q304 := fun (q92 : ¬x ≤ cash c - q2 + q7) => have q288 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le x _ x q205 (HeckeWeil.Money.NormLemma.rr x)
     (@HeckeWeil.Money.NormLemma.co₂ _ _ q25 q7 q7 q76 (HeckeWeil.Money.NormLemma.rr q7))) q92) :); have q293 := (HeckeWeil.Money.protectCut _ q287 (HeckeWeil.Money.NormLemma.rr q24) (HeckeWeil.Money.NormLemma.rr q25)
     (HeckeWeil.Money.NormLemma.rr q205) (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.rr q213) q288 q289 (HeckeWeil.Money.Translate.yes _ _ q292 hm) :);
     have q294 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q7) _ _ _ (HeckeWeil.Money.Bridge.right q138) (scale_pos c.q) q293 :); have q303 := (HeckeWeil.Money.protectCut _ q201 q294
     (HeckeWeil.Money.DB.mulLogP _ _ q301) q302 (HeckeWeil.Money.DB.powLog q4 100) (Real.log_inv q6) (HeckeWeil.Money.DB.powLog (ParamV.P u) 2) :); (HeckeWeil.Money.badPair _ _ q135 q303 :)
   have q306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q5)
   let q308 := q5 * q7
   have q313 := fun (q307 : q308 < 0) (q309 : 0 ≤ q7) => have q312 := (fun (q310 : 0 ≤ q5) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q310 q309) q307 :); (HeckeWeil.Money.refuteLe _ _ q312 :)
   let q315 := t * ParamV.P u
   let q316 := q7 * q315
   let q317 := q5 * q316
   let q318 := HeckeWeil.Money.NormLemma.qp 99 0 * q317
   let q319 := HeckeWeil.Money.scale 1 q318
   let q320 := HeckeWeil.Money.scale 100 q317
   let q321 := q6 * q308
   let q322 := HeckeWeil.Money.NormLemma.qp 99 0 * q321
   let q323 := HeckeWeil.Money.scale 1 q322
   let q324 := HeckeWeil.Money.scale 100 q321
   let q325 := -q322
   let q326 := q318 + q325
   let q327 := -q326
   let q343 := Real.log q5
   let q344 := HeckeWeil.Money.scale 1 q343 + HeckeWeil.Money.scale 1 (Real.log q315)
   let q345 := HeckeWeil.Money.scale 1 (Real.log q316)
   let q346 := q345 + q154
   let q347 := HeckeWeil.Money.scale 1 (Real.log t) + q346
   let q348 := q162 + q344 + q347
   let q349 := Real.log q317
   let q350 := HeckeWeil.Money.scale 1 q349
   let q351 := Real.log q318
   let q352 := HeckeWeil.Money.scale 1 q351 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q353 := q350 + q352
   let q354 := HeckeWeil.Money.scale 1 (Real.log q308)
   let q355 := q158 + q354
   let q356 := HeckeWeil.Money.scale 1 (Real.log q321)
   let q357 := Real.log q322
   let q358 := q356 + HeckeWeil.Money.scale 1 q357
   let q359 := q355 + q358
   let q360 := q353 + q359
   let q361 := q152 + q344 + q347
   have q362 := HeckeWeil.Money.payScale 1 2 (q348 + q360) (q361 + q360) q145 (@HeckeWeil.Money.payLeft 2 _ _ _ q145 (@HeckeWeil.Money.payLeft 2 _ _ _ q145 (@HeckeWeil.Money.payLeft 2 q162 q152 _ q145 (HeckeWeil.Money.payLeaf 0 2 q145))))
   have q363 := HeckeWeil.Money.payRight _ _ _ q353 _ (@HeckeWeil.Money.payLeft 1 q355 _ q358 q149 (@HeckeWeil.Money.payLeft 1 q158 _ q354 q149 (@HeckeWeil.Money.payLeaf 1 1 q149)))
   let q365 := HeckeWeil.Money.scale 2 q149 + q354 + q358
   have q366 := HeckeWeil.Money.payLeft _ _ _ q365 _ (@HeckeWeil.Money.payLeft 1 _ q350 q352 q349 (@HeckeWeil.Money.payLeaf 0 1 q349))
   have q367 := HeckeWeil.Money.payLeft _ _ _ q347 _ (@HeckeWeil.Money.payRight 1 q344 _ q162 q343 (@HeckeWeil.Money.payLeft 1 _ _ _ q343 (@HeckeWeil.Money.payLeaf 1 1 q343)))
   let q368 := HeckeWeil.Money.scale 0 q349 + q352 + q365
   let q369 := HeckeWeil.Money.scale 2 q343 + HeckeWeil.Money.scale 1 (Real.log q315)
   let q370 := q162 + q369
   have q371 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (@HeckeWeil.Money.payLeft 1 q345 _ q154 _ (@HeckeWeil.Money.payLeaf 1 1 _))
   have q372 := HeckeWeil.Money.payLeft _ _ _ q368 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q371)
   have q373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q368 _ q367) q372
   have q377 := HeckeWeil.Money.payLeft _ _ _ q368 _ (@HeckeWeil.Money.payRight 1 q347 _ q370 q137 (@HeckeWeil.Money.payRight 1 q346 _ _ q137 (@HeckeWeil.Money.payRight 1 q154 _ q345 q137 (HeckeWeil.Money.payLeaf 1 1 q137))))
   let q378 := HeckeWeil.Money.scale 1 (Real.log t) + (q345 + HeckeWeil.Money.scale 2 q137)
   have q379 := HeckeWeil.Money.payLeft _ _ _ q378 _ (@HeckeWeil.Money.payRight 1 q369 _ q162 _ (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q380 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q377 (HeckeWeil.Money.payLeft _ _ _ q368 _ q379)
   have q386 := fun (q381 : 0 < q317) (q382 : 0 ≤ q5) => have q385 := (fun (q383 : q316 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q382 q383) q381 :); (HeckeWeil.Money.refuteLe _ _ q385 :)
   have q392 := fun (q387 : 0 ≤ q308) (q388 : 0 < q7) => have q391 := (fun (q389 : q5 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q389 q388) q387 :); (HeckeWeil.Money.refuteLt _ _ q391 :)
   have q395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q351)
   have q396 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q349) _ q395
   let q397 := q162 + (HeckeWeil.Money.scale 2 q343 + HeckeWeil.Money.scale 2 (Real.log q315)) + q378
   have q398 := HeckeWeil.Money.payRight _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q365 _ q396)
   have q399 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q400 := HeckeWeil.Money.scale 0 q351
   have q401 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q349) _ (HeckeWeil.Money.payRight _ _ _ q400 _ q399)
   have q402 := HeckeWeil.Money.payRight _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q365 _ q401)
   have q403 := HeckeWeil.Money.payLeft _ _ _ (q400 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q349)
   have q404 := HeckeWeil.Money.payRight _ _ _ q397 _ (HeckeWeil.Money.payLeft _ _ _ q365 _ q403)
   let q408 := q350 + (q400 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q409 := q408 + q365
   have q410 := HeckeWeil.Money.payLeft _ _ _ q409 _ (@HeckeWeil.Money.payRight 1 q378 _ q370 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q411 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payLeaf 0 1 q145)
   have q412 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log t) + (q345 + HeckeWeil.Money.scale 2 q137)) _ q411
   have q413 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q410 (HeckeWeil.Money.payLeft _ _ _ q409 _ q412)
   have q419 := fun (q414 : 0 < q316) (q415 : 0 ≤ q7) => have q418 := (fun (q416 : q315 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q415 q416) q414 :); (HeckeWeil.Money.refuteLe _ _ q418 :)
   let q424 := HeckeWeil.Money.scale 1 q145
   have q425 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log q315)) _ (HeckeWeil.Money.payLeaf 1 1 q343)
   let q426 := HeckeWeil.Money.scale 2 (Real.log t) + q346
   have q427 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payRight _ _ _ q424 _ q425)
   have q428 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payLeaf 1 1 q137)
   have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log t)) _ q428
   have q430 := HeckeWeil.Money.payRight _ _ _ (q424 + q369) _ q429
   have q431 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q409 _ q427) (HeckeWeil.Money.payLeft _ _ _ q409 _ q430)
   have q432 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q149) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q308))
   have q433 := HeckeWeil.Money.payRight _ _ _ q408 _ (HeckeWeil.Money.payLeft _ _ _ q358 _ q432)
   let q434 := q424 + q344 + q426
   have q440 := fun (q435 : 0 < q317) (q436 : 0 ≤ q316) => have q439 := (fun (q437 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q437 q436) q435 :); (HeckeWeil.Money.refuteLe _ _ q439 :)
   have q444 := HeckeWeil.Money.payRight _ _ _ q408 _ (@HeckeWeil.Money.payLeft 1 q355 _ q358 q149 (@HeckeWeil.Money.payLeft 1 q158 _ q354 q149 (@HeckeWeil.Money.payLeaf 1 1 q149)))
   have q445 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q434 _ q444) (HeckeWeil.Money.payRight _ _ _ q434 _ q433)
   have q446 := HeckeWeil.Money.payRight _ _ _ q408 _ (@HeckeWeil.Money.payRight 1 q358 _ q355 _ (@HeckeWeil.Money.payLeft 1 q356 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q452 := fun (q447 : 0 < q315) (q448 : 0 ≤ ParamV.P u) => have q451 := (fun (q449 : t ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q449 q448) q447 :); (HeckeWeil.Money.refuteLe _ _ q451 :)
   have q458 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q434 _ (@HeckeWeil.Money.payLeft 1 _ q408 q359 _ (@HeckeWeil.Money.payRight 1 _ _ q350 _ (HeckeWeil.Money.payRight _ _ _ q400 _ q399))))
     (HeckeWeil.Money.payRight _ _ _ q434 _ q446)
   let q459 := q350 + (q400 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   have q460 := HeckeWeil.Money.payRight _ _ _ q459 _ (@HeckeWeil.Money.payRight 1 q358 _ q355 q357 (@HeckeWeil.Money.payRight 1 _ _ q356 q357 (@HeckeWeil.Money.payLeaf 1 1 q357)))
   let q464 := q459 + (q355 + (q356 + HeckeWeil.Money.scale 2 q357))
   have q465 := HeckeWeil.Money.payLeft _ _ _ q346 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
   have q466 := HeckeWeil.Money.payRight _ _ _ (q424 + q344) _ q465
   have q467 := HeckeWeil.Money.payLeft _ _ _ q464 _ (@HeckeWeil.Money.payLeft 1 _ _ q347 q145 (@HeckeWeil.Money.payLeft 1 q424 q152 q344 q145 (@HeckeWeil.Money.payLeaf 1 1 q145)))
   have q474 := fun (q314 : q319 = q320 → q323 = q324 → q325 = q325 → q326 = q326 → q327 = q327 → x < 0 → q327 ≤ x → 0 ≤ q321 → 0 < q317) (q328 : q322 < q318) (q329 : 0 ≤ q7) (q330 : 0 ≤ ParamV.P u) (q331 : 0 < q7) (q332 : q327 ≤ x)
     (q333 : t ≤ ParamV.P u) (q334 : x < 0) (q335 : q327 = q327) (q336 : q326 = q326) (q337 : q325 = q325) (q338 : q323 = q324) (q339 : q149 = q152) (q340 : 0 ≤ q6) (q341 : q319 = q320) =>
     have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q362 (HeckeWeil.Money.payRight _ _ _ q348 _ q363) (HeckeWeil.Money.flipEq _ _ q339) :); have q473 := (fun (q342 : 0 ≤ q308) => have q374 := (q314 q341 q338 q337 q336 q335 q334 q332
     (HeckeWeil.Money.DB.mulNN _ _ q340 q342) :); have q375 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q374) :); have q376 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q348 _ q366) q373 q375 :); have q393 := (HeckeWeil.Money.protectCut _ q386 q374 (HeckeWeil.Money.protectCut _ q392 q342 q331) :); have q394 := (HeckeWeil.Money.weakenEq _ _
     (HeckeWeil.Money.DB.mulLogP _ _ q393) :); have q405 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q317) q374 :); have q406 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q405) :);
     have q407 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q402 q404) q406 :); have q420 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q419 q393 q329) :);
     have q421 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ q397 _ _ q379) q413 (HeckeWeil.Money.weakenEq _ _ q420) :); have q422 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q372 q380 q394)
     (HeckeWeil.Money.stepLL _ _ _ q407 q421) :); have q423 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q364 q376) q422 :); have q441 := (HeckeWeil.Money.protectCut _ q440 q374 (HeckeWeil.Money.relax _ _ q393) :);
     have q442 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q441 q331) :); have q443 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q431 (HeckeWeil.Money.payRight _ _ _ q434 _ q433) (HeckeWeil.Money.flipEq _ _ q442) :);
     have q453 := (HeckeWeil.Money.protectCut _ q452 (HeckeWeil.Money.protectCut _ q419 q393 q329) q330 :); have q454 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.stepTL _ _ _ q453 q333) :);
     have q455 := (HeckeWeil.Money.DB.mulPP _ _ q454 (HeckeWeil.Money.DB.mulPP _ _ q441 q331) :); have q456 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q455) :); have q457 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q445
     (HeckeWeil.Money.payRight _ _ _ q434 _ q446) q456 :); have q461 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q321) q455 :); have q462 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q461) :);
     have q463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 (HeckeWeil.Money.payRight _ _ _ q434 _ q460) q462 :); have q468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q466) q467
     (HeckeWeil.Money.DB.logPosLe _ _ q453 q333) :); have q469 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q464 q361 q357 q460) (@HeckeWeil.Money.payRight 1 _ q360 q361 q351
     (@HeckeWeil.Money.payLeft 1 q459 q353 q359 q351 (@HeckeWeil.Money.payRight 1 _ q352 q350 q351 q395))) (@HeckeWeil.Money.Bridge.cmpLt _ q322 q357 (@HeckeWeil.Money.Bridge.right q322) _ q318 q351
     (@HeckeWeil.Money.Bridge.right q318) q461 q328) :); have q470 := (HeckeWeil.Money.stepLT _ _ _ q463 (HeckeWeil.Money.stepLT _ _ _ q468 q469) :); have q471 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q443 q457) q470 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q423 q471) :) :); (HeckeWeil.Money.refuteLe _ _ q473 :)
   let q484 := HeckeWeil.Money.scale 1 q325
   let q485 := q323 + q484
   let q486 := HeckeWeil.Money.scale 1 q326
   let q487 := HeckeWeil.Money.scale 1 q327
   let q488 := q486 + q487
   let q489 := q485 + q488
   let q490 := q3 + q320
   have q491 := HeckeWeil.Money.payRight _ _ _ q490 _ (@HeckeWeil.Money.payLeft 1 _ q319 q324 q318 (@HeckeWeil.Money.payLeaf 0 1 q318))
   let q492 := HeckeWeil.Money.scale 0 q318
   let q493 := q492 + q324
   let q494 := q490 + q493 + q489
   have q495 := HeckeWeil.Money.payScale 1 1 q494 (q490 + (q319 + q324) + q489) q318 (HeckeWeil.Money.payLeft _ _ _ q489 _ q491)
   have q496 := HeckeWeil.Money.payLeft _ _ _ q489 _ (@HeckeWeil.Money.payLeft 100 q490 _ q493 q317 (@HeckeWeil.Money.payRight 100 q320 _ q3 q317 (@HeckeWeil.Money.payLeaf 100 100 q317)))
   let q497 := HeckeWeil.Money.scale 200 q317
   let q498 := q3 + q497
   let q499 := q498 + q493 + q489
   have q500 := HeckeWeil.Money.payScale 1 100 q494 q499 q317 q496
   have q502 := HeckeWeil.Money.payLeft _ _ _ q489 _ (@HeckeWeil.Money.payRight 100 _ q493 q498 q321 (@HeckeWeil.Money.payRight 100 _ q324 q492 q321 (@HeckeWeil.Money.payLeaf 0 100 q321)))
   let q503 := HeckeWeil.Money.scale 0 q321
   let q504 := q498 + (q492 + q503)
   let q505 := q504 + q489
   have q506 := HeckeWeil.Money.payScale 1 100 q505 q499 q321 q502
   have q507 := HeckeWeil.Money.payRight _ _ _ q504 _ (@HeckeWeil.Money.payLeft 1 q485 _ q488 q322 (@HeckeWeil.Money.payLeft 1 q323 _ q484 q322 (@HeckeWeil.Money.payLeaf 1 1 q322)))
   have q508 := HeckeWeil.Money.payScale 1 1 q505 (q504 + (HeckeWeil.Money.scale 2 q322 + q484 + q488)) q322 q507
   have q510 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q322) _ (HeckeWeil.Money.payLeaf 0 1 q325)
   have q511 := HeckeWeil.Money.payRight _ _ _ q504 _ (HeckeWeil.Money.payLeft _ _ _ q488 _ q510)
   let q512 := HeckeWeil.Money.scale 0 q325
   have q513 := HeckeWeil.Money.payLeft _ _ _ q512 _ (HeckeWeil.Money.payLeaf 1 1 q322)
   have q514 := HeckeWeil.Money.payRight _ _ _ q504 _ (HeckeWeil.Money.payLeft _ _ _ q488 _ q513)
   have q516 := HeckeWeil.Money.payRight _ _ _ (q323 + q512) _ (@HeckeWeil.Money.payLeft 1 _ q486 q487 q326 (@HeckeWeil.Money.payLeaf 0 1 q326))
   let q517 := HeckeWeil.Money.scale 0 q326 + q487
   have q518 := HeckeWeil.Money.payLeft _ _ _ (q323 + q512 + q517) _ (@HeckeWeil.Money.payRight 1 _ _ q498 q318 (@HeckeWeil.Money.payLeft 1 q492 q319 q503 q318 (@HeckeWeil.Money.payLeaf 0 1 q318)))
   have q519 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 (@HeckeWeil.Money.payRight 1 _ _ _ q325 (@HeckeWeil.Money.payLeft 1 _ q485 q517 q325 (@HeckeWeil.Money.payRight 1 q512 q484 q323 q325 (HeckeWeil.Money.payLeaf 0 1 q325))))
   have q522 := HeckeWeil.Money.payRight _ _ _ q485 _ (@HeckeWeil.Money.payLeft 1 _ q486 q487 q326 (@HeckeWeil.Money.payLeaf 0 1 q326))
   let q523 := q319 + q503
   let q524 := q498 + q523
   have q525 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q524 _ q522)
   have q526 := HeckeWeil.Money.payRight _ _ _ q524 _ (@HeckeWeil.Money.payRight 1 q488 _ q485 q327 (@HeckeWeil.Money.payRight 1 q487 _ q486 q327 (@HeckeWeil.Money.payLeaf 1 1 q327)))
   have q528 := HeckeWeil.Money.payLeft _ _ _ (q485 + (q486 + HeckeWeil.Money.scale 2 q327)) _ (@HeckeWeil.Money.payLeft 1 _ q498 q523 x (@HeckeWeil.Money.payLeft 1 _ q3 q497 x (HeckeWeil.Money.payLeaf 0 1 x)))
   have q529 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 x + q497 + q523 + (q485 + (q486 + HeckeWeil.Money.scale 2 q327)))
   have q531 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q497 + q523) _ (@HeckeWeil.Money.payRight 1 q488 _ q485 q327 (@HeckeWeil.Money.payRight 1 q487 _ q486 q327 (@HeckeWeil.Money.payLeaf 1 1 q327)))
   have q533 := HeckeWeil.Money.payLeft _ _ _ q489 _ (@HeckeWeil.Money.payRight 100 q523 _ q498 q321 (@HeckeWeil.Money.payRight 100 q503 q324 q319 q321 (@HeckeWeil.Money.payLeaf 0 100 q321)))
   have q535 := HeckeWeil.Money.payRight _ _ _ q3 _ (HeckeWeil.Money.payLeaf 100 100 q317)
   have q536 := HeckeWeil.Money.payLeft _ _ _ (q319 + q324) _ q535
   have q541 := fun (q475 : q319 = q320) (q476 : q323 = q324) (q477 : q325 = q325) (q478 : q326 = q326) (q479 : q327 = q327) (q480 : x < 0) (q481 : q327 ≤ x) (q482 : 0 ≤ q321) => have q501 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q495 q500
     (HeckeWeil.Money.weakenEq _ _ q475) :); have q509 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q506 q508 (HeckeWeil.Money.flipEq _ _ q476) :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q511 (HeckeWeil.Money.payNeg _ _ _ _ q514)
     (HeckeWeil.Money.weakenEq _ _ q477) :); have q520 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q504 _ q516) q519 (HeckeWeil.Money.weakenEq _ _ q478) :); have q521 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q501 q509) (HeckeWeil.Money.stepLL _ _ _ q515 q520) :); have q527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q525 q526 (HeckeWeil.Money.flipEq _ _ q479) :); have q530 := (HeckeWeil.Money.stepLT _ _ _ q527
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q528 q529 q480) :); have q532 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q531 (@HeckeWeil.Money.payLeft 1 _ q524 q489 x (@HeckeWeil.Money.payLeft 1 _ q498 q523 x (@HeckeWeil.Money.payLeft 1 _ q3 q497 x
     (HeckeWeil.Money.payLeaf 0 1 x)))) q481 :); have q534 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q533 q482 :); have q540 := (fun (q483 : q317 ≤ 0) => have q537 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q489 _ q536) (@HeckeWeil.Money.payZero 100 _) q483 :); have q538 := (HeckeWeil.Money.stepLL _ _ _ q532 (HeckeWeil.Money.stepLL _ _ _ q534 q537) :); have q539 := (HeckeWeil.Money.stepLT _ _ _ q521
     (HeckeWeil.Money.stepTL _ _ _ q530 q538) :); (HeckeWeil.Money.crash _ q539 :) :); (HeckeWeil.Money.refuteLe _ _ q540 :)
   have q548 := HeckeWeil.Money.payLeft _ _ _ (q512 + q488) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q322 (@HeckeWeil.Money.payRight 1 _ q323 q319 q322 (@HeckeWeil.Money.payLeaf 0 1 q322)))
   have q550 := HeckeWeil.Money.payRight _ _ _ q512 _ (@HeckeWeil.Money.payLeft 1 _ q486 q487 q326 (@HeckeWeil.Money.payLeaf 0 1 q326))
   let q551 := HeckeWeil.Money.scale 0 q322
   have q552 := HeckeWeil.Money.payRight _ _ _ (q3 + (q319 + q551)) _ q550
   have q553 := HeckeWeil.Money.payLeft _ _ _ (q512 + q517) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q318 (@HeckeWeil.Money.payLeft 1 q319 _ q551 q318 (@HeckeWeil.Money.payLeaf 1 1 q318)))
   have q554 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 (@HeckeWeil.Money.payRight 1 _ _ _ q325 (@HeckeWeil.Money.payLeft 1 q512 q484 q517 q325 (HeckeWeil.Money.payLeaf 0 1 q325)))
   have q556 := HeckeWeil.Money.payRight _ _ _ q484 _ (@HeckeWeil.Money.payLeft 1 _ q486 q487 q326 (@HeckeWeil.Money.payLeaf 0 1 q326))
   let q557 := HeckeWeil.Money.scale 2 q318 + q551
   let q558 := q3 + q557
   have q559 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q558 _ q556)
   have q560 := HeckeWeil.Money.payRight _ _ _ q558 _ (@HeckeWeil.Money.payRight 1 q488 _ q484 q327 (@HeckeWeil.Money.payRight 1 q487 _ q486 q327 (@HeckeWeil.Money.payLeaf 1 1 q327)))
   have q563 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q557) _ (@HeckeWeil.Money.payRight 1 q488 _ q484 q327 (@HeckeWeil.Money.payRight 1 q487 _ q486 q327 (@HeckeWeil.Money.payLeaf 1 1 q327)))
   let q565 := q484 + q488
   have q566 := HeckeWeil.Money.payLeft _ _ _ q565 _ (@HeckeWeil.Money.payRight 1 _ q557 q3 q318 (@HeckeWeil.Money.payLeft 1 q319 _ q551 q318 (@HeckeWeil.Money.payLeaf 1 1 q318)))
   have q567 := HeckeWeil.Money.payLeft _ _ _ q565 _ (@HeckeWeil.Money.payRight 1 _ _ q3 q322 (@HeckeWeil.Money.payRight 1 q551 q323 q319 q322 (@HeckeWeil.Money.payLeaf 0 1 q322)))
   have q572 := fun (q542 : q325 = q325) (q543 : q326 = q326) (q544 : q327 = q327) (q545 : x < 0) (q546 : q327 ≤ x) => have q549 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q325
     (@HeckeWeil.Money.payLeft 1 q512 q484 q488 q325 (HeckeWeil.Money.payLeaf 0 1 q325))) (HeckeWeil.Money.payNeg _ _ _ _ q548) (HeckeWeil.Money.weakenEq _ _ q542) :); have q555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q552 q554
     (HeckeWeil.Money.weakenEq _ _ q543) :); have q561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q559 q560 (HeckeWeil.Money.flipEq _ _ q544) :); have q562 := (HeckeWeil.Money.stepLL _ _ _ q549 (HeckeWeil.Money.stepLL _ _ _ q555 q561) :);
     have q564 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q563 (@HeckeWeil.Money.payLeft 1 _ q558 _ x (@HeckeWeil.Money.payLeft 1 _ q3 q557 x (HeckeWeil.Money.payLeaf 0 1 x))) q546 :); have q571 := (fun (q547 : q318 ≤ q322) =>
     have q568 := (HeckeWeil.Money.stepLL _ _ _ q564 (HeckeWeil.Money.payLe _ _ _ _ _ _ q566 q567 q547) :); have q569 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ x _ (@HeckeWeil.Money.payLeft 1 _ q558 _ x
     (@HeckeWeil.Money.payLeft 1 _ q3 q557 x (HeckeWeil.Money.payLeaf 0 1 x))) (@HeckeWeil.Money.payZero 1 _) q545) q568 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q562 q569) :) :); (HeckeWeil.Money.refuteLe _ _ q571 :)
   have q573 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q74) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (@HeckeWeil.Money.NormLemma.rr q5)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.ticomm q5 _))
   have q574 := HeckeWeil.Money.NormLemma.tr _ _ _ q573 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q74 _) (@HeckeWeil.Money.NormLemma.tiass _ q5 q74))
   have q575 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q574
   have q576 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
   have q577 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ q316 (@HeckeWeil.Money.NormLemma.tiass q7 _ t) (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ q315
     (HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.ticomm _ t)))
   have q578 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass q5 q74 t) q577
   have q579 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q576 q578
   have q580 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ t) q579
   have q581 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) q580
   have q582 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q5 _) (@HeckeWeil.Money.NormLemma.tr _ _ q321 (@HeckeWeil.Money.NormLemma.tiass q6 q7 q5) (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ q308
     (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.ticomm q7 q5)))
   have q583 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q576 q582
   have q584 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q5 _) q583
   have q585 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) q584
   have q586 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q65 q585)
   have q587 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q575 q581) q586
   have q588 := HeckeWeil.Money.NormLemma.tr _ (q75 + -q73) _ (HeckeWeil.Money.Translate.rsub q2 (cash c)) q587
   have q589 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q588)
   have q590 := HeckeWeil.Money.NormLemma.tr _ _ _ q589 (HeckeWeil.Money.NormLemma.pl0' q327)
   have q591 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rsub _ _) q590
   have q592 := HeckeWeil.Money.Translate.r_le _ _ _ _ q591 (HeckeWeil.Money.NormLemma.rr x)
   have q594 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.DB.evenNN q4 50) q298
   have q598 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
   have q599 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q5)
   have q600 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q4)
   have q606 := fun (q601 : q5 < 0) (q602 : 0 ≤ q4) => have q605 := (fun (q603 : q4 ≤ 0) => have q604 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ q602 q603) :); (HeckeWeil.Money.badPair _ _ q601 q604 :) :);
     (HeckeWeil.Money.refuteLe _ _ q605 :)
   have q607 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
   have q612 := fun (q305 : ¬0 ≤ x) => have q593 := (HeckeWeil.Money.protectCut _ q572 (HeckeWeil.Money.NormLemma.rr q325) (HeckeWeil.Money.NormLemma.rr q326) (HeckeWeil.Money.NormLemma.rr q327) (HeckeWeil.Money.refuteLe _ _ q305)
     (HeckeWeil.Money.Translate.yes _ _ q592 hx) :); have q595 := (HeckeWeil.Money.protectCut _ q474 (HeckeWeil.Money.protectCut _ q541) q593 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) q594 (scale_pos c.q)
     (HeckeWeil.Money.Translate.yes _ _ q592 hx) (And.right ht) (HeckeWeil.Money.refuteLe _ _ q305) (HeckeWeil.Money.NormLemma.rr q327) (HeckeWeil.Money.NormLemma.rr q326) (HeckeWeil.Money.NormLemma.rr q325)
     (HeckeWeil.Money.DB.mulScale 99 0 q321) (HeckeWeil.Money.DB.powLog (ParamV.P u) 2) (HeckeWeil.Money.DB.evenNN (ParamV.P u) 1) (HeckeWeil.Money.DB.mulScale 99 0 q317) :); have q596 := (HeckeWeil.Money.protectCut _ q313 q595
     (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q597 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q306 (@HeckeWeil.Money.payZero 1 _) q596 :); have q608 := (HeckeWeil.Money.Translate.unitP _ q600
     (HeckeWeil.Money.protectCut _ q606 q596 q607) :); have q609 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q4) HeckeWeil.Money.DB.onePos q608 :);
     have q610 := (HeckeWeil.Money.stepTL _ _ _ q597 (HeckeWeil.Money.payLe _ _ _ _ _ _ q598 q599 q609) :); have q611 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _)
     (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)) (@HeckeWeil.Money.flipEq _ _ Real.log_one)) q610 :); (HeckeWeil.Money.crash _ q611 :)
   have q614 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q616 := HeckeWeil.Money.NormLemma.qp 299 0 * q8
   let q617 := HeckeWeil.Money.scale 1 q616
   let q618 := HeckeWeil.Money.scale 300 q8
   let q619 := HeckeWeil.Money.scale 100 q13
   let q620 := HeckeWeil.Money.scale 100 q8
   let q621 := q5 * (ParamV.P u * q12)
   let q622 := -q621
   let q623 := HeckeWeil.Money.scale 4 q138
   let q625 := Real.log (q6 * q7)
   let q626 := q149 + q137
   let q627 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
   let q628 := Real.log (q627 ^ HeckeWeil.Money.NormLemma.qp 1000000 999999)
   let q629 := Real.log q627
   let q630 := Real.log q8
   let q631 := q343 + q625
   let q632 := Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q343
   let q633 := Real.log q616
   let q634 := Real.log (HeckeWeil.Money.NormLemma.qp 299 0) + q630
   let q635 := Real.log q145
   let q636 := HeckeWeil.Money.scale 6 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q343
   let q640 := Real.log q114
   let q647 := Real.log q108
   let q684 := HeckeWeil.Money.scale 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q114
   let q685 := q684 + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log 1)
   let q686 := HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q685
   have q687 := HeckeWeil.Money.payLeaf 0 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q145
   let q688 := HeckeWeil.Money.scale 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q5
   have q689 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ (HeckeWeil.Money.payRight _ _ _ q688 _ q687)
   let q690 := HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000070841780152578048 q343
   let q691 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q149
   let q692 := q690 + q691
   let q693 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q137
   let q694 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q625 + q693
   let q695 := q692 + q694
   let q696 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q630
   let q697 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q633
   let q698 := q696 + q697
   let q699 := q698 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q700 := q695 + q699
   have q701 := HeckeWeil.Money.payLeft _ _ _ q700 _ (HeckeWeil.Money.payLeft _ _ _ q686 _ q689)
   let q702 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q141
   let q703 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q139
   let q704 := HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q144
   let q705 := q703 + q704
   let q706 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q635
   let q707 := HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q629
   let q708 := q706 + q707
   let q709 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q628
   let q710 := HeckeWeil.Money.scale 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q113
   let q711 := q709 + q710
   let q712 := q708 + q711
   let q713 := q702 + q705 + q712
   let q714 := HeckeWeil.Money.scale 9362753425612800 q640
   let q715 := HeckeWeil.Money.scale 9362753425612800 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q714
   let q716 := HeckeWeil.Money.scale 9362753425612800 q647
   let q717 := q716 + HeckeWeil.Money.scale 9362753425612800 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q718 := q715 + q717 + (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q719 := q713 + q718
   let q720 := q688 + q162
   let q721 := HeckeWeil.Money.scale 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q720 + q686
   let q722 := q688 + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q145
   let q723 := HeckeWeil.Money.scale 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q722 + q686 + q700 + q719
   have q724 := HeckeWeil.Money.payScale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 2 (q721 + q700 + q719) q723 q145 (HeckeWeil.Money.payLeft _ _ _ q719 _ q701)
   have q725 := HeckeWeil.Money.payLeft _ _ _ q699 _ (@HeckeWeil.Money.payLeft 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q692 _ q694 q149
     (@HeckeWeil.Money.payRight 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q691 _ q690 q149
     (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q149)))
   have q726 := HeckeWeil.Money.payLeft _ _ _ q719 _ (HeckeWeil.Money.payRight _ _ _ q721 _ q725)
   have q728 := HeckeWeil.Money.payLeft _ _ _ q718 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q712 q141
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q170 q702 q705 q141
     (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q141)))
   have q729 := HeckeWeil.Money.payRight _ _ _ (q721 + (q690 + HeckeWeil.Money.scale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q149 + q694 + q699)) _ q728
   have q730 := HeckeWeil.Money.payLeft _ _ _ q699 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q694 q149
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q690 q149
     (@HeckeWeil.Money.payLeaf 629145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000028088444713734144 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q149)))
   let q731 := q170 + q705 + q712 + q718
   have q732 := HeckeWeil.Money.payLeft _ _ _ q731 _ (HeckeWeil.Money.payRight _ _ _ q721 _ q730)
   have q734 := HeckeWeil.Money.payLeaf 0 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q5
   have q735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) _ (HeckeWeil.Money.payLeft _ _ _ q162 _ q734)
   let q736 := q690 + HeckeWeil.Money.scale 629145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000028088444713734144 q149 + q694
   let q737 := q736 + q699
   have q738 := HeckeWeil.Money.payLeft _ _ _ q737 _ (HeckeWeil.Money.payLeft _ _ _ q686 _ q735)
   let q739 := q174 + q162
   let q740 := HeckeWeil.Money.scale 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1 + q739 + q686 + q737
   have q741 := HeckeWeil.Money.payScale 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 100 (q740 + q731) (q721 + q737 + q731) q5 (HeckeWeil.Money.payLeft _ _ _ q731 _ q738)
   have q742 := HeckeWeil.Money.payLeft _ _ _ q712 _ (@HeckeWeil.Money.payRight 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q705 _ q170 q144
     (@HeckeWeil.Money.payRight 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q704 _ q703 q144
     (@HeckeWeil.Money.payLeaf 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q144)))
   have q743 := HeckeWeil.Money.payRight _ _ _ q740 _ (HeckeWeil.Money.payLeft _ _ _ q718 _ q742)
   have q746 := HeckeWeil.Money.payLeaf 0 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q747 := HeckeWeil.Money.payLeft _ _ _ q686 _ (HeckeWeil.Money.payLeft _ _ _ q739 _ q746)
   let q748 := HeckeWeil.Money.scale 1677721600000000000000000000000000000000000000000000000000000000000000000000000000000000000000074902519236624384 q144
   let q749 := q170 + (q703 + q748)
   let q750 := q749 + q712
   let q751 := q750 + q718
   have q752 := HeckeWeil.Money.payLeft _ _ _ q751 _ (HeckeWeil.Money.payLeft _ _ _ q737 _ q747)
   let q753 := HeckeWeil.Money.scale 0 1 + q739
   let q754 := q753 + q686 + q737
   let q755 := q754 + q751
   have q756 := HeckeWeil.Money.payScale 9362753425612800 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q755 (q740 + q751) 1 q752
   have q757 := HeckeWeil.Money.payLeaf 9362753425612800 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q758 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q757
   have q759 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q758)
   have q760 := HeckeWeil.Money.payLeft _ _ _ q751 _ (HeckeWeil.Money.payLeft _ _ _ q737 _ q759)
   have q761 := HeckeWeil.Money.payScale 9362753425612800 1 q755 (q753 + (HeckeWeil.Money.scale 18725506851225600
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q685) + q737 + q751) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q760
   have q763 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 9362753425612800 q717 _ q715 _ (@HeckeWeil.Money.payRight 9362753425612800 _ _ q716 _ (@HeckeWeil.Money.payLeaf 9362753425612800 9362753425612800 _)))
   have q764 := HeckeWeil.Money.payRight _ _ _ q754 _ (HeckeWeil.Money.payRight _ _ _ q750 _ q763)
   have q766 := HeckeWeil.Money.payLeaf 9362753425612800 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000052116273301352448 (Real.log 1)
   have q767 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q684 _ q766)
   have q768 := HeckeWeil.Money.payLeft _ _ _ q737 _ (HeckeWeil.Money.payRight _ _ _ q753 _ q767)
   let q769 := q715 + (q716 + HeckeWeil.Money.scale 18725506851225600 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q770 := q750 + (q769 + (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q772 := HeckeWeil.Money.payLeaf 0 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q773 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ q772
   have q774 := HeckeWeil.Money.payRight _ _ _ q736 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q773)
   let q775 := q684 + HeckeWeil.Money.scale 9362753425612800 (Real.log 1)
   let q776 := q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q775)
   have q777 := HeckeWeil.Money.payLeft _ _ _ q770 _ (HeckeWeil.Money.payRight _ _ _ q776 _ q774)
   have q778 := HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q779 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q778
   have q780 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q779
   have q781 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q780)
   let q782 := q736 + (q698 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))))
   let q783 := q776 + q782
   let q784 := q750 + (q769 + (HeckeWeil.Money.scale 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   let q785 := q783 + q784
   have q786 := HeckeWeil.Money.payScale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 1 (q783 + q770) q785 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     (HeckeWeil.Money.payRight _ _ _ q783 _ q781)
   have q787 := HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248
     (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q788 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0))) _ q787
   have q789 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q788
   have q790 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q789)
   have q791 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q786 (HeckeWeil.Money.payRight _ _ _ q783 _ q790)
   have q794 := HeckeWeil.Money.payLeaf 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q795 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q794
   have q796 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q775 _ q795)
   have q797 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeft _ _ _ q782 _ q796)
   have q798 := HeckeWeil.Money.payScale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 2 q785 (q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788458291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000525397170639885588
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q775) + q782 + q784) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q797
   have q799 := HeckeWeil.Money.payLeaf 9362753425612800 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log 1)
   have q800 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788458291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000525397170639885588
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q684 _ q799)
   have q801 := HeckeWeil.Money.payLeft _ _ _ q782 _ (HeckeWeil.Money.payRight _ _ _ q753 _ q800)
   have q802 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q798 (HeckeWeil.Money.payLeft _ _ _ q784 _ q801)
   have q804 := HeckeWeil.Money.payLeaf 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q805 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q804
   have q806 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q805
   have q807 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q806)
   let q808 := q684 + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000070841780152578048 (Real.log 1)
   let q809 := q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788458291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000525397170639885588
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q808)
   let q810 := q809 + q782
   let q811 := q750 + (q769 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q812 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 1 (q810 + q811)
     (q810 + (q750 + (q769 + (HeckeWeil.Money.scale 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q810 _ q807)
   have q813 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))
   have q814 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q813
   have q815 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q814
   have q816 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q815)
   have q817 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q812 (HeckeWeil.Money.payRight _ _ _ q810 _ q816)
   have q818 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
     (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))
   have q819 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q818
   have q820 := HeckeWeil.Money.payRight _ _ _ q736 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q819)
   have q821 := HeckeWeil.Money.payLeft _ _ _ q811 _ (HeckeWeil.Money.payRight _ _ _ q809 _ q820)
   have q823 := HeckeWeil.Money.payLeaf 1812788038860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000506671540830729492 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q824 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q823
   have q825 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q824)
   let q826 := q698 + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q827 := q736 + q826
   let q828 := q750 + (q769 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q829 := HeckeWeil.Money.payLeft _ _ _ q828 _ (HeckeWeil.Money.payLeft _ _ _ q827 _ q825)
   let q830 := q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788038860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000506671540830729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q808) + q827
   let q831 := q809 + q827
   have q832 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 2 (q830 + q828) (q831 + q828) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q829
   have q833 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
   have q834 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q833
   have q835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q834
   have q836 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q835)
   have q837 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q832 (HeckeWeil.Money.payRight _ _ _ q831 _ q836)
   have q838 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q813
   have q839 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q838
   have q840 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payRight _ _ _ q769 _ q839)
   have q842 := HeckeWeil.Money.payLeaf 0 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q114
   have q843 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000070841780152578048 (Real.log 1)) _ q842
   have q844 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788038860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000506671540830729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q843
   have q845 := HeckeWeil.Money.payLeft _ _ _ q827 _ (HeckeWeil.Money.payRight _ _ _ q753 _ q844)
   let q846 := q769 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q847 := HeckeWeil.Money.payLeft _ _ _ (q750 + q846) _ q845
   have q848 := HeckeWeil.Money.payRight _ _ _ q749 _ (@HeckeWeil.Money.payRight 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q711 _ q708 q113
     (@HeckeWeil.Money.payRight 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q710 _ q709 q113
     (@HeckeWeil.Money.payLeaf 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q113)))
   let q849 := q119 + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000070841780152578048 (Real.log 1)
   let q850 := q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812788038860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000506671540830729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q849)
   have q851 := HeckeWeil.Money.payRight _ _ _ (q850 + q827) _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q848)
   have q854 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q625 + HeckeWeil.Money.scale 0 q137) _
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q691 _ q690 q149
     (@HeckeWeil.Money.payLeaf 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q149))
   have q855 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q854)
   let q856 := HeckeWeil.Money.scale 167772160000000000000000000000000000000000000000000000000000000000000000000000000000000000000007490251923662438400 q113
   let q857 := q708 + (q709 + q856)
   let q858 := q749 + q857 + q846
   have q859 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q137
   have q860 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q625) _ q859
   have q861 := HeckeWeil.Money.payRight _ _ _ (q690 + HeckeWeil.Money.scale 629145600000000000000000000000000000000000000000000000000000000000000000000000000000000000000028088444713734144 q149) _ q860
   have q862 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q861)
   have q863 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q858 _ q855) (HeckeWeil.Money.payLeft _ _ _ q858 _ q862)
   have q864 := HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q625
   have q865 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q137) _ q864
   have q866 := HeckeWeil.Money.payLeft _ _ _ q826 _ (HeckeWeil.Money.payRight _ _ _ q692 _ q865)
   have q867 := HeckeWeil.Money.payLeft _ _ _ q858 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q866)
   have q869 := HeckeWeil.Money.payLeft _ _ _ q857 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q170 q139
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q184 q703 q748 q139
     (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q139)))
   let q870 := HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q625
   let q871 := q850 + (q692 + (q870 + HeckeWeil.Money.scale 0 q137) + q826)
   have q872 := HeckeWeil.Money.payRight _ _ _ q871 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q869)
   have q873 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q141
   have q874 := HeckeWeil.Money.payLeft _ _ _ (q184 + q748) _ q873
   have q875 := HeckeWeil.Money.payLeft _ _ _ q846 _ (HeckeWeil.Money.payLeft _ _ _ q857 _ q874)
   have q876 := HeckeWeil.Money.payRight _ _ _ q850 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q826 q137
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ _ q692 q137
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q693 q870 q137 q859)))
   let q877 := q702 + (q184 + q748)
   let q878 := q877 + q857 + q846
   have q879 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q871 _ q875) (HeckeWeil.Money.payLeft _ _ _ q878 _ q876)
   have q881 := HeckeWeil.Money.payRight _ _ _ q877 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 _ _ q708 q628
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 _ q709 q856 q628
     (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q628)))
   let q882 := q850 + (q692 + (q870 + q693) + q826)
   have q883 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q881)
   let q884 := HeckeWeil.Money.scale 0 q628
   let q885 := q884 + q856
   let q886 := q877 + (q708 + q885)
   let q887 := q882 + (q886 + q846)
   have q888 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248 1000000 q887 (q882 + q878) q628 q883
   have q889 := HeckeWeil.Money.payRight _ _ _ q877 _ (@HeckeWeil.Money.payLeft 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q708 _ q885 q629
     (@HeckeWeil.Money.payRight 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q707 _ q706 q629
     (@HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q629)))
   have q890 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payLeft _ _ _ q846 _ q889)
   let q891 := q877 + (q706 + HeckeWeil.Money.scale 419430819430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000122958053453930496 q629 + q885)
   have q892 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248 1000001 q887 (q882 + (q891 + q846)) q629 q890
   have q895 := HeckeWeil.Money.payLeaf 0 9362753425612800 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q896 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q647 + HeckeWeil.Money.scale 18725506851225600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q895)
   have q897 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q896
   have q898 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payRight _ _ _ q891 _ q897)
   have q899 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 18725506851225600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 9362753425612800 q647)
   have q900 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (HeckeWeil.Money.payRight _ _ _ q715 _ q899)
   have q901 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payRight _ _ _ q891 _ q900)
   have q902 := HeckeWeil.Money.payLeaf 9362753425612800 9362753425612800 q640
   have q903 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q902
   have q904 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q647 + HeckeWeil.Money.scale 18725506851225600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q903
   have q905 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q904
   have q906 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payRight _ _ _ q891 _ q905)
   have q911 := HeckeWeil.Money.payLeft _ _ _ q826 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q692 q694 q343
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q690 q691 q343
     (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q343)))
   let q912 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 18725506851225600 q640
   let q913 := q912 + (HeckeWeil.Money.scale 0 q647 + HeckeWeil.Money.scale 18725506851225600 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q914 := q913 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q915 := q891 + q914
   have q916 := HeckeWeil.Money.payLeft _ _ _ q915 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q911)
   have q917 := HeckeWeil.Money.payRight _ _ _ q850 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q695 _ q826 q625
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q694 _ q692 q625
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q870 q693 q625 q864)))
   have q918 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q916 (HeckeWeil.Money.payLeft _ _ _ q915 _ q917)
   let q919 := HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q343 + q691 + q694
   have q920 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q696 _ q697 q630
     (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q630))
   have q921 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payRight _ _ _ q919 _ q920)
   have q923 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ q772
   have q924 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q630 + q697) _ q923
   have q925 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payRight _ _ _ q919 _ q924)
   let q926 := q886 + q914
   have q927 := HeckeWeil.Money.payLeft _ _ _
     (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q630 + q697 + (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
     (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0)))) _ (@HeckeWeil.Money.payLeft 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 _ _ q694 q343
     (@HeckeWeil.Money.payLeft 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 _ _ q691 q343
     (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q343)))
   have q928 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q927)
   have q929 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q926 _ q925) q928
   let q931 := HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000122957991974965248 q343 + q691 + q694
   have q932 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0))) _ q818
   have q933 := HeckeWeil.Money.payRight _ _ _ q931 _ (HeckeWeil.Money.payRight _ _ _ q698 _ q932)
   have q934 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payRight _ _ _ q850 _ q933)
   have q935 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q696 _ q697 q630
     (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q630))
   have q936 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payRight _ _ _ q931 _ q935)
   have q937 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q934 (HeckeWeil.Money.payLeft _ _ _ q926 _ q936)
   have q938 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q697 _ q696 q633
     (@HeckeWeil.Money.payLeaf 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q633))
   have q939 := HeckeWeil.Money.payRight _ _ _ q850 _ (HeckeWeil.Money.payRight _ _ _ q931 _ q938)
   have q942 := HeckeWeil.Money.payLeaf 1812787706470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000491831844941930496 332390400000000000000000000000000000000000000000000000000000000000000000000000000000000000000014839695888798996
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q943 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q942
   have q944 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q849 _ q943)
   let q945 := q696 + HeckeWeil.Money.scale 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096 q633 + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048
     (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q946 := q931 + q945
   have q947 := HeckeWeil.Money.payLeft _ _ _ q926 _ (HeckeWeil.Money.payLeft _ _ _ q946 _ q944)
   let q948 := q753 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1812787706470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000491831844941930496
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q849) + q946
   let q949 := q948 + q926
   have q950 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 6492 q949 (q850 + q946 + q926) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q947
   have q951 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q833
   have q952 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q951
   have q953 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payRight _ _ _ q913 _ q952)
   let q954 := q948 + (q886 + (q913 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000113595238549352448 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))
   have q955 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002285843482563 4096 q949 q954 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
     (HeckeWeil.Money.payRight _ _ _ q948 _ q953)
   have q956 := HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052116211822387200
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q957 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q956
   have q958 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q957
   have q959 := HeckeWeil.Money.payRight _ _ _ q886 _ (HeckeWeil.Money.payRight _ _ _ q913 _ q958)
   let q960 := q886 + (q913 + (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   let q961 := q948 + q960
   have q962 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012723684526950 4096 q961 q954 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     (HeckeWeil.Money.payRight _ _ _ q948 _ q959)
   have q963 := HeckeWeil.Money.payLeaf 1812787706470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000491831844941930496 973926400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242029927071642900
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q964 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q963
   have q965 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q849 _ q964)
   have q966 := HeckeWeil.Money.payLeft _ _ _ q960 _ (HeckeWeil.Money.payLeft _ _ _ q946 _ q965)
   let q967 := HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2786714106470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000733861772013573396
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q849
   let q968 := q753 + q967 + q946
   have q969 := HeckeWeil.Money.payScale 51200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012723684526950 19022 q961 (q968 + q960) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q966
   have q971 := HeckeWeil.Money.payLeaf 9362753425612800 9362753425612800 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q972 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q647) _ q971
   have q973 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (HeckeWeil.Money.payRight _ _ _ q912 _ q972)
   have q974 := HeckeWeil.Money.payRight _ _ _ q968 _ (HeckeWeil.Money.payRight _ _ _ q886 _ q973)
   have q975 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 9362753425612800 _ q717 q912 q647 (@HeckeWeil.Money.payLeft 9362753425612800 _ q716 _ q647 (HeckeWeil.Money.payLeaf 0 9362753425612800 q647)))
   have q976 := HeckeWeil.Money.payRight _ _ _ q968 _ (HeckeWeil.Money.payRight _ _ _ q886 _ q975)
   have q977 := HeckeWeil.Money.payRight _ _ _ q877 _ (@HeckeWeil.Money.payRight 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 _ q885 q708 q113
     (@HeckeWeil.Money.payRight 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q710 q856 q884 q113
     (@HeckeWeil.Money.payLeaf 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q113)))
   let q978 := q912 + q717 + (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q979 := HeckeWeil.Money.payRight _ _ _ q968 _ (HeckeWeil.Money.payLeft _ _ _ q978 _ q977)
   let q980 := q708 + (q884 + q710)
   have q981 := HeckeWeil.Money.payLeft _ _ _ (q877 + q980 + q978) _ (@HeckeWeil.Money.payLeft 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 _ _ q946 q5
     (@HeckeWeil.Money.payLeft 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q753 _ q967 q5
     (@HeckeWeil.Money.payRight 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 q739 q720 _ q5 (HeckeWeil.Money.payLeft _ _ _ q162 _ q734))))
   have q984 := HeckeWeil.Money.payLeft _ _ _ q980 _ (@HeckeWeil.Money.payRight 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 _ _ q702 q144
     (@HeckeWeil.Money.payRight 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q704 q748 q184 q144
     (@HeckeWeil.Money.payLeaf 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 838860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000037451259618312192 q144)))
   have q985 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + q720 + q967 + q946) _ (HeckeWeil.Money.payLeft _ _ _ q978 _ q984)
   let q986 := q702 + (q184 + q704)
   let q987 := q986 + q980
   let q988 := q987 + q978
   have q989 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payRight _ _ _ q688 _ q687)
   have q990 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payLeft _ _ _ q967 _ q989)
   let q992 := HeckeWeil.Money.scale 0 1 + q722
   have q993 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2786714106470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000733861772013573396
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q843
   have q994 := HeckeWeil.Money.payLeft _ _ _ q946 _ (HeckeWeil.Money.payRight _ _ _ q992 _ q993)
   let q996 := q992 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 2786714106470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000733861772013573396
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q808)
   have q997 := HeckeWeil.Money.payRight _ _ _ (q996 + q946) _ (@HeckeWeil.Money.payRight 9362753425612800 _ q978 q987 q640 (@HeckeWeil.Money.payLeft 9362753425612800 _ _ _ q640
     (@HeckeWeil.Money.payLeft 9362753425612800 _ q912 q717 q640 q903)))
   have q998 := HeckeWeil.Money.payLeft _ _ _ q945 _ (@HeckeWeil.Money.payLeft 9362753425612800 _ _ q694 q343 (@HeckeWeil.Money.payLeft 9362753425612800 _ _ q691 q343
     (@HeckeWeil.Money.payLeaf 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000122957991974965248 9362753425612800 q343)))
   let q999 := HeckeWeil.Money.scale 0 (Real.log (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) + q714 + q717 + (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q1000 := HeckeWeil.Money.payLeft _ _ _ (q987 + q999) _ (HeckeWeil.Money.payRight _ _ _ q996 _ q998)
   have q1002 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q635
   have q1003 := HeckeWeil.Money.payLeft _ _ _ (q884 + q710) _ (HeckeWeil.Money.payLeft _ _ _ q707 _ q1002)
   have q1004 := HeckeWeil.Money.payLeft _ _ _ q999 _ (HeckeWeil.Money.payRight _ _ _ q986 _ q1003)
   let q1005 := q996 + (HeckeWeil.Money.scale 419430609715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000132320745400578048 q343 + q691 + q694 + q945)
   have q1006 := HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q628
   have q1007 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q635 + q707) _ (HeckeWeil.Money.payLeft _ _ _ q710 _ q1006)
   have q1008 := HeckeWeil.Money.payLeft _ _ _ q999 _ (HeckeWeil.Money.payRight _ _ _ q986 _ q1007)
   have q1011 := HeckeWeil.Money.payLeaf 1528422906470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000364987980525573396 1258291200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000368873791488000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1012 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1011
   have q1013 := HeckeWeil.Money.payRight _ _ _ q992 _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q1012)
   let q1014 := q695 + q945
   let q1015 := q986 + (HeckeWeil.Money.scale 0 q635 + q707 + q711) + q999
   have q1016 := HeckeWeil.Money.payLeft _ _ _ q1015 _ (HeckeWeil.Money.payLeft _ _ _ q1014 _ q1013)
   let q1017 := q992 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1528422906470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000364987980525573396
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q808)
   let q1018 := q1017 + q1014
   have q1019 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 6 (q1018 + q1015) (q996 + q1014 + q1015) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1016
   have q1020 := HeckeWeil.Money.payLeft _ _ _ q945 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q692 _ q694 q343
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q690 _ q691 q343
     (@HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000070841780152578048 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 q343)))
   have q1021 := HeckeWeil.Money.payLeft _ _ _ q1015 _ (HeckeWeil.Money.payRight _ _ _ q996 _ q1020)
   have q1022 := HeckeWeil.Money.payRight _ _ _ q1018 _ (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 _ _ q999 q635
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 _ q712 q986 q635
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000061478965248000000 _ q708 q711 q635 (HeckeWeil.Money.payLeft _ _ _ q707 _ q1002))))
   have q1024 := HeckeWeil.Money.payLeaf 1528422906470400000000000000000000000000000000000000000000000000000000000000000000000000000000000000364987980525573396 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000018725629809156096
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1025 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1024
   have q1026 := HeckeWeil.Money.payRight _ _ _ q992 _ (HeckeWeil.Money.payLeft _ _ _ q808 _ q1025)
   let q1027 := q986 + q712 + q999
   have q1028 := HeckeWeil.Money.payLeft _ _ _ q1027 _ (HeckeWeil.Money.payLeft _ _ _ q700 _ q1026)
   let q1029 := q992 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1528423325900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000383713610334729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q808) + q700
   have q1030 := HeckeWeil.Money.payScale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 2 (q1017 + q700 + q1027) (q1029 + q1027) (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1028
   have q1031 := HeckeWeil.Money.payLeft _ _ _ q712 _ (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q705 q702 q139
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q184 q703 q704 q139
     (@HeckeWeil.Money.payLeaf 0 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q139)))
   have q1032 := HeckeWeil.Money.payRight _ _ _ q1029 _ (HeckeWeil.Money.payLeft _ _ _ q999 _ q1031)
   have q1033 := HeckeWeil.Money.NormLemma.tiass q5 q12 (ParamV.P u)
   have q1034 := HeckeWeil.Money.NormLemma.tr _ _ _ q1033 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q7 _)
     (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q74 q12 (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) (HeckeWeil.Money.NormLemma.ticomm q7 (ParamV.P u)))))
   have q1035 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tineg' _ _) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q1034)
   have q1040 := HeckeWeil.Money.payLeaf 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 9362753425612800 (Real.log 1)
   have q1041 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1528423325900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000383713610334729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q684 _ q1040)
   have q1042 := HeckeWeil.Money.payLeft _ _ _ q700 _ (HeckeWeil.Money.payRight _ _ _ q992 _ q1041)
   let q1043 := q713 + q999
   have q1044 := HeckeWeil.Money.payLeaf 1528423325900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000383713610334729492 18725506851225600 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1045 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1044
   have q1046 := HeckeWeil.Money.payRight _ _ _ q992 _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q1045)
   have q1047 := HeckeWeil.Money.payLeft _ _ _ q1043 _ (HeckeWeil.Money.payLeft _ _ _ q700 _ q1046)
   let q1048 := q992 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1528423325900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q685) + q700
   have q1049 := HeckeWeil.Money.payScale 9362753425612800 2 (q992 + (HeckeWeil.Money.scale 9362753425612800
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1528423325900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000383713610334729492
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q685) + q700 + q1043) (q1048 + q1043) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1047
   have q1050 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payLeft 9362753425612800 _ q715 q717 _ (HeckeWeil.Money.payLeft _ _ _ q714 _ q895))
   have q1051 := HeckeWeil.Money.payRight _ _ _ q1048 _ (HeckeWeil.Money.payRight _ _ _ q713 _ q1050)
   have q1052 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1056 := HeckeWeil.Money.payLeaf 1393357638860800000000000000000000000000000000000000000000000000000000000000000000000000000000000000402439117185955092 135065687040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1057 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9362753425612800 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1056
   have q1058 := HeckeWeil.Money.payRight _ _ _ q992 _ (HeckeWeil.Money.payLeft _ _ _ q685 _ q1057)
   have q1059 := HeckeWeil.Money.payLeft _ _ _ q719 _ (HeckeWeil.Money.payLeft _ _ _ q700 _ q1058)
   let q1060 := q992 + q686 + q700 + q719
   have q1061 := HeckeWeil.Money.payScale 13506568704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 10000 q1060 (q1048 + q719) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1059
   have q1062 := HeckeWeil.Money.payLeft _ _ _ q719 _ (@HeckeWeil.Money.payLeft 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q700 _
     (@HeckeWeil.Money.payLeft 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q992 _ q686 _
     (@HeckeWeil.Money.payLeft 93627534256128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q722 _ q746)))
   have q1063 := HeckeWeil.Money.payScale 13506568704000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 6932 q1060 q723 1 q1062
   have q1069 := fun (q615 : q617 = q618 → q22 = q619 → q21 = q620 → q10 = q10 → q15 = q15 → q17 = q17 → q213 = q213 → q622 = q622 → q8 = q621 → q616 < x → x ≤ q213 → q212 ≤ q138 → q622 ≤ q13 → 0 < q621 → q616 ≤ q623)
     (q624 : q149 = q152 → q141 = q150 → q144 = q147 → Real.log 1 = 0 → Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0) → Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 11 0) → Real.log (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0) → q113 = q114 → q625 = q626 → q139 = q142 → HeckeWeil.Money.scale 1000000 q628 = HeckeWeil.Money.scale 1000001 q629 → q630 = q631 → q629 = q632 → q633 = q634 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → HeckeWeil.Money.scale 6492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) → HeckeWeil.Money.scale 4096 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q113 ≤ q5 → q144 ≤ q145 → 0 < q114 → q635 ≤ q628 → q636 < q635 → q633 ≤ HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q139 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q637 : q636 < q635) (q638 : q635 ≤ q628) (q639 : q640 ≤ q343) (q641 : q633 = q634) (q642 : q629 = q632)
     (q643 : 0 < q616) (q644 : q630 = q631) (q645 : 0 < q621) (q646 : q640 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q647) (q648 : 0 < q114) (q649 : q139 = q142) (q650 : q625 = q626) (q651 : q144 ≤ q145) (q652 : q113 ≤ q5)
     (q653 : q113 = q114) (q654 : 0 ≤ q12) (q655 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q647)
     (q656 : HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q657 : HeckeWeil.Money.scale 6492 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) (q658 : Real.log (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (q659 : Real.log (HeckeWeil.Money.NormLemma.qp 299 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) (q660 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q661 : Real.log
     (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q662 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q663 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q664 : Real.log 1 = 0) (q665 : q212 ≤ q138)
     (q666 : x ≤ q213) (q667 : q616 < x) (q668 : q8 = q621) (q669 : q622 = q622) (q670 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q671 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q672 : q144 = q147) (q673 : q141 = q150) (q674 : q213 = q213) (q675 : q17 = q17) (q676 : q15 = q15) (q677 : q10 = q10) (q678 : q21 = q620) (q679 : q22 = q619) (q680 : q617 = q618) (q681 : q149 = q152) (q682 : @LT.lt ℝ _ 0 1) =>
     have q727 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q724 q726 (HeckeWeil.Money.flipEq _ _ q681) :); have q733 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q729 (HeckeWeil.Money.payNeg _ _ _ _ q732) (HeckeWeil.Money.weakenEq _ _ q673) :);
     have q744 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q741 q743 (HeckeWeil.Money.flipEq _ _ q672) :); have q745 := (HeckeWeil.Money.stepLL _ _ _ q727 (HeckeWeil.Money.stepLL _ _ _ q733 q744) :);
     have q762 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q756 q761 (@HeckeWeil.Money.flipEq _ _ q671) :); have q765 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q760 q764 (@HeckeWeil.Money.flipEq _ _ q670) :);
     have q771 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q770 _ q768)
     (@HeckeWeil.Money.payZero 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000052116273301352448 _) (HeckeWeil.Money.weakenEq _ _ q664) :);
     have q792 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q777 q791 (@HeckeWeil.Money.weakenEq _ _ q661) :); have q793 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q762 q765) (HeckeWeil.Money.stepLL _ _ _ q771 q792) :);
     have q803 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q783 _ q790) q802 (@HeckeWeil.Money.weakenEq _ _ q660) :); have q822 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q817 q821 (@HeckeWeil.Money.flipEq _ _ q659) :);
     have q841 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q837 (HeckeWeil.Money.payRight _ _ _ q830 _ q840) (@HeckeWeil.Money.flipEq _ _ q658) :); have q852 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q847 q851 (HeckeWeil.Money.flipEq _ _ q653) :);
     have q853 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q803 q822) (HeckeWeil.Money.stepLL _ _ _ q841 q852) :); have q868 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q863 q867 (HeckeWeil.Money.flipEq _ _ q650) :);
     have q880 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q872 q879 (HeckeWeil.Money.weakenEq _ _ q649) :); have q907 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q898 q901) q906
     (@HeckeWeil.Money.flipEq q640 _ q646) :); have q922 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q918 (HeckeWeil.Money.payLeft _ _ _ q915 _ q921) (HeckeWeil.Money.flipEq _ _ q644) :); have q930 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 _ q915 _ q629
     (@HeckeWeil.Money.payLeft 209715409715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000061479026726965248 q886 q891 q914 q629 q889)) q929 (HeckeWeil.Money.weakenEq _ _ q642) :);
     have q940 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q937 (HeckeWeil.Money.payLeft _ _ _ q926 _ q939) (HeckeWeil.Money.flipEq _ _ q641) :); have q941 := (HeckeWeil.Money.stepLL _ _ _ q922 (HeckeWeil.Money.stepLL _ _ _ q930 q940) :);
     have q970 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q950 q955 q657) (HeckeWeil.Money.payLe _ _ _ _ _ _ q962 q969 q656) :); have q982 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q974 q976 q655) (HeckeWeil.Money.payLe _ _ _ _ _ _ q979 q981 q652) :); have q983 := (HeckeWeil.Money.stepLL _ _ _ q941 (HeckeWeil.Money.stepLL _ _ _ q970 q982) :);
     have q991 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q985 (HeckeWeil.Money.payLeft _ _ _ q988 _ q990) q651 :); have q995 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 83886080000000000000000000000000000000000000000000000000000000000000000000000000000000000000003745125961831219200 _) (HeckeWeil.Money.payLeft _ _ _ q988 _ q994) q648 :);
     have q1001 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q997 q1000 q639 :); have q1009 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1005 _ q1004) (HeckeWeil.Money.payRight _ _ _ q1005 _ q1008) q638 :);
     have q1010 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q991 q995) (HeckeWeil.Money.stepLL _ _ _ q1001 q1009) :); have q1023 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1019 q1021) q1022 q637 :); have q1064 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1061 q1063 q662 :); have q1068 := (fun (q683 : 0 ≤ q5) => have q893 := (HeckeWeil.Money.DB.Same.nn
     (HeckeWeil.Money.DB.scaleSame 99 0 q5) q683 :); have q894 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q893) :); have q908 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q888 q892 q894) q907 :); have q909 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q868 q880) q908 :); have q910 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q745 q793) (HeckeWeil.Money.stepLL _ _ _ q853 q909) :); have q1036 := (HeckeWeil.Money.Lift.le _ _ _ _ _ q1035 (@HeckeWeil.Money.NormLemma.ticomm _ t) (And.left ht)
     (HeckeWeil.Money.DB.mulNN _ _ q683 q654) :); have q1037 := (q615 q680 q679 q678 q677 q676 q675 q674 q669 q668 q667 q666 q665 q1036 q645 :); have q1038 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q616) _ q623 _
     (@HeckeWeil.Money.Bridge.dyadic _ q138 q139 (HeckeWeil.Money.Bridge.right q138) 2) q643 q1037 :); have q1039 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 _ q1018 _ q633
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q700 q1014 q1017 q633
     (@HeckeWeil.Money.payRight 209715200000000000000000000000000000000000000000000000000000000000000000000000000000000000000009362814904578048 q699 q945 q695 q633 q938))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1030 q1032) q1038 :);
     have q1053 := (q624 q681 q673 q672 q664 q661 q660 q659 q658 q653 q650 q649 (HeckeWeil.Money.DB.rpQ _ 1000000 999999 q893) q644 q642 q641 q663 q657 q656 q652 q651 q648 q638 q637 q1038 :);
     have q1054 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1052 2) q682 q1053 :);
     have q1055 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1043 _ q1042) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1049 q1051) q1054 :); have q1065 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepTL _ _ _ q1023 q1039) (HeckeWeil.Money.stepLT _ _ _ q1055 q1064) :); have q1066 := (HeckeWeil.Money.stepLT _ _ _ q983 (HeckeWeil.Money.stepTT _ _ _ q1010 q1065) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q910 q1066) :) :); (HeckeWeil.Money.refuteLe _ _ q1068 :)
   let q1085 := HeckeWeil.Money.scale 400 q13
   let q1086 := HeckeWeil.Money.scale 4 q10
   let q1087 := HeckeWeil.Money.scale 4 q14 + q1086
   let q1088 := HeckeWeil.Money.scale 4 q616 + q1085 + q1087
   let q1089 := HeckeWeil.Money.scale 4 q9
   have q1090 := HeckeWeil.Money.payLeft _ _ _ q1089 _ (HeckeWeil.Money.payLeaf 0 900 q8)
   have q1091 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q1090
   let q1092 := HeckeWeil.Money.scale 4 q15
   let q1093 := HeckeWeil.Money.scale 4 q17
   let q1094 := q1092 + (q1093 + HeckeWeil.Money.scale 4 q212)
   let q1095 := HeckeWeil.Money.scale 4 q213
   let q1096 := q1095 + q623
   let q1097 := HeckeWeil.Money.scale 400 q622
   let q1098 := HeckeWeil.Money.scale 500 q621 + q1097
   let q1099 := q1096 + q1098
   let q1100 := q1094 + q1099
   have q1101 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payLeft _ _ _ q1088 _ q1091)
   let q1102 := HeckeWeil.Money.scale 0 q8
   let q1103 := HeckeWeil.Money.scale 4 x + (q1102 + q1089)
   let q1104 := q1103 + q1088 + q1100
   let q1105 := HeckeWeil.Money.scale 4 x + (HeckeWeil.Money.scale 900 q8 + q1089)
   have q1106 := HeckeWeil.Money.payScale 3 300 q1104 (q1105 + q1088 + q1100) q8 q1101
   have q1107 := HeckeWeil.Money.payRight _ _ _ q1103 _ (@HeckeWeil.Money.payLeft 3 _ _ q1087 q616 (@HeckeWeil.Money.payLeft 3 _ _ q1085 q616 (@HeckeWeil.Money.payLeaf 4 3 q616)))
   let q1108 := HeckeWeil.Money.scale 7 q616
   let q1109 := q1103 + (q1108 + q1085 + q1087) + q1100
   have q1110 := HeckeWeil.Money.payScale 3 1 q1104 q1109 q616 (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1107)
   have q1112 := HeckeWeil.Money.payRight _ _ _ q1103 _ (@HeckeWeil.Money.payLeft 400 _ _ q1087 q13 (@HeckeWeil.Money.payRight 400 _ q1085 q1108 q13 (@HeckeWeil.Money.payLeaf 0 400 q13)))
   let q1113 := HeckeWeil.Money.scale 0 q13
   let q1114 := q1108 + q1113
   let q1115 := q1114 + q1087
   let q1116 := q1103 + q1115 + q1100
   have q1117 := HeckeWeil.Money.payScale 4 100 q1116 q1109 q13 (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1112)
   have q1118 := HeckeWeil.Money.payRight _ _ _ q1103 _ (@HeckeWeil.Money.payRight 4 q1087 _ q1114 q14 (@HeckeWeil.Money.payLeft 4 _ _ q1086 q14 (@HeckeWeil.Money.payLeaf 4 4 q14)))
   let q1119 := q1114 + (HeckeWeil.Money.scale 8 q14 + q1086)
   let q1120 := q1103 + q1119 + q1100
   have q1121 := HeckeWeil.Money.payScale 4 1 q1116 q1120 q14 (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1118)
   have q1123 := HeckeWeil.Money.payRight _ _ _ q1102 _ (HeckeWeil.Money.payLeaf 0 4 q9)
   have q1124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q1123
   have q1125 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payLeft _ _ _ q1119 _ q1124)
   let q1126 := HeckeWeil.Money.scale 4 x + (q1102 + q234) + q1119 + q1100
   have q1127 := HeckeWeil.Money.payScale 4 1 q1126 q1120 q9 q1125
   have q1128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ (@HeckeWeil.Money.payLeft 400 q1102 _ q234 q8 (@HeckeWeil.Money.payLeaf 0 400 q8))
   have q1129 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payLeft _ _ _ q1119 _ q1128)
   let q1130 := HeckeWeil.Money.scale 400 q8
   have q1131 := HeckeWeil.Money.payScale 4 100 q1126 (HeckeWeil.Money.scale 4 x + (q1130 + q234) + q1119 + q1100) q8 q1129
   have q1134 := HeckeWeil.Money.payRight _ _ _ q1130 _ (HeckeWeil.Money.payLeaf 0 4 q9)
   have q1135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q1134
   have q1136 := HeckeWeil.Money.payLeft _ _ _ q1100 _ (HeckeWeil.Money.payLeft _ _ _ q1119 _ q1135)
   let q1137 := HeckeWeil.Money.scale 4 x + (q1130 + q1089)
   have q1138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q14) _ (HeckeWeil.Money.payLeaf 4 4 q10)
   have q1139 := HeckeWeil.Money.payRight _ _ _ q1137 _ (HeckeWeil.Money.payRight _ _ _ q1114 _ q1138)
   have q1141 := HeckeWeil.Money.payRight _ _ _ q1137 _ (@HeckeWeil.Money.payRight 4 q1087 _ q1114 q14 (@HeckeWeil.Money.payLeft 4 _ _ q1086 q14 (@HeckeWeil.Money.payLeaf 4 4 q14)))
   have q1142 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1141) (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1139)
   let q1143 := q1137 + q1115
   have q1144 := HeckeWeil.Money.payRight _ _ _ q1143 _ (@HeckeWeil.Money.payLeft 4 q1094 _ q1099 q15 (@HeckeWeil.Money.payLeft 4 q1092 _ _ q15 (@HeckeWeil.Money.payLeaf 4 4 q15)))
   have q1146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q212) _ (HeckeWeil.Money.payLeaf 0 4 q17)
   have q1147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q15) _ q1146
   have q1148 := HeckeWeil.Money.payRight _ _ _ q1143 _ (HeckeWeil.Money.payLeft _ _ _ q1099 _ q1147)
   have q1149 := HeckeWeil.Money.payLeft _ _ _ (q260 + HeckeWeil.Money.scale 4 q212) _ (HeckeWeil.Money.payLeaf 4 4 q15)
   have q1150 := HeckeWeil.Money.payRight _ _ _ q1143 _ (HeckeWeil.Money.payLeft _ _ _ q1099 _ q1149)
   have q1152 := HeckeWeil.Money.payRight _ _ _ (q1092 + (q260 + HeckeWeil.Money.scale 4 q212)) _ (@HeckeWeil.Money.payLeft 4 _ q1096 q1098 q213 (@HeckeWeil.Money.payLeft 4 q267 q1095 q623 q213 (@HeckeWeil.Money.payLeaf 0 4 q213)))
   let q1153 := q267 + q623
   let q1154 := q1153 + q1098
   have q1155 := HeckeWeil.Money.payLeft _ _ _ q1154 _ (@HeckeWeil.Money.payRight 4 _ _ q1092 q212 (@HeckeWeil.Money.payRight 4 _ _ q1093 q212 (@HeckeWeil.Money.payLeaf 4 4 q212)))
   have q1156 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ q1143 q17 (@HeckeWeil.Money.payLeft 4 _ q1094 _ q17 (@HeckeWeil.Money.payRight 4 _ _ q1092 q17 q1146))) (HeckeWeil.Money.payRight _ _ _ q1143 _ q1155)
   let q1159 := q1092 + (q1093 + HeckeWeil.Money.scale 8 q212)
   have q1160 := HeckeWeil.Money.payRight _ _ _ q1159 _ (@HeckeWeil.Money.payRight 400 q1098 _ q1153 q621 (@HeckeWeil.Money.payLeft 400 _ _ q1097 q621 (@HeckeWeil.Money.payLeaf 500 400 q621)))
   have q1161 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1143 _ q1160)
   have q1162 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 900 q621) _ (HeckeWeil.Money.payLeaf 400 400 q622)
   have q1163 := HeckeWeil.Money.payRight _ _ _ q1159 _ (HeckeWeil.Money.payRight _ _ _ q1153 _ q1162)
   have q1165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 800 q622) _ (HeckeWeil.Money.payLeaf 400 500 q621)
   have q1166 := HeckeWeil.Money.payRight _ _ _ q1159 _ (HeckeWeil.Money.payRight _ _ _ q1153 _ q1165)
   have q1167 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ (@HeckeWeil.Money.payLeft 500 q1130 _ q1089 q8 (@HeckeWeil.Money.payLeaf 400 500 q8))
   let q1168 := HeckeWeil.Money.scale 400 q621
   let q1169 := q1168 + HeckeWeil.Money.scale 800 q622
   let q1170 := q1159 + (q1153 + q1169)
   have q1171 := HeckeWeil.Money.payLeft _ _ _ q1170 _ (HeckeWeil.Money.payLeft _ _ _ q1115 _ q1167)
   have q1173 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payLeft 4 _ q1114 q1087 q616 (@HeckeWeil.Money.payLeft 4 _ q1108 q1113 q616 (@HeckeWeil.Money.payLeaf 3 4 q616)))
   let q1174 := HeckeWeil.Money.scale 3 q616
   have q1175 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 900 q8 + q1089) _ (HeckeWeil.Money.payLeaf 4 4 x)
   have q1176 := HeckeWeil.Money.payLeft _ _ _ (q1174 + q1113 + q1087) _ q1175
   have q1178 := HeckeWeil.Money.payLeft _ _ _ q623 _ (HeckeWeil.Money.payLeaf 0 4 q213)
   have q1179 := HeckeWeil.Money.payRight _ _ _ q1159 _ (HeckeWeil.Money.payLeft _ _ _ q1169 _ q1178)
   let q1180 := q1105 + (q1174 + q1113 + q1087)
   have q1183 := HeckeWeil.Money.payLeft _ _ _ (q1096 + q1169) _ (@HeckeWeil.Money.payRight 4 _ _ q1092 q212 (@HeckeWeil.Money.payRight 4 _ _ q1093 q212 (@HeckeWeil.Money.payLeaf 4 4 q212)))
   have q1184 := HeckeWeil.Money.payRight _ _ _ q1094 _ (@HeckeWeil.Money.payLeft 4 q1096 _ q1169 q138 (@HeckeWeil.Money.payRight 4 q623 _ q1095 q138 (@HeckeWeil.Money.payLeaf 4 4 q138)))
   let q1186 := q1095 + HeckeWeil.Money.scale 8 q138
   have q1187 := HeckeWeil.Money.payRight _ _ _ q1186 _ (@HeckeWeil.Money.payRight 400 q1097 _ q1168 q622 (HeckeWeil.Money.payLeaf 400 400 q622))
   have q1188 := HeckeWeil.Money.payRight _ _ _ q1180 _ (HeckeWeil.Money.payRight _ _ _ q1094 _ q1187)
   have q1189 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payLeft 400 _ _ q1087 q13 (@HeckeWeil.Money.payRight 400 q1113 q1085 q1174 q13 (@HeckeWeil.Money.payLeaf 0 400 q13)))
   have q1190 := HeckeWeil.Money.payLeft _ _ _ (q1094 + (q1186 + (q1168 + q1097))) _ q1189
   have q1192 := HeckeWeil.Money.payRight _ _ _ q1094 _ (@HeckeWeil.Money.payRight 100 _ q1098 q1186 q621 (@HeckeWeil.Money.payLeft 100 q1168 _ q1097 q621 (@HeckeWeil.Money.payLeaf 400 100 q621)))
   let q1193 := q1105 + (q1174 + q1085 + q1087)
   have q1195 := HeckeWeil.Money.payLeft _ _ _ q1098 _ (@HeckeWeil.Money.payRight 4 q623 _ q1095 q138 (@HeckeWeil.Money.payLeaf 4 4 q138))
   have q1196 := HeckeWeil.Money.payRight _ _ _ q1193 _ (HeckeWeil.Money.payRight _ _ _ q1094 _ q1195)
   have q1197 := HeckeWeil.Money.payScale 1 4 (q1193 + q1100) (q1193 + (q1094 + (q1186 + q1098))) q138 q1196
   have q1198 := HeckeWeil.Money.payRight _ _ _ q1105 _ (@HeckeWeil.Money.payLeft 1 _ _ q1087 q616 (@HeckeWeil.Money.payLeft 1 q1174 _ q1085 q616 (@HeckeWeil.Money.payLeaf 3 1 q616)))
   have q1203 := fun (q1070 : q617 = q618) (q1071 : q22 = q619) (q1072 : q21 = q620) (q1073 : q10 = q10) (q1074 : q15 = q15) (q1075 : q17 = q17) (q1076 : q213 = q213) (q1077 : q622 = q622) (q1078 : q8 = q621) (q1079 : q616 < x)
     (q1080 : x ≤ q213) (q1081 : q212 ≤ q138) (q1082 : q622 ≤ q13) (q1083 : 0 < q621) => have q1111 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1106 q1110 (HeckeWeil.Money.flipEq _ _ q1070) :);
     have q1122 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1117 q1121 (HeckeWeil.Money.flipEq _ _ q1071) :); have q1132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1127 q1131 (HeckeWeil.Money.weakenEq _ _ q1072) :);
     have q1133 := (HeckeWeil.Money.stepLL _ _ _ q1111 (HeckeWeil.Money.stepLL _ _ _ q1122 q1132) :); have q1140 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q1136) (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1139)
     (HeckeWeil.Money.flipEq _ _ q1073) :); have q1145 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1142 q1144 (HeckeWeil.Money.flipEq _ _ q1074) :); have q1151 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1148 (HeckeWeil.Money.payNeg _ _ _ _ q1150)
     (HeckeWeil.Money.weakenEq _ _ q1075) :); have q1157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1143 _ q1152) q1156 (HeckeWeil.Money.weakenEq _ _ q1076) :); have q1158 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1140 q1145) (HeckeWeil.Money.stepLL _ _ _ q1151 q1157) :); have q1164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1161 (HeckeWeil.Money.payRight _ _ _ q1143 _ q1163) (HeckeWeil.Money.flipEq _ _ q1077) :);
     have q1172 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1143 _ q1166) q1171 (HeckeWeil.Money.flipEq _ _ q1078) :); have q1177 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1170 _ q1173)
     (HeckeWeil.Money.payLeft _ _ _ q1170 _ q1176) q1079 :); have q1181 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1170 _ q1176) (HeckeWeil.Money.payRight _ _ _ q1180 _ q1179) q1080 :);
     have q1182 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1164 q1172) (HeckeWeil.Money.stepTL _ _ _ q1177 q1181) :); have q1185 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1180 _ q1183)
     (HeckeWeil.Money.payRight _ _ _ q1180 _ q1184) q1081 :); have q1191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1188 q1190 q1082 :); have q1194 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _)
     (HeckeWeil.Money.payRight _ _ _ q1193 _ q1192) q1083 :); have q1202 := (fun (q1084 : q623 < q616) => have q1199 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1197 (HeckeWeil.Money.payLeft _ _ _ q1100 _ q1198) q1084 :);
     have q1200 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1185 q1191) (HeckeWeil.Money.stepTT _ _ _ q1194 q1199) :); have q1201 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1133 q1158)
     (HeckeWeil.Money.stepTT _ _ _ q1182 q1200) :); (HeckeWeil.Money.crash _ q1201 :) :); (HeckeWeil.Money.refuteLt _ _ q1202 :)
   let q1229 := HeckeWeil.Money.scale 2419916800 q114
   let q1230 := q1229 + HeckeWeil.Money.scale 6049798049792 (Real.log 1)
   let q1231 := HeckeWeil.Money.scale 42393436949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230
   have q1232 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2419916800 q5) _ (HeckeWeil.Money.payLeaf 0 24199168 q145)
   have q1233 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523665815225 1) _ q1232
   let q1234 := HeckeWeil.Money.scale 6049798049792 q343
   let q1235 := HeckeWeil.Money.scale 6049792 q625
   let q1236 := HeckeWeil.Money.scale 12099584 q149 + q1235
   let q1237 := q1234 + q1236
   let q1238 := HeckeWeil.Money.scale 6049792 q137
   let q1239 := HeckeWeil.Money.scale 6049792 q630
   let q1240 := HeckeWeil.Money.scale 6049792 q633
   let q1241 := q1239 + q1240
   let q1242 := q1238 + q1241
   let q1243 := q1237 + q1242
   have q1244 := HeckeWeil.Money.payLeft _ _ _ q1243 _ (HeckeWeil.Money.payLeft _ _ _ q1231 _ q1233)
   let q1245 := HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 6049792 q141
   let q1246 := HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q1245
   let q1247 := HeckeWeil.Money.scale 6049792 q139
   let q1248 := HeckeWeil.Money.scale 24199168 q144
   let q1249 := q1248 + HeckeWeil.Money.scale 6049792000000 q635
   let q1250 := q1247 + q1249
   let q1251 := HeckeWeil.Money.scale 6049798049792 q629
   let q1252 := HeckeWeil.Money.scale 6049792000000 q628
   let q1253 := HeckeWeil.Money.scale 2419916800 q113
   let q1254 := q1251 + (q1252 + q1253)
   let q1255 := q1254 + (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q1256 := q1246 + q1250 + q1255
   let q1257 := HeckeWeil.Money.scale 2419916800 q5 + q162
   let q1258 := HeckeWeil.Money.scale 1523665815225 1 + q1257 + q1231
   let q1259 := HeckeWeil.Money.scale 2419916800 q5 + HeckeWeil.Money.scale 24199168 q145
   have q1260 := HeckeWeil.Money.payScale 12099584 2 (q1258 + q1243 + q1256) (HeckeWeil.Money.scale 1523665815225 1 + q1259 + q1231 + q1243 + q1256) q145 (HeckeWeil.Money.payLeft _ _ _ q1256 _ q1244)
   have q1261 := HeckeWeil.Money.payLeft _ _ _ q1242 _ (@HeckeWeil.Money.payRight 12099584 q1236 _ q1234 q149 (@HeckeWeil.Money.payLeft 12099584 _ _ q1235 q149 (@HeckeWeil.Money.payLeaf 12099584 12099584 q149)))
   have q1262 := HeckeWeil.Money.payLeft _ _ _ q1256 _ (HeckeWeil.Money.payRight _ _ _ q1258 _ q1261)
   have q1264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 6049792 q141)
   have q1265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ q1264
   have q1266 := HeckeWeil.Money.payLeft _ _ _ q1255 _ (HeckeWeil.Money.payLeft _ _ _ q1250 _ q1265)
   have q1267 := HeckeWeil.Money.payRight _ _ _ (q1258 + (q1234 + (HeckeWeil.Money.scale 24199168 q149 + q1235) + q1242)) _ q1266
   have q1268 := HeckeWeil.Money.payLeft _ _ _ q1242 _ (@HeckeWeil.Money.payRight 6049792 _ _ q1234 q149 (@HeckeWeil.Money.payLeft 6049792 _ _ q1235 q149 (@HeckeWeil.Money.payLeaf 18149376 6049792 q149)))
   let q1269 := HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q170)
   let q1270 := q1269 + q1250 + q1255
   have q1271 := HeckeWeil.Money.payLeft _ _ _ q1270 _ (HeckeWeil.Money.payRight _ _ _ q1258 _ q1268)
   have q1273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1523665815225 1) _ (@HeckeWeil.Money.payLeft 2419916800 q174 _ q162 q5 (@HeckeWeil.Money.payLeaf 0 2419916800 q5))
   let q1274 := q1234 + (HeckeWeil.Money.scale 18149376 q149 + q1235) + q1242
   have q1275 := HeckeWeil.Money.payLeft _ _ _ q1274 _ (HeckeWeil.Money.payLeft _ _ _ q1231 _ q1273)
   let q1276 := HeckeWeil.Money.scale 1523665815225 1 + q739
   let q1277 := q1276 + q1231 + q1274
   have q1278 := HeckeWeil.Money.payScale 24199168 100 (q1277 + q1270) (q1258 + q1274 + q1270) q5 (HeckeWeil.Money.payLeft _ _ _ q1270 _ q1275)
   have q1279 := HeckeWeil.Money.payRight _ _ _ q1269 _ (@HeckeWeil.Money.payRight 24199168 q1249 _ q1247 q144 (@HeckeWeil.Money.payLeft 24199168 q1248 _ _ q144 (@HeckeWeil.Money.payLeaf 24199168 24199168 q144)))
   have q1280 := HeckeWeil.Money.payRight _ _ _ q1277 _ (HeckeWeil.Money.payLeft _ _ _ q1255 _ q1279)
   have q1283 := HeckeWeil.Money.payLeaf 0 6049798049792 (Real.log 1)
   have q1284 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 42393436949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q1229 _ q1283)
   have q1285 := HeckeWeil.Money.payLeft _ _ _ q1274 _ (HeckeWeil.Money.payRight _ _ _ q1276 _ q1284)
   let q1286 := HeckeWeil.Money.scale 48398336 q144 + HeckeWeil.Money.scale 6049792000000 q635
   let q1287 := q1247 + q1286
   have q1288 := HeckeWeil.Money.payLeft _ _ _ (q1269 + q1287 + q1255) _ q1285
   have q1290 := HeckeWeil.Money.payLeaf 0 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q1291 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ (HeckeWeil.Money.payLeft _ _ _ q170 _ q1290)
   have q1292 := HeckeWeil.Money.payLeft _ _ _ q1255 _ (HeckeWeil.Money.payLeft _ _ _ q1287 _ q1291)
   let q1293 := q1229 + HeckeWeil.Money.scale 0 (Real.log 1)
   let q1294 := q1276 + (HeckeWeil.Money.scale 42393436949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1293) + q1274
   have q1295 := HeckeWeil.Money.payLeaf 6049798049792 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q1296 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1295
   have q1297 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1296
   let q1298 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + q170
   let q1299 := HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q1298 + q1287
   have q1300 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1297)
   let q1301 := q1299 + (q1254 + (HeckeWeil.Money.scale 12099596099584 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792
     (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   let q1302 := q1294 + q1301
   have q1303 := HeckeWeil.Money.payScale 6049798049792 1 (q1294 + (q1299 + q1255)) q1302 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1294 _ q1300)
   have q1304 := HeckeWeil.Money.payLeaf 6049798049792 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q1305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099596099584 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1304
   have q1306 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1305
   have q1307 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1306)
   have q1308 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1303 (HeckeWeil.Money.payRight _ _ _ q1294 _ q1307)
   have q1310 := HeckeWeil.Money.payLeaf 42393436949168 12099596099584 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1311 := HeckeWeil.Money.payRight _ _ _ q1276 _ (HeckeWeil.Money.payLeft _ _ _ q1293 _ q1310)
   have q1312 := HeckeWeil.Money.payLeft _ _ _ q1301 _ (HeckeWeil.Money.payLeft _ _ _ q1274 _ q1311)
   have q1313 := HeckeWeil.Money.payScale 6049798049792 2 q1302 (q1276 + (HeckeWeil.Money.scale 54493033048752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1293) + q1274 + q1301) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1312
   have q1314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 54493033048752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q1229 _ q1283)
   have q1315 := HeckeWeil.Money.payLeft _ _ _ q1274 _ (HeckeWeil.Money.payRight _ _ _ q1276 _ q1314)
   have q1316 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1313 (HeckeWeil.Money.payLeft _ _ _ q1301 _ q1315)
   have q1319 := HeckeWeil.Money.payLeaf 12099590049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q1320 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1319
   have q1321 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1320
   have q1322 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1321)
   let q1323 := q1276 + (HeckeWeil.Money.scale 54493033048752 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230) + q1274
   let q1324 := q1254 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q1325 := HeckeWeil.Money.payScale 6049792 1 (q1323 + (q1299 + q1324)) (q1323 + (q1299 + (q1254 + (HeckeWeil.Money.scale 12099596099584 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1323 _ q1322)
   have q1326 := HeckeWeil.Money.payLeaf 0 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))
   have q1327 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1326
   have q1328 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099596099584 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1327
   have q1329 := HeckeWeil.Money.payRight _ _ _ q1299 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1328)
   have q1330 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1325 (HeckeWeil.Money.payRight _ _ _ q1323 _ q1329)
   have q1331 := HeckeWeil.Money.payLeaf 6049792 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))
   have q1332 := HeckeWeil.Money.payLeft _ _ _ q1287 _ (HeckeWeil.Money.payLeft _ _ _ q1298 _ q1331)
   have q1333 := HeckeWeil.Money.payRight _ _ _ q1323 _ (HeckeWeil.Money.payLeft _ _ _ q1324 _ q1332)
   have q1335 := HeckeWeil.Money.payLeaf 54493020949168 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1336 := HeckeWeil.Money.payRight _ _ _ q1276 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1335)
   let q1337 := HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q1298 + q1287
   let q1338 := q1337 + (q1254 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q1339 := HeckeWeil.Money.payLeft _ _ _ q1338 _ (HeckeWeil.Money.payLeft _ _ _ q1274 _ q1336)
   let q1340 := q1276 + (HeckeWeil.Money.scale 54493020949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230) + q1274
   have q1341 := HeckeWeil.Money.payScale 6049792 2 (q1340 + q1338) (q1323 + q1338) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1339
   have q1342 := HeckeWeil.Money.payLeaf 0 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
   have q1343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q1342
   have q1344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1343
   have q1345 := HeckeWeil.Money.payRight _ _ _ q1337 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1344)
   have q1346 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1341 (HeckeWeil.Money.payRight _ _ _ q1323 _ q1345)
   have q1347 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1326
   have q1348 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1347
   have q1349 := HeckeWeil.Money.payRight _ _ _ q1337 _ (HeckeWeil.Money.payRight _ _ _ q1254 _ q1348)
   have q1351 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 2419916800 q114)
   have q1352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 54493020949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1351
   have q1353 := HeckeWeil.Money.payLeft _ _ _ q1274 _ (HeckeWeil.Money.payRight _ _ _ q1276 _ q1352)
   have q1354 := HeckeWeil.Money.payLeft _ _ _ (q1337 + (q1254 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))) _ q1353
   have q1355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 2419916800 _ _ q1251 q113 (@HeckeWeil.Money.payRight 2419916800 q1253 _ q1252 q113 (@HeckeWeil.Money.payLeaf 2419916800 2419916800 q113)))
   let q1356 := q119 + HeckeWeil.Money.scale 6049798049792 (Real.log 1)
   let q1357 := HeckeWeil.Money.scale 54493020949168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1356
   let q1358 := q1276 + q1357
   have q1359 := HeckeWeil.Money.payRight _ _ _ (q1358 + q1274) _ (HeckeWeil.Money.payRight _ _ _ q1337 _ q1355)
   let q1362 := HeckeWeil.Money.scale 0 q137 + q1241
   have q1363 := HeckeWeil.Money.payLeft _ _ _ q1362 _ (@HeckeWeil.Money.payRight 6049792 q1236 _ q1234 q149 (@HeckeWeil.Money.payLeft 6049792 _ _ q1235 q149 (@HeckeWeil.Money.payLeaf 12099584 6049792 q149)))
   let q1364 := HeckeWeil.Money.scale 4839833600 q113
   let q1365 := q1251 + (q1252 + q1364) + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q1366 := q1337 + q1365
   have q1367 := HeckeWeil.Money.payLeft _ _ _ q1366 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1363)
   have q1368 := HeckeWeil.Money.payLeft _ _ _ q1241 _ (HeckeWeil.Money.payLeaf 0 6049792 q137)
   have q1369 := HeckeWeil.Money.payRight _ _ _ (q1234 + (HeckeWeil.Money.scale 18149376 q149 + q1235)) _ q1368
   have q1370 := HeckeWeil.Money.payLeft _ _ _ q1366 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1369)
   have q1371 := HeckeWeil.Money.payLeft _ _ _ q1362 _ (@HeckeWeil.Money.payRight 6049792 q1236 _ q1234 q625 (@HeckeWeil.Money.payRight 6049792 q1235 _ _ q625 (@HeckeWeil.Money.payLeaf 6049792 6049792 q625)))
   have q1372 := HeckeWeil.Money.payLeft _ _ _ q1366 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1371)
   have q1374 := HeckeWeil.Money.payLeft _ _ _ q1286 _ (HeckeWeil.Money.payLeaf 0 6049792 q139)
   have q1375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q1298) _ q1374
   let q1376 := q1234 + (HeckeWeil.Money.scale 12099584 q149 + HeckeWeil.Money.scale 12099584 q625)
   let q1377 := q1358 + (q1376 + q1362)
   have q1378 := HeckeWeil.Money.payRight _ _ _ q1377 _ (HeckeWeil.Money.payLeft _ _ _ q1365 _ q1375)
   let q1379 := q184 + q1286
   have q1380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 6049792 q141)
   have q1381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ q1380
   have q1382 := HeckeWeil.Money.payLeft _ _ _ q1365 _ (HeckeWeil.Money.payLeft _ _ _ q1379 _ q1381)
   have q1383 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1377 _ q1382) (@HeckeWeil.Money.payLeft 6049792 q1377 _ _ q137 (@HeckeWeil.Money.payRight 6049792 _ _ q1358 q137
     (@HeckeWeil.Money.payRight 6049792 q1362 q1242 q1376 q137 q1368)))
   have q1385 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 6049792000000 _ _ q1251 q628 (@HeckeWeil.Money.payLeft 6049792000000 q884 q1252 q1364 q628 (@HeckeWeil.Money.payLeaf 0 6049792000000 q628)))
   let q1386 := HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)) + HeckeWeil.Money.scale 6049792 q141) + q1379
   let q1387 := q1358 + (q1376 + q1242)
   have q1388 := HeckeWeil.Money.payRight _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q1386 _ q1385)
   let q1389 := q884 + q1364
   let q1390 := q1251 + q1389
   let q1391 := q1390 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q1392 := q1387 + (q1386 + q1391)
   let q1393 := q1386 + q1365
   have q1394 := HeckeWeil.Money.payScale 6049792 1000000 q1392 (q1387 + q1393) q628 q1388
   have q1395 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payLeft 6049798049792 q1251 _ q1389 q629 (@HeckeWeil.Money.payLeaf 6049798049792 6049798049792 q629))
   have q1396 := HeckeWeil.Money.payRight _ _ _ q1387 _ (HeckeWeil.Money.payRight _ _ _ q1386 _ q1395)
   let q1397 := q1386 + (HeckeWeil.Money.scale 12099596099584 q629 + q1389 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q1398 := HeckeWeil.Money.payScale 6049792 1000001 q1392 (q1387 + q1397) q629 q1396
   have q1402 := HeckeWeil.Money.payRight _ _ _ q1358 _ (@HeckeWeil.Money.payLeft 6049792 _ q1237 q1242 q343 (@HeckeWeil.Money.payLeft 6049792 _ q1234 q1236 q343 (@HeckeWeil.Money.payLeaf 6049792000000 6049792 q343)))
   have q1403 := HeckeWeil.Money.payLeft _ _ _ q1242 _ (@HeckeWeil.Money.payRight 6049792 q1236 _ q1234 q625 (@HeckeWeil.Money.payRight 6049792 q1235 _ _ q625 (@HeckeWeil.Money.payLeaf 6049792 6049792 q625)))
   have q1404 := HeckeWeil.Money.payLeft _ _ _ q1397 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1403)
   have q1405 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1397 _ q1402) q1404
   let q1406 := HeckeWeil.Money.scale 6049792000000 q343 + q1236
   have q1407 := HeckeWeil.Money.payRight _ _ _ q1406 _ (@HeckeWeil.Money.payRight 6049792 q1241 _ q1238 q630 (@HeckeWeil.Money.payLeft 6049792 q1239 _ q1240 q630 (@HeckeWeil.Money.payLeaf 6049792 6049792 q630)))
   have q1408 := HeckeWeil.Money.payLeft _ _ _ q1397 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1407)
   have q1410 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 q141) _ q1290
   have q1411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ q1410
   have q1412 := HeckeWeil.Money.payLeft _ _ _ q1391 _ (HeckeWeil.Money.payLeft _ _ _ q1379 _ q1411)
   have q1413 := HeckeWeil.Money.payRight _ _ _ (q1358 + (q1406 + (q1238 + (HeckeWeil.Money.scale 12099584 q630 + q1240)))) _ q1412
   have q1414 := HeckeWeil.Money.payLeft _ _ _ (q1238 + (HeckeWeil.Money.scale 12099584 q630 + q1240)) _ (@HeckeWeil.Money.payLeft 6049798049792 _ _ q1236 q343 (@HeckeWeil.Money.payLeaf 6049792000000 6049798049792 q343))
   let q1415 := HeckeWeil.Money.scale 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q1245 + q1379 + q1391
   have q1416 := HeckeWeil.Money.payLeft _ _ _ q1415 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1414)
   let q1418 := HeckeWeil.Money.scale 12099590049792 q343 + q1236
   have q1419 := HeckeWeil.Money.payRight _ _ _ (q1358 + (q1418 + q1242)) _ (@HeckeWeil.Money.payLeft 6049792 _ _ q1391 _ (@HeckeWeil.Money.payLeft 6049792 q1246 _ q1379 _ (@HeckeWeil.Money.payLeft 6049792 _ _ q1245 _ q1331)))
   have q1420 := HeckeWeil.Money.payRight _ _ _ q1418 _ (@HeckeWeil.Money.payRight 6049792 q1241 _ q1238 q630 (@HeckeWeil.Money.payLeft 6049792 q1239 _ q1240 q630 (@HeckeWeil.Money.payLeaf 6049792 6049792 q630)))
   have q1421 := HeckeWeil.Money.payLeft _ _ _ q1415 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1420)
   have q1422 := HeckeWeil.Money.payRight _ _ _ q1418 _ (@HeckeWeil.Money.payRight 6049792 q1241 _ q1238 q633 (@HeckeWeil.Money.payRight 6049792 q1240 _ q1239 q633 (@HeckeWeil.Money.payLeaf 6049792 6049792 q633)))
   let q1423 := q1246 + q1379
   let q1424 := q1423 + q1391
   have q1425 := HeckeWeil.Money.payLeft _ _ _ q1424 _ (HeckeWeil.Money.payRight _ _ _ q1358 _ q1422)
   have q1428 := HeckeWeil.Money.payLeft _ _ _ q739 _ (HeckeWeil.Money.payLeaf 0 1523665815225 1)
   let q1429 := q1238 + (q1239 + HeckeWeil.Money.scale 12099584 q633)
   let q1430 := q1418 + q1429
   have q1431 := HeckeWeil.Money.payLeft _ _ _ q1430 _ (HeckeWeil.Money.payLeft _ _ _ q1357 _ q1428)
   let q1432 := q753 + q1357 + q1430 + q1424
   have q1433 := HeckeWeil.Money.payScale 219833475 6931 q1432 (q1358 + q1430 + q1424) 1 (HeckeWeil.Money.payLeft _ _ _ q1424 _ q1431)
   have q1434 := HeckeWeil.Money.payLeft _ _ _ q1430 _ (@HeckeWeil.Money.payRight 2198334750000 q1357 _ q753 _ (@HeckeWeil.Money.payLeft 2198334750000 _ _ q1356 _ (@HeckeWeil.Money.payLeaf 54493020949168 2198334750000 _)))
   let q1435 := q753 + (HeckeWeil.Money.scale 56691355699168 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1356) + q1430 + q1424
   have q1436 := HeckeWeil.Money.payScale 219833475 10000 q1432 q1435 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1424 _ q1434)
   have q1438 := HeckeWeil.Money.payLeaf 56691346110484 9588684 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1439 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q1356 _ q1438)
   have q1440 := HeckeWeil.Money.payLeft _ _ _ q1424 _ (HeckeWeil.Money.payLeft _ _ _ q1430 _ q1439)
   let q1441 := q753 + (HeckeWeil.Money.scale 56691346110484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1356) + q1430
   let q1442 := q1441 + q1424
   have q1443 := HeckeWeil.Money.payScale 1477 6492 q1442 q1435 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1440
   have q1444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q1342
   have q1445 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1444
   have q1446 := HeckeWeil.Money.payRight _ _ _ q1423 _ (HeckeWeil.Money.payRight _ _ _ q1390 _ q1445)
   let q1447 := q1441 + (q1423 + (q1390 + (HeckeWeil.Money.scale 12099590049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))
   have q1448 := HeckeWeil.Money.payScale 1477 4096 q1442 q1447 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ q1441 _ q1446)
   have q1450 := HeckeWeil.Money.payLeaf 6049798049792 6049792000000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q1451 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q1450
   have q1452 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1451
   have q1453 := HeckeWeil.Money.payRight _ _ _ q1423 _ (HeckeWeil.Money.payRight _ _ _ q1390 _ q1452)
   let q1454 := q1423 + (q1390 + (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792
     (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))
   let q1455 := q1441 + q1454
   have q1456 := HeckeWeil.Money.payScale 1477000000 4096 q1455 q1447 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1441 _ q1453)
   have q1457 := HeckeWeil.Money.payLeaf 56691346110484 28095494000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1458 := HeckeWeil.Money.payRight _ _ _ q753 _ (HeckeWeil.Money.payLeft _ _ _ q1356 _ q1457)
   have q1459 := HeckeWeil.Money.payLeft _ _ _ q1454 _ (HeckeWeil.Money.payLeft _ _ _ q1430 _ q1458)
   let q1460 := HeckeWeil.Money.scale 84786840110484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1356
   let q1461 := q753 + q1460 + q1430
   have q1462 := HeckeWeil.Money.payScale 1477000000 19022 q1455 (q1461 + q1454) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1459
   have q1465 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 2419916800 _ q1389 q1251 q113 (@HeckeWeil.Money.payRight 2419916800 q1253 q1364 q884 q113 (@HeckeWeil.Money.payLeaf 2419916800 2419916800 q113)))
   have q1466 := HeckeWeil.Money.payRight _ _ _ q1461 _ (HeckeWeil.Money.payRight _ _ _ q1423 _ q1465)
   have q1467 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (@HeckeWeil.Money.payLeft 2419916800 q174 _ q162 q5 (@HeckeWeil.Money.payLeaf 0 2419916800 q5))
   have q1468 := HeckeWeil.Money.payLeft _ _ _ q1430 _ (HeckeWeil.Money.payLeft _ _ _ q1460 _ q1467)
   let q1469 := q1251 + (q884 + q1253) + (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q1470 := HeckeWeil.Money.payLeft _ _ _ (q1423 + q1469) _ q1468
   have q1472 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049792000000 q635) _ (HeckeWeil.Money.payLeaf 24199168 24199168 q144)
   have q1473 := HeckeWeil.Money.payRight _ _ _ q1246 _ (HeckeWeil.Money.payRight _ _ _ q184 _ q1472)
   have q1474 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1 + q1257 + q1460 + q1430) _ (HeckeWeil.Money.payLeft _ _ _ q1469 _ q1473)
   let q1475 := q1246 + (q184 + q1249)
   let q1476 := q1475 + q1469
   have q1477 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q1232
   have q1478 := HeckeWeil.Money.payLeft _ _ _ q1430 _ (HeckeWeil.Money.payLeft _ _ _ q1460 _ q1477)
   have q1480 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 84786840110484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1351
   let q1481 := HeckeWeil.Money.scale 0 1 + q1259
   have q1482 := HeckeWeil.Money.payLeft _ _ _ q1430 _ (HeckeWeil.Money.payRight _ _ _ q1481 _ q1480)
   have q1485 := HeckeWeil.Money.payRight _ _ _ q1246 _ (@HeckeWeil.Money.payRight 6049792000000 _ q1249 q184 q635 (@HeckeWeil.Money.payRight 6049792000000 _ _ q1248 q635 (@HeckeWeil.Money.payLeaf 0 6049792000000 q635)))
   let q1486 := q1481 + (HeckeWeil.Money.scale 84786840110484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230)
   let q1487 := q1486 + q1430
   have q1488 := HeckeWeil.Money.payRight _ _ _ q1487 _ (HeckeWeil.Money.payLeft _ _ _ q1469 _ q1485)
   have q1489 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6049798049792 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 6049798049792 (Real.log
     (HeckeWeil.Money.NormLemma.qp 3 0)) + (HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 6049792 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _
     (@HeckeWeil.Money.payRight 6049792000000 _ _ q1251 q628 (@HeckeWeil.Money.payLeft 6049792000000 q884 q1252 q1253 q628 (@HeckeWeil.Money.payLeaf 0 6049792000000 q628)))
   let q1490 := q1246 + (q184 + (q1248 + HeckeWeil.Money.scale 0 q635))
   have q1491 := HeckeWeil.Money.payRight _ _ _ q1487 _ (HeckeWeil.Money.payRight _ _ _ q1490 _ q1489)
   let q1493 := q1237 + q1429
   have q1494 := HeckeWeil.Money.payLeaf 48488088110484 36298752000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1495 := HeckeWeil.Money.payRight _ _ _ q1481 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1494)
   let q1496 := q1490 + q1255
   have q1497 := HeckeWeil.Money.payLeft _ _ _ q1496 _ (HeckeWeil.Money.payLeft _ _ _ q1493 _ q1495)
   let q1498 := q1481 + (HeckeWeil.Money.scale 48488088110484 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230)
   have q1499 := HeckeWeil.Money.payScale 6049792000000 6 (q1498 + q1493 + q1496) (q1486 + q1493 + q1496) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1497
   have q1500 := HeckeWeil.Money.payLeft _ _ _ q1429 _ (@HeckeWeil.Money.payLeft 6049792000000 q1234 _ q1236 q343 (@HeckeWeil.Money.payLeaf 6049798049792 6049792000000 q343))
   have q1501 := HeckeWeil.Money.payLeft _ _ _ q1496 _ (HeckeWeil.Money.payRight _ _ _ q1486 _ q1500)
   have q1503 := HeckeWeil.Money.payRight _ _ _ q1237 _ (@HeckeWeil.Money.payRight 6049792 q1241 _ q1238 q633 (@HeckeWeil.Money.payRight 6049792 q1240 _ q1239 q633 (@HeckeWeil.Money.payLeaf 6049792 6049792 q633)))
   let q1504 := q1475 + q1255
   have q1505 := HeckeWeil.Money.payLeft _ _ _ q1504 _ (HeckeWeil.Money.payRight _ _ _ q1498 _ q1503)
   have q1506 := HeckeWeil.Money.payLeaf 48488088110484 12099584 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1507 := HeckeWeil.Money.payRight _ _ _ q1481 _ (HeckeWeil.Money.payLeft _ _ _ q1230 _ q1506)
   have q1508 := HeckeWeil.Money.payLeft _ _ _ q1504 _ (HeckeWeil.Money.payLeft _ _ _ q1243 _ q1507)
   let q1509 := q1481 + (HeckeWeil.Money.scale 48488100210068 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1230) + q1243
   have q1510 := HeckeWeil.Money.payScale 6049792 2 (q1498 + q1243 + q1504) (q1509 + q1504) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1508
   have q1511 := HeckeWeil.Money.payRight _ _ _ q1509 _ (@HeckeWeil.Money.payLeft 6049792 q1475 _ q1255 q139 (@HeckeWeil.Money.payRight 6049792 _ q1250 q1246 q139 (@HeckeWeil.Money.payLeft 6049792 q184 q1247 q1249 q139
     (HeckeWeil.Money.payLeaf 0 6049792 q139))))
   have q1513 := HeckeWeil.Money.payLeft _ _ _ q1243 _ (@HeckeWeil.Money.payRight 6094663260900 q1231 _ q1481 _ (@HeckeWeil.Money.payLeft 6094663260900 _ _ q1230 _ (@HeckeWeil.Money.payLeaf 42393436949168 6094663260900 _)))
   have q1514 := HeckeWeil.Money.payScale 1523665815225 4 (q1481 + q1231 + q1243 + q1256) (q1509 + q1256) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1256 _ q1513)
   have q1515 := HeckeWeil.Money.payLeft _ _ _ q1256 _ (@HeckeWeil.Money.payLeft 1523665815225 _ _ q1243 _ (@HeckeWeil.Money.payLeft 1523665815225 q1481 _ q1231 _ (@HeckeWeil.Money.payLeft 1523665815225 _ _ q1259 _
     (HeckeWeil.Money.payLeaf 0 1523665815225 1))))
   have q1521 := fun (q1204 : q149 = q152) (q1205 : q141 = q150) (q1206 : q144 = q147) (q1207 : Real.log 1 = 0) (q1208 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (Real.log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q1209 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
     (q1210 : Real.log (HeckeWeil.Money.NormLemma.qp 299 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) (q1211 : Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (q1212 : q113 = q114) (q1213 : q625 = q626) (q1214 : q139 = q142)
     (q1215 : HeckeWeil.Money.scale 1000000 q628 = HeckeWeil.Money.scale 1000001 q629) (q1216 : q630 = q631) (q1217 : q629 = q632) (q1218 : q633 = q634) (q1219 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q1220 : HeckeWeil.Money.scale 6492 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) (q1221 : HeckeWeil.Money.scale 4096
     (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1222 : q113 ≤ q5) (q1223 : q144 ≤ q145) (q1224 : 0 < q114) (q1225 : q635 ≤ q628) (q1226 : q636 < q635)
     (q1227 : q633 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q139) => have q1263 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1260 q1262 (HeckeWeil.Money.flipEq _ _ q1204) :);
     have q1272 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1267 (HeckeWeil.Money.payNeg _ _ _ _ q1271) (HeckeWeil.Money.weakenEq _ _ q1205) :); have q1281 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1278 q1280 (HeckeWeil.Money.flipEq _ _ q1206) :);
     have q1282 := (HeckeWeil.Money.stepLL _ _ _ q1263 (HeckeWeil.Money.stepLL _ _ _ q1272 q1281) :); have q1289 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1288 (@HeckeWeil.Money.payZero 6049798049792 _) (HeckeWeil.Money.weakenEq _ _ q1207) :);
     have q1309 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1294 _ q1292) q1308 (@HeckeWeil.Money.weakenEq _ _ q1208) :); have q1317 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1294 _ q1307) q1316 (@HeckeWeil.Money.weakenEq _ _ q1209) :); have q1318 := (HeckeWeil.Money.stepLL _ _ _ q1289 (HeckeWeil.Money.stepLL _ _ _ q1309 q1317) :);
     have q1334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1330 q1333 (@HeckeWeil.Money.flipEq _ _ q1210) :); have q1350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1346 (HeckeWeil.Money.payRight _ _ _ q1340 _ q1349)
     (@HeckeWeil.Money.flipEq _ _ q1211) :); have q1360 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1354 q1359 (HeckeWeil.Money.flipEq _ _ q1212) :); have q1361 := (HeckeWeil.Money.stepLL _ _ _ q1334
     (HeckeWeil.Money.stepLL _ _ _ q1350 q1360) :); have q1373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1367 q1370) q1372 (HeckeWeil.Money.flipEq _ _ q1213) :);
     have q1384 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1378 q1383 (HeckeWeil.Money.weakenEq _ _ q1214) :); have q1399 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1394 q1398 (@HeckeWeil.Money.weakenEq _ _ q1215) :);
     have q1400 := (HeckeWeil.Money.stepLL _ _ _ q1373 (HeckeWeil.Money.stepLL _ _ _ q1384 q1399) :); have q1401 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1282 q1318) (HeckeWeil.Money.stepLL _ _ _ q1361 q1400) :);
     have q1409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1405 q1408 (HeckeWeil.Money.flipEq _ _ q1216) :); have q1417 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 6049798049792 _ q1397 _ q629
     (HeckeWeil.Money.payRight _ _ _ q1386 _ q1395)) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1413 q1416) (HeckeWeil.Money.weakenEq _ _ q1217) :); have q1426 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1419 q1421) q1425 (HeckeWeil.Money.flipEq _ _ q1218) :); have q1427 := (HeckeWeil.Money.stepLL _ _ _ q1409 (HeckeWeil.Money.stepLL _ _ _ q1417 q1426) :);
     have q1437 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1433 q1436 q1219 :); have q1449 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1443 q1448 q1220 :); have q1463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1456 q1462 q1221 :);
     have q1464 := (HeckeWeil.Money.stepTL _ _ _ q1437 (HeckeWeil.Money.stepLL _ _ _ q1449 q1463) :); have q1471 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1466 q1470 q1222 :); have q1479 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1474
     (HeckeWeil.Money.payLeft _ _ _ q1476 _ q1478) q1223 :); have q1483 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2419916800 _) (HeckeWeil.Money.payLeft _ _ _ q1476 _ q1482) q1224 :);
     have q1484 := (HeckeWeil.Money.stepLT _ _ _ q1471 (HeckeWeil.Money.stepLT _ _ _ q1479 q1483) :); have q1492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1488 q1491 q1225 :); have q1502 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1499 q1501) (@HeckeWeil.Money.payRight 6049792000000 q1496 _ _ q635 (@HeckeWeil.Money.payLeft 6049792000000 q1490 q1475 q1255 q635 q1485)) q1226 :);
     have q1512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1505 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1510 q1511) q1227 :); have q1520 := (fun (q1228 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1516 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1514 q1515 q1228 :); have q1517 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1492 q1502) (HeckeWeil.Money.stepLT _ _ _ q1512 q1516) :);
     have q1518 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1427 q1464) (HeckeWeil.Money.stepTT _ _ _ q1484 q1517) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1401 q1518) :) :);
     (HeckeWeil.Money.refuteLt _ _ q1520 :)
   have q1530 := fun (q1522 : q113 = q114) (q1523 : q113 ≤ q5) (q1524 : 0 < q114) => have q1526 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q114 q113 q118 q121 (@HeckeWeil.Money.flipEq q113 q114 q1522))
     (@HeckeWeil.Money.payLe 1 _ _ _ q113 q5 q121 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q1523) :); have q1529 := (fun (q1525 : q5 ≤ 0) => have q1527 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q114 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q114 q117) q1524) (@HeckeWeil.Money.payLe 1 _ _ _ q5 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5))
     (@HeckeWeil.Money.payZero 1 _) q1525) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1526 q1527) :) :); (HeckeWeil.Money.refuteLe _ _ q1529 :)
   have q1531 := HeckeWeil.Money.protectCut _ q1530 (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) q133 (HeckeWeil.Money.DB.mulPP _ _ q102 q111)
   let q1538 := q174 + q424
   let q1539 := HeckeWeil.Money.scale 1 q144
   let q1540 := HeckeWeil.Money.scale 36 q114 + (q1539 + HeckeWeil.Money.scale 36 q113)
   let q1541 := q147 + q424
   let q1542 := q1541 + q1540
   have q1543 := HeckeWeil.Money.payScale 1 100 (q1538 + q1540) q1542 q5 (@HeckeWeil.Money.payLeft 100 _ _ _ q5 (@HeckeWeil.Money.payLeft 100 q174 q147 q424 q5 (@HeckeWeil.Money.payLeaf 0 100 q5)))
   have q1544 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 36 q113) _ (HeckeWeil.Money.payLeaf 1 1 q144)
   have q1545 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q114) _ q1544
   have q1547 := HeckeWeil.Money.payRight _ _ _ q1538 _ (@HeckeWeil.Money.payRight 36 _ _ q119 q113 (@HeckeWeil.Money.payRight 36 _ _ q155 q113 (@HeckeWeil.Money.payLeaf 36 36 q113)))
   let q1551 := HeckeWeil.Money.scale 36 q5 + q424
   have q1552 := HeckeWeil.Money.payRight _ _ _ q1551 _ (@HeckeWeil.Money.payRight 1 _ _ q119 q144 q1544)
   have q1553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q5) _ (HeckeWeil.Money.payLeaf 1 1 q145)
   have q1554 := HeckeWeil.Money.payLeft _ _ _ (q119 + (q1539 + HeckeWeil.Money.scale 36 q113)) _ q1553
   have q1556 := HeckeWeil.Money.payZero 36 (HeckeWeil.Money.scale 36 q5 + q152 + (q119 + (q1539 + HeckeWeil.Money.scale 36 q113)))
   have q1557 := HeckeWeil.Money.payLeft _ _ _ (q1539 + HeckeWeil.Money.scale 36 q113) _ (HeckeWeil.Money.payLeaf 0 36 q114)
   have q1558 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 36 q5 + q152) _ q1557
   have q1560 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payLeaf 36 64 q5)
   have q1561 := HeckeWeil.Money.payScale 1 64 (q1551 + q1540) q1542 q5 (HeckeWeil.Money.payLeft _ _ _ q1540 _ q1560)
   have q1566 := fun (q1532 : q144 = q147) (q1533 : q113 = q114) (q1534 : q113 ≤ q5) (q1535 : q144 ≤ q145) (q1536 : 0 < q114) => have q1546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1543 (HeckeWeil.Money.payRight _ _ _ q1538 _ q1545)
     (HeckeWeil.Money.flipEq _ _ q1532) :); have q1548 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 36 _ _ q1538 q114 (@HeckeWeil.Money.payLeft 36 q119 _ _ q114 (@HeckeWeil.Money.payLeaf 0 36 q114))) q1547
     (HeckeWeil.Money.flipEq _ _ q1533) :); have q1549 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1547 (@HeckeWeil.Money.payLeft 36 q1538 _ _ q5 (@HeckeWeil.Money.payLeft 36 q174 _ q424 q5 (@HeckeWeil.Money.payLeaf 0 36 q5))) q1534 :);
     have q1550 := (HeckeWeil.Money.stepLL _ _ _ q1546 (HeckeWeil.Money.stepLL _ _ _ q1548 q1549) :); have q1555 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1552 q1554 q1535 :);
     have q1559 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1556 q1558 q1536 :); have q1565 := (fun (q1537 : q145 ≤ HeckeWeil.Money.scale 64 q5) => have q1562 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1 q1551 _ q1540 q145 q1553) q1561 q1537 :); have q1563 := (HeckeWeil.Money.stepLT _ _ _ q1555 (HeckeWeil.Money.stepTL _ _ _ q1559 q1562) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q1550 q1563) :) :); (HeckeWeil.Money.refuteLe _ _ q1565 :)
   have q1567 := HeckeWeil.Money.protectCut _ q1566 (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) q133 q302 (HeckeWeil.Money.DB.mulPP _ _ q102 q111)
   have q1568 := HeckeWeil.Money.Bridge.cmpLt _ (HeckeWeil.Money.scale 64 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q343 (HeckeWeil.Money.Bridge.right q5) 6) _ _ _ (HeckeWeil.Money.Bridge.right q145) q1531 q1567
   let q1575 := HeckeWeil.Money.scale 68 q114 + (q1539 + HeckeWeil.Money.scale 68 q113)
   let q1576 := q1541 + q1575
   have q1577 := HeckeWeil.Money.payScale 1 100 (q1538 + q1575) q1576 q5 (@HeckeWeil.Money.payLeft 100 q1538 q1541 _ q5 (@HeckeWeil.Money.payLeft 100 q174 q147 q424 q5 (@HeckeWeil.Money.payLeaf 0 100 q5)))
   have q1579 := HeckeWeil.Money.payRight _ _ _ q1538 _ (@HeckeWeil.Money.payRight 68 _ _ q119 q113 (@HeckeWeil.Money.payRight 68 _ _ q155 q113 (@HeckeWeil.Money.payLeaf 68 68 q113)))
   let q1583 := HeckeWeil.Money.scale 68 q5 + q424
   have q1584 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 68 q113) _ (HeckeWeil.Money.payLeaf 1 1 q144)
   have q1585 := HeckeWeil.Money.payRight _ _ _ q1583 _ (HeckeWeil.Money.payRight _ _ _ q119 _ q1584)
   have q1586 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q5) _ (HeckeWeil.Money.payLeaf 1 1 q145)
   have q1587 := HeckeWeil.Money.payLeft _ _ _ (q119 + (q1539 + HeckeWeil.Money.scale 68 q113)) _ q1586
   have q1589 := HeckeWeil.Money.payZero 68 (HeckeWeil.Money.scale 68 q5 + q152 + (q119 + (q1539 + HeckeWeil.Money.scale 68 q113)))
   have q1590 := HeckeWeil.Money.payLeft _ _ _ (q1539 + HeckeWeil.Money.scale 68 q113) _ (HeckeWeil.Money.payLeaf 0 68 q114)
   have q1591 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 68 q5 + q152) _ q1590
   have q1593 := HeckeWeil.Money.payLeft _ _ _ q424 _ (HeckeWeil.Money.payLeaf 68 32 q5)
   have q1594 := HeckeWeil.Money.payScale 1 32 (q1583 + q1575) q1576 q5 (HeckeWeil.Money.payLeft _ _ _ q1575 _ q1593)
   have q1599 := fun (q1569 : q144 = q147) (q1570 : q113 = q114) (q1571 : q113 ≤ q5) (q1572 : q144 ≤ q145) (q1573 : 0 < q114) => have q1578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1577 (@HeckeWeil.Money.payRight 1 q1575 _ q1538 q144
     (@HeckeWeil.Money.payRight 1 _ _ _ q144 (@HeckeWeil.Money.payLeft 1 q1539 q155 _ q144 (HeckeWeil.Money.payLeaf 1 1 q144)))) (HeckeWeil.Money.flipEq _ _ q1569) :); have q1580 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 68 _ _ q1538 q114 (@HeckeWeil.Money.payLeft 68 q119 _ _ q114 (@HeckeWeil.Money.payLeaf 0 68 q114))) q1579 (HeckeWeil.Money.flipEq _ _ q1570) :); have q1581 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1579
     (@HeckeWeil.Money.payLeft 68 q1538 _ _ q5 (@HeckeWeil.Money.payLeft 68 q174 _ q424 q5 (@HeckeWeil.Money.payLeaf 0 68 q5))) q1571 :); have q1582 := (HeckeWeil.Money.stepLL _ _ _ q1578 (HeckeWeil.Money.stepLL _ _ _ q1580 q1581) :);
     have q1588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1585 q1587 q1572 :); have q1592 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1589 q1591 q1573 :); have q1598 := (fun (q1574 : q145 < HeckeWeil.Money.scale 32 q5) =>
     have q1595 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 q1583 _ q1575 q145 q1586) q1594 q1574 :); have q1596 := (HeckeWeil.Money.stepLT _ _ _ q1588 (HeckeWeil.Money.stepTT _ _ _ q1592 q1595) :);
     (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q1582 q1596) :) :); (HeckeWeil.Money.refuteLt _ _ q1598 :)
   have q1600 := HeckeWeil.Money.protectCut _ q1599 (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) q133 q302 (HeckeWeil.Money.DB.mulPP _ _ q102 q111)
   have q1601 := HeckeWeil.Money.Bridge.pay _ (HeckeWeil.Money.scale 32 q5) _ (@HeckeWeil.Money.Bridge.dyadic _ q5 q343 (HeckeWeil.Money.Bridge.right q5) 5) _ _ _ (HeckeWeil.Money.Bridge.right q145) q1531 q1600
   have q1602 := (by norm_num : (@Eq ℝ (Nat.cast 1000001 / 10 ^ 6) (Nat.cast 1000001 * (10 ^ 6)⁻¹) :))
   have q1603 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 5)
   have q1604 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 5
   have q1605 := HeckeWeil.Money.NormLemma.qp_pow 9 0 6 999999 0 rfl
   have q1606 := HeckeWeil.Money.NormLemma.tr _ _ _ q1603 (HeckeWeil.Money.NormLemma.tr _ _ _ q1604 q1605)
   have q1607 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 6) q1606
   have q1608 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1607) (HeckeWeil.Money.NormLemma.qp_inv 999999 0)
   have q1609 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1000000) q1608
   have q1610 := HeckeWeil.Money.NormLemma.qp_mul 1000000 0 0 999999 1000000 999999 rfl
   have q1611 := HeckeWeil.Money.NormLemma.tr _ _ _ q1602 (HeckeWeil.Money.NormLemma.tr _ _ _ q1609 q1610)
   have q1612 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1000001 6) q1611
   have q1613 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q627 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.qp_nat 99))
     (@HeckeWeil.Money.NormLemma.ticomm q5 _)) q1612
   have q1614 := HeckeWeil.Money.Translate.r_le _ (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 1.000001) _ _ (HeckeWeil.Money.NormLemma.rr q145) q1613
   have q1615 := HeckeWeil.Money.Translate.yes _ _ q1614 (@And.right _ _ (@ParamV.P_bounds u))
   have q1616 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 299 0 q8) (@HeckeWeil.Money.DB.mulPP q5 _ q1531 (@HeckeWeil.Money.DB.mulPP q6 q7 (HeckeWeil.Money.DB.evenPos _ 2 q299) (scale_pos c.q)))
   have q1617 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q5) q1531
   have q1618 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q102 q111)
   have q1619 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 q299) (scale_pos c.q)
   have q1620 := HeckeWeil.Money.DB.mulNN _ _ q594 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
   have q1621 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q1622 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
   have q1623 := HeckeWeil.Money.LogConst.splitLog 299 24 1 11 rfl
   have q1624 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q66
   have q1625 := HeckeWeil.Money.NormLemma.tr _ _ _ q1624 (@HeckeWeil.Money.NormLemma.tr _ _ q616 (@HeckeWeil.Money.NormLemma.tiass' _ _ q8) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99 0 299 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q8)))
   have q1626 := HeckeWeil.Money.Translate.r_le _ (3 * cash c) _ _ (HeckeWeil.Money.NormLemma.rr x) q1625
   have q1628 := HeckeWeil.Money.NormLemma.tiass q5 q7 (ParamV.P u * ParamV.P u)
   have q1629 := HeckeWeil.Money.NormLemma.tr _ _ _ q1628 (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q7 _)
     (@HeckeWeil.Money.NormLemma.tiass _ _ q7)))
   have q1630 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.po1 (ParamV.P u)) (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
   have q1631 := HeckeWeil.Money.Lift.equal _ _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q8 (@HeckeWeil.Money.NormLemma.tiass q5 q7 q6) (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5)
     (HeckeWeil.Money.NormLemma.ticomm q7 q6))) q1629 (HeckeWeil.Money.Expand.pp _ _ _ q1630)
   have q1632 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1635 := fun (q613 : ¬x ≤ 3 * cash c) => have q1627 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1626 q613) :); have q1633 := (HeckeWeil.Money.protectCut _ q1069 (HeckeWeil.Money.protectCut _ q1203)
     (HeckeWeil.Money.protectCut _ q1521) q1568 (HeckeWeil.Money.DB.logPosLe _ _ q1601 q1615) (@HeckeWeil.Money.Bridge.cmpLe _ q114 q640 (@HeckeWeil.Money.Bridge.right q114) _ q5 q343 (HeckeWeil.Money.Bridge.right q5)
     (HeckeWeil.Money.DB.mulPP _ _ q102 q111) q134) (HeckeWeil.Money.DB.mulLogP _ _ q1616) (HeckeWeil.Money.DB.mulLogP _ _ q1617) q1616 (@HeckeWeil.Money.DB.mulLogP q5 _ (@HeckeWeil.Money.DB.mulPP q5 _ q1531 (@HeckeWeil.Money.DB.mulPP q6 q7
     (HeckeWeil.Money.DB.evenPos _ 2 q299) (scale_pos c.q)))) (@HeckeWeil.Money.DB.mulPP q5 _ q1531 (@HeckeWeil.Money.DB.mulPP _ q12 q299 (@HeckeWeil.Money.DB.mulPP _ q7 q299 (scale_pos c.q)))) q1618 (HeckeWeil.Money.DB.mulPP _ _ q102 q111)
     (HeckeWeil.Money.DB.mulLogP _ _ q301) (HeckeWeil.Money.DB.mulLogP _ _ q1619) q302 q133 (HeckeWeil.Money.DB.rpLog _ _ _ q127 q128) q1620 (@HeckeWeil.Money.DB.logPosLe _ q108 (@Real.exp_pos _) q110) q1621 q1622
     (HeckeWeil.Money.LogConst.splitLog 11 1 2 2 rfl) q1623 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one
     (HeckeWeil.Money.Translate.yes _ _ q292 hm) q289 q1627 q1631 (HeckeWeil.Money.NormLemma.rr q622) (@Real.log_exp _) q1632 (HeckeWeil.Money.DB.powLog q4 100) (Real.log_inv q6) (HeckeWeil.Money.NormLemma.rr q213)
     (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.rr q15) (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.DB.mulScale 99 0 q8) (HeckeWeil.Money.DB.mulScale 99 0 q13) (HeckeWeil.Money.DB.mulScale 299 0 q8)
     (HeckeWeil.Money.DB.powLog (ParamV.P u) 2) HeckeWeil.Money.DB.onePos :); (HeckeWeil.Money.badPair _ _ q1633 (HeckeWeil.Money.relax _ _ q1531) :)
   have q1636 := @Sampler.mk qi1 qi2 _ _ _ _ _ _ _ wt (Classical.byContradiction q91) (Classical.byContradiction q304) (Classical.byContradiction q612) (Classical.byContradiction q1635)
   exact Exists.intro _ q1636)

end Duo
end Activation.SceneV
end OAI.NumberTheory.ShaFiniteness
