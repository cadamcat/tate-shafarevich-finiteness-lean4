-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Chi.Pair
public import OAI.NumberTheory.ShaFiniteness.Chi.Burst
public import OAI.NumberTheory.ShaFiniteness.Activation.Day

/-!
# Path through the marker charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Activation.Scene
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {E : Geo} {u : Param} {d : ActData E u} (c : Scene d)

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

open Chi (mult pull)

lemma path :
    Chi.Track (c.P.flow (c.day w).v) c.dose.g (c.walk w)
      (fun i => m.A w (pull u c.q (c.dose.g i.succ))) := by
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
  lo : c.cash - t * mult u c.q ≤ x
  hi : x ≤ c.cash - t * mult u c.q + scale c.q
  nonneg : 0 ≤ x
  bound : x ≤ 3 * c.cash

lemma sample {t} (ht : t ∈ Set.Icc (-u.P) u.P) :
    ∃ x, m.Sampler w t x := by
  let z := t * mult u c.q - c.cash
  (suffices q0 : Levels.lo (dose c).g ≤ z ∧ z ≤ Levels.hi (dose c).g → ∃ x, Sampler w m t x from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2
      have q1 := @ActData.nf E u d
      have q2 := @ActData.gal E u d
      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q4 := @congrArg _ Prop _ _ (fun _a => Levels.lo (dose c).g = -(2 * _a)) (@cash_eq qi1 qi2 E u d c)
      have q5 := @congrArg _ Prop _ _ (fun _a => _a ≤ z ∧ z ≤ Levels.hi (dose c).g) (Eq.mpr (id q4) (Chi.lo u c.q))
      have q6 := @FS.Dose.hi (ActData.script d) qi1 qi2 c.S.toFS d.arena.p (dose c)
      have q7 := @congrArg _ Prop _ _ (fun _a => -(2 * cash c) ≤ z ∧ z ≤ _a) q6
      let q10 := Real.log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast u.t))
      let q11 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * Nat.cast u.t
      let q13 : ℝ := Nat.cast (Param.r u)
      let q14 := Real.log q13
      have q17 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q10) _ (HeckeWeil.Money.payLeaf 0 1 q11)
      have q18 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q14) _ q17
      have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q11) _ (HeckeWeil.Money.payLeaf 1 1 q10)
      have q20 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q14) _ q19
      have q26 := fun (q9 : q10 = q11) (q12 : q10 ≤ q14) (q15 : 0 < q11) => have q21 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q18 q20 (HeckeWeil.Money.flipEq _ _ q9) :); have q22 := (HeckeWeil.Money.stepLL _ _ _ q21
        (@HeckeWeil.Money.payLe 1 _ _ _ q10 q14 q20 (@HeckeWeil.Money.payLeft 1 _ _ _ q14 (@HeckeWeil.Money.payLeaf 1 1 q14)) q12) :); have q25 := (fun (q16 : q14 ≤ 0) => have q23 := (HeckeWeil.Money.stepTL _ _ _
        (@HeckeWeil.Money.payLt 0 _ _ _ _ q11 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q11 q17) q15) (@HeckeWeil.Money.payLe 1 _ _ _ q14 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q14 (@HeckeWeil.Money.payLeaf 1 1 q14))
        (@HeckeWeil.Money.payZero 1 _) q16) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q22 q23) :) :); (HeckeWeil.Money.refuteLe _ _ q25 :)
      have q27 := HeckeWeil.Money.NormLemma.ticomm (Nat.cast u.t) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q28 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q29 := HeckeWeil.Money.DB.rpPos _ (Nat.cast u.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
      have q30 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
      have q31 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q30
      have q32 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q31
      have q33 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) q32
      have q34 := HeckeWeil.Money.Translate.yes _ _ q33 (Param.r_eq u)
      have q35 := HeckeWeil.Money.DB.logPosLe _ _ q29 (HeckeWeil.Money.flipEq _ _ q34)
      have q44 := fun (q36 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q37 : HeckeWeil.Money.scale 10000 (Real.log
        (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q39 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
        (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q36 :);
        have q40 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _
        (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q37 :); have q43 := (fun (q38 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q41 := (HeckeWeil.Money.stepTL _ _ _ q40
        (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q38) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepTT _ _ _ q39 q41) :) :); (HeckeWeil.Money.refuteLe _ _ q43 :)
      have q45 := HeckeWeil.Money.protectCut _ q44 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
      have q46 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q47 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
        (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q48 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q47
      have q49 := HeckeWeil.Money.NormLemma.tr _ _ _ q48 (@HeckeWeil.Money.NormLemma.ti1' _)
      have q50 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q49
      have q51 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q50) (HeckeWeil.Money.NormLemma.rr (Nat.cast u.t))
      have q52 := HeckeWeil.Money.Translate.yes _ _ q51 (Param.t_big u)
      have q53 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q52
      have q54 := HeckeWeil.Money.protectCut _ q26 (HeckeWeil.Money.DB.rpLog _ _ _ q27 q28) q35 (HeckeWeil.Money.DB.mulPP _ _ q45 q53)
      have q55 := HeckeWeil.Money.stepTL _ _ _ q29 (HeckeWeil.Money.flipEq _ _ q34)
      have q56 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 100 q55) (scale_pos c.q)
      let q58 := q13 ^ 100
      let q60 := q58 ^ 2
      let q61 := scale c.q
      let q62 := q60 * q61
      let q63 := q14 * q62
      let q64 := HeckeWeil.Money.NormLemma.qp 199 0 * q63
      let q65 := q58 * q61
      let q66 := q14 * q65
      let q67 := t * q66
      let q68 := HeckeWeil.Money.NormLemma.qp 99 0 * q67
      let q69 := -q68
      let q70 := HeckeWeil.Money.scale 2 q69
      let q72 := Real.log q68
      let q73 := Real.log q67
      let q75 := Real.log q66
      let q78 := Real.log q62
      let q79 := Real.log q60
      let q80 := Real.log q61
      let q83 := Real.log q65
      let q84 := Real.log q58
      let q91 := HeckeWeil.Money.scale 2 q84
      let q93 := HeckeWeil.Money.scale 1 q80
      let q94 := HeckeWeil.Money.scale 1 q83 + q93
      let q95 := HeckeWeil.Money.scale 1 q75
      let q96 := HeckeWeil.Money.scale 1 q73
      let q97 := q95 + (q96 + HeckeWeil.Money.scale 1 (Real.log t))
      let q98 := q94 + q97
      let q99 := Real.log q14
      let q100 := HeckeWeil.Money.scale 1 q99
      have q101 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payLeaf 0 2 q84)
      have q102 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q101
      let q103 := HeckeWeil.Money.scale 1 q72
      let q104 := q103 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q105 := HeckeWeil.Money.scale 1 q79
      let q106 := HeckeWeil.Money.scale 1 (Real.log q63)
      let q107 := HeckeWeil.Money.scale 1 q78 + q106
      let q108 := q105 + q107
      let q109 := HeckeWeil.Money.scale 1 (Real.log q64)
      let q110 := q109 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      let q111 := q110 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q112 := q104 + q108 + q111
      have q113 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q102)
      let q114 := q100 + HeckeWeil.Money.scale 0 q84
      let q115 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q114 + q98
      have q116 := HeckeWeil.Money.payScale 1 2 (q115 + q112) (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + (q100 + q91) + q98 + q112) q84 q113
      have q117 := HeckeWeil.Money.payLeft _ _ _ q111 _ (@HeckeWeil.Money.payRight 1 q108 _ q104 q79 (@HeckeWeil.Money.payLeft 1 q105 _ q107 q79 (@HeckeWeil.Money.payLeaf 1 1 q79)))
      let q119 := HeckeWeil.Money.scale 2 q79
      let q120 := q119 + q107
      let q121 := q104 + q120
      have q122 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
      have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q122
      have q124 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q123)
      have q125 := HeckeWeil.Money.payScale 1 1 (q115 + (q121 + (q110 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log
        (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (q115 + (q121 + (q110 + (HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log
        (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q115 _ q124)
      have q126 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))
      have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q126
      have q128 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q127
      have q129 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q110 _ q128)
      have q130 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q125 (HeckeWeil.Money.payRight _ _ _ q115 _ q129)
      have q131 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      have q132 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q109 _ q131)
      have q133 := HeckeWeil.Money.payRight _ _ _ q115 _ (HeckeWeil.Money.payRight _ _ _ q121 _ q132)
      have q135 := HeckeWeil.Money.payLeaf 0 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q136 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q135
      have q137 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q136)
      let q138 := q109 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))
      let q139 := q121 + (q138 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))))
      let q140 := HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q114 + q98
      have q141 := HeckeWeil.Money.payScale 1 3 (q140 + q139) (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q114 + q98 + q139) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ q139 _ q137)
      have q142 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
      have q143 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q142)
      have q144 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q141 (HeckeWeil.Money.payLeft _ _ _ q139 _ q143)
      have q145 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q127
      have q146 := HeckeWeil.Money.payRight _ _ _ q121 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q145)
      let q149 := q138 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      have q150 := HeckeWeil.Money.payLeft _ _ _ q149 _ (@HeckeWeil.Money.payLeft 1 _ q104 q120 _ (@HeckeWeil.Money.payRight 1 _ _ q103 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
      let q151 := q103 + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q152 := q151 + q120
      have q153 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q122
      have q154 := HeckeWeil.Money.payRight _ _ _ q152 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q153)
      let q155 := q138 + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0))))
      let q156 := q152 + q155
      let q157 := q140 + q156
      have q158 := HeckeWeil.Money.payScale 1 1 (q140 + (q152 + q149)) q157 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q140 _ q154)
      have q159 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
      have q160 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0))) _ q159
      have q161 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q160
      have q162 := HeckeWeil.Money.payRight _ _ _ q152 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q161)
      have q163 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q158 (HeckeWeil.Money.payRight _ _ _ q140 _ q162)
      have q165 := HeckeWeil.Money.payLeaf 0 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log 1)) _ q165
      have q167 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q166)
      have q168 := HeckeWeil.Money.payScale 1 2 q157 (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 0 (Real.log 1) + q114 + q98 + q156) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
        (HeckeWeil.Money.payLeft _ _ _ q156 _ q167)
      have q169 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1 (Real.log 1))
      have q170 := HeckeWeil.Money.payLeft _ _ _ q98 _ (HeckeWeil.Money.payLeft _ _ _ q114 _ q169)
      have q171 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q168 (HeckeWeil.Money.payLeft _ _ _ q156 _ q170)
      have q173 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q114) _ (@HeckeWeil.Money.payLeft 1 _ q94 q97 q83
        (@HeckeWeil.Money.payLeft 1 _ _ q93 q83 (@HeckeWeil.Money.payLeaf 0 1 q83)))
      let q174 := HeckeWeil.Money.scale 0 q83 + q93
      let q175 := q174 + q97
      have q176 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payLeaf 0 1 q84)
      have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q176
      have q178 := HeckeWeil.Money.payLeft _ _ _ q156 _ (HeckeWeil.Money.payLeft _ _ _ q175 _ q177)
      let q179 := HeckeWeil.Money.scale 1 q84
      let q180 := q100 + q179
      let q181 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q180
      have q182 := HeckeWeil.Money.payRight _ _ _ q181 _ (@HeckeWeil.Money.payLeft 1 q174 _ q97 q80 (@HeckeWeil.Money.payRight 1 q93 _ _ q80 (@HeckeWeil.Money.payLeaf 1 1 q80)))
      have q183 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q178 (HeckeWeil.Money.payLeft _ _ _ q156 _ q182)
      have q185 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeaf 1 1 q79)
      have q186 := HeckeWeil.Money.payLeft _ _ _ q155 _ (HeckeWeil.Money.payRight _ _ _ q151 _ q185)
      let q187 := q181 + q175
      have q188 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q187 _ q186) (HeckeWeil.Money.payLeft _ _ _ q156 _ q182)
      have q189 := HeckeWeil.Money.payRight _ _ _ q151 _ (@HeckeWeil.Money.payRight 1 q107 _ q105 q78 (@HeckeWeil.Money.payLeft 1 _ _ q106 q78 (@HeckeWeil.Money.payLeaf 1 1 q78)))
      have q190 := HeckeWeil.Money.payRight _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q189)
      have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q73)
      have q194 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q193)
      let q195 := q105 + (HeckeWeil.Money.scale 2 q78 + q106)
      let q196 := q151 + q195 + q155
      have q197 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q194)
      have q198 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q73) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
      have q199 := HeckeWeil.Money.payRight _ _ _ q174 _ (HeckeWeil.Money.payRight _ _ _ q95 _ q198)
      have q200 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q199)
      have q201 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q73 + HeckeWeil.Money.scale 2 (Real.log t)) _ (HeckeWeil.Money.payLeaf 1 1 q75)
      have q202 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payRight _ _ _ q174 _ q201)
      have q203 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q200 (HeckeWeil.Money.payLeft _ _ _ q196 _ q202)
      let q205 := q95 + (HeckeWeil.Money.scale 0 q73 + HeckeWeil.Money.scale 2 (Real.log t))
      have q206 := HeckeWeil.Money.payLeft _ _ _ q179 _ (HeckeWeil.Money.payLeaf 1 1 q99)
      have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q206
      have q208 := HeckeWeil.Money.payLeft _ _ _ (q174 + q205) _ q207
      have q209 := HeckeWeil.Money.payLeft _ _ _ q205 _ (@HeckeWeil.Money.payLeft 1 _ _ q93 q83 (@HeckeWeil.Money.payLeaf 0 1 q83))
      let q210 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + (HeckeWeil.Money.scale 2 q99 + q179)
      have q211 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q209)
      have q212 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q208) q211
      have q214 := HeckeWeil.Money.payLeft _ _ _ q155 _ (@HeckeWeil.Money.payLeft 1 _ q151 q195 q72 (@HeckeWeil.Money.payLeft 1 _ q103 _ q72 (@HeckeWeil.Money.payLeaf 0 1 q72)))
      let q215 := q210 + (q94 + q205)
      have q216 := HeckeWeil.Money.payLeaf 0 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q72) _ q216
      have q218 := HeckeWeil.Money.payLeft _ _ _ q155 _ (HeckeWeil.Money.payLeft _ _ _ q195 _ q217)
      have q219 := HeckeWeil.Money.payRight _ _ _ q210 _ (@HeckeWeil.Money.payRight 1 q205 _ q94 q73 (@HeckeWeil.Money.payRight 1 _ _ q95 q73 (@HeckeWeil.Money.payLeft 1 _ q96 _ q73 (HeckeWeil.Money.payLeaf 0 1 q73))))
      let q220 := HeckeWeil.Money.scale 0 q72 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      have q221 := HeckeWeil.Money.payLeft _ _ _ (q220 + q195 + q155) _ q219
      have q222 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q215 _ q218) q221
      have q225 := HeckeWeil.Money.payRight _ _ _ q220 _ (@HeckeWeil.Money.payRight 1 q107 _ q105 q78 (@HeckeWeil.Money.payLeft 1 _ _ q106 q78 (@HeckeWeil.Money.payLeaf 1 1 q78)))
      let q226 := q94 + (q95 + (q96 + HeckeWeil.Money.scale 2 (Real.log t)))
      have q227 := HeckeWeil.Money.payRight _ _ _ (q210 + q226) _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q225)
      have q228 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q99 (@HeckeWeil.Money.payLeft 1 q181 q210 _ q99 q207)) q227
      have q229 := HeckeWeil.Money.payRight _ _ _ q220 _ (@HeckeWeil.Money.payRight 1 q107 _ q105 _ (@HeckeWeil.Money.payRight 1 q106 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      let q230 := q181 + q226
      have q231 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payLeft _ _ _ q155 _ q229)
      have q237 := fun (q232 : 0 < q66) (q233 : 0 ≤ q65) => have q236 := (fun (q234 : q14 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q234 q233) q232 :); (HeckeWeil.Money.refuteLe _ _ q236 :)
      have q240 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q230 _ (@HeckeWeil.Money.payRight 1 q111 q155 _ _ (@HeckeWeil.Money.payLeft 1 q110 q138 _ _ (HeckeWeil.Money.payRight _ _ _ q109 _ q131)))) q231
      let q241 := q220 + q108
      have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 199 0))) _ (HeckeWeil.Money.payLeaf 1 1 (Real.log q64))
      have q243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) + HeckeWeil.Money.scale 1 (Real.log
        (HeckeWeil.Money.NormLemma.qp 3 0)))) _ q242
      have q244 := HeckeWeil.Money.payRight _ _ _ q230 _ (HeckeWeil.Money.payRight _ _ _ q241 _ q243)
      have q248 := HeckeWeil.Money.payLeaf 2 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
      have q249 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ q248
      have q250 := HeckeWeil.Money.payLeft _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q180 _ q249)
      let q251 := q241 + q111
      let q252 := HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1) + q180
      let q253 := q252 + q226
      have q254 := HeckeWeil.Money.payScale 1 1 (q230 + q251) (q253 + q251) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q251 _ q250)
      have q255 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q72)
      have q256 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeft _ _ _ q108 _ q255)
      have q257 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q254 (HeckeWeil.Money.payRight _ _ _ q253 _ q256)
      have q259 := HeckeWeil.Money.payRight _ _ _ q252 _ (@HeckeWeil.Money.payRight 1 q97 _ q94 _ (@HeckeWeil.Money.payRight 1 _ _ q95 _ (@HeckeWeil.Money.payRight 1 _ _ q96 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t)))))
      have q260 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payLeaf 1 1 q84)
      have q261 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1 (Real.log 1)) _ q260
      have q262 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q261)
      have q268 := fun (q263 : q67 < 0) (q264 : 0 ≤ q66) => have q267 := (fun (q265 : 0 ≤ t) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q265 q264) q263 :); (HeckeWeil.Money.refuteLe _ _ q267 :)
      have q275 := fun (q57 : -t ≤ q58) (q59 : q64 < q70) (q71 : q72 = Real.log (HeckeWeil.Money.NormLemma.qp 99 0) + q73) (q74 : q73 = Real.log t + q75) (q76 : q67 < 0) (q77 : q78 = q79 + q80) (q81 : 0 < q62) (q82 : q83 = q84 + q80)
        (q85 : 0 ≤ q65) (q86 : Real.log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) (q87 : Real.log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1
        (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 3 0)) (q88 : Real.log (HeckeWeil.Money.NormLemma.qp 7 0) = HeckeWeil.Money.scale 3 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1)
        (q89 : Real.log (HeckeWeil.Money.NormLemma.qp 199 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 7 0)) (q90 : q79 = q91) =>
        have q118 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q116 (HeckeWeil.Money.payRight _ _ _ q115 _ q117) (HeckeWeil.Money.flipEq _ _ q90) :); have q134 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q133 (@HeckeWeil.Money.flipEq _ _ q89) :);
        have q147 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q144 (HeckeWeil.Money.payRight _ _ _ q140 _ q146) (@HeckeWeil.Money.flipEq _ _ q88) :); have q148 := (HeckeWeil.Money.stepLL _ _ _ q118 (HeckeWeil.Money.stepLL _ _ _ q134 q147) :);
        have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q140 _ q150) q163 (@HeckeWeil.Money.weakenEq _ _ q87) :); have q172 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q140 _ q162) q171 (@HeckeWeil.Money.weakenEq _ _ q86) :); have q184 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q173) q183 (@HeckeWeil.Money.weakenEq q83 _ q82) :);
        have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q188 q190 (@HeckeWeil.Money.flipEq q78 _ q77) :); have q192 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q164 q172) (HeckeWeil.Money.stepLL _ _ _ q184 q191) :);
        have q204 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q203 (@HeckeWeil.Money.weakenEq q73 _ q74) :); have q223 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q215 _ q214) q222
        (@HeckeWeil.Money.weakenEq q72 _ q71) :); have q274 := (fun (q92 : 0 < q66) => have q213 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q202) q212 (@HeckeWeil.Money.weakenEq q75 _
        (@HeckeWeil.Money.DB.mulLogP q14 q65 q92)) :); have q224 := (HeckeWeil.Money.stepLL _ _ _ q204 (HeckeWeil.Money.stepLL _ _ _ q213 q223) :); have q238 := (HeckeWeil.Money.DB.mulPP _ _
        (HeckeWeil.Money.protectCut _ q237 q92 q85) q81 :); have q239 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q238) :); have q245 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 199 0 q63) q238 :);
        have q246 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q245) :); have q247 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q228 q231 q239) (HeckeWeil.Money.payLe _ _ _ _ _ _ q240 q244 q246) :);
        have q258 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q244 q257 (@HeckeWeil.Money.Bridge.cmpLt _ q64 _ (@HeckeWeil.Money.Bridge.right q64) _ q70 _ (@HeckeWeil.Money.Bridge.dyadic _ q69 q72
        (@HeckeWeil.Money.Bridge.left q68) 1) q245 q59) :); have q269 := (HeckeWeil.Money.protectCut _ q268 q76 (HeckeWeil.Money.relax _ _ q92) :); have q270 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.left t) _ _ _
        (HeckeWeil.Money.Bridge.right q58) q269 q57 :); have q271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q112 _ q259) q262 q270 :); have q272 := (HeckeWeil.Money.stepLT _ _ _ q247
        (HeckeWeil.Money.stepTL _ _ _ q258 q271) :); have q273 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q148 q192) (HeckeWeil.Money.stepLT _ _ _ q224 q272) :); (HeckeWeil.Money.crash _ q273 :) :);
        (HeckeWeil.Money.refuteLt _ _ q274 :)
      let q277 := -q58
      have q280 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 t + HeckeWeil.Money.scale 1 q277) _ (HeckeWeil.Money.payLeaf 1 1 q58)
      have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 t) _ (HeckeWeil.Money.payLeaf 1 1 q277)
      have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q58) _ q281
      have q285 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q277) _ (HeckeWeil.Money.payLeaf 1 1 t)
      have q286 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q58) _ q285
      have q290 := fun (q276 : q277 = q277) (q278 : q277 ≤ t) => have q283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q280) q282 (HeckeWeil.Money.flipEq _ _ q276) :);
        have q284 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q282 (@HeckeWeil.Money.payRight 1 _ _ _ t (@HeckeWeil.Money.payLeft 1 _ _ _ t (@HeckeWeil.Money.payLeaf 1 1 t))) q278 :); have q289 := (fun (q279 : q58 < -t) =>
        have q287 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q58 (HeckeWeil.Money.payLeaf 1 1 q58)) (HeckeWeil.Money.payNeg _ _ _ _ q286) q279 :); have q288 := (HeckeWeil.Money.stepLT _ _ _ q283
        (HeckeWeil.Money.stepLT _ _ _ q284 q287) :); (HeckeWeil.Money.crash _ q288 :) :); (HeckeWeil.Money.refuteLt _ _ q289 :)
      have q291 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q292 := HeckeWeil.Money.NormLemma.tr _ _ _ q291 (HeckeWeil.Money.NormLemma.rpnat q13 99)
      have q293 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q292
      have q294 := HeckeWeil.Money.Translate.r_le (-Param.P u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q293) (HeckeWeil.Money.NormLemma.rr t)
      have q295 := HeckeWeil.Money.Translate.yes _ _ q294 (And.left ht)
      have q296 := HeckeWeil.Money.protectCut _ q290 (HeckeWeil.Money.NormLemma.rr q277) q295
      let q298 := HeckeWeil.Money.NormLemma.qp 99 0 * q63
      let q299 := HeckeWeil.Money.scale 1 q298
      let q300 := HeckeWeil.Money.scale 100 q63
      let q302 := -q298
      let q304 := q68 + q302
      let q306 := HeckeWeil.Money.scale 1 q64
      let q307 := HeckeWeil.Money.scale 200 q63
      let q309 := -q64
      let q312 := HeckeWeil.Money.scale 2 q309
      let q313 := HeckeWeil.Money.scale 2 q302
      let q314 := q313 + HeckeWeil.Money.scale 2 q304
      let q315 := q312 + HeckeWeil.Money.scale 2 q68 + q314
      let q316 := HeckeWeil.Money.scale 2 q64
      have q317 := HeckeWeil.Money.payLeft _ _ _ q316 _ (HeckeWeil.Money.payLeaf 0 2 q298)
      have q318 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q317)
      let q319 := HeckeWeil.Money.scale 0 q298 + q316
      let q320 := q307 + q319 + q315
      let q321 := HeckeWeil.Money.scale 2 q298
      let q322 := q321 + q316
      let q323 := q307 + q322
      have q324 := HeckeWeil.Money.payScale 2 1 q320 (q323 + q315) q298 q318
      let q325 := HeckeWeil.Money.scale 400 q63
      have q326 := HeckeWeil.Money.payScale 2 100 q320 (q325 + q319 + q315) q63 (@HeckeWeil.Money.payLeft 200 _ _ q315 q63 (@HeckeWeil.Money.payLeft 200 q307 _ q319 q63 (@HeckeWeil.Money.payLeaf 200 200 q63)))
      let q328 := q325 + q322
      have q329 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q304) _ (HeckeWeil.Money.payLeaf 2 2 q302)
      have q330 := HeckeWeil.Money.payRight _ _ _ (q312 + HeckeWeil.Money.scale 2 q68) _ q329
      have q332 := HeckeWeil.Money.payRight _ _ _ q328 _ (@HeckeWeil.Money.payLeft 2 _ _ q314 q68 (@HeckeWeil.Money.payRight 2 _ _ q312 q68 (@HeckeWeil.Money.payLeaf 0 2 q68)))
      have q333 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q332 (HeckeWeil.Money.payRight _ _ _ q328 _ q330)
      let q334 := HeckeWeil.Money.scale 0 q68
      let q335 := q312 + q334
      have q336 := HeckeWeil.Money.payRight _ _ _ q335 _ (@HeckeWeil.Money.payRight 2 _ _ q313 q304 (@HeckeWeil.Money.payLeaf 2 2 q304))
      let q339 := q313 + HeckeWeil.Money.scale 4 q304
      let q340 := q335 + q339
      let q341 := q323 + q340
      have q342 := HeckeWeil.Money.payScale 1 200 q341 (q328 + q340) q63 (@HeckeWeil.Money.payLeft 200 q323 q328 _ q63 (@HeckeWeil.Money.payLeft 200 q307 q325 q322 q63 (@HeckeWeil.Money.payLeaf 200 200 q63)))
      have q343 := HeckeWeil.Money.payLeft _ _ _ q340 _ (@HeckeWeil.Money.payRight 1 q322 _ q307 q64 (@HeckeWeil.Money.payRight 1 q316 _ q321 q64 (@HeckeWeil.Money.payLeaf 2 1 q64)))
      let q344 := q307 + (q321 + HeckeWeil.Money.scale 3 q64)
      have q345 := HeckeWeil.Money.payScale 1 1 q341 (q344 + q340) q64 q343
      have q347 := HeckeWeil.Money.payRight _ _ _ q344 _ (@HeckeWeil.Money.payLeft 2 _ q335 q339 q309 (@HeckeWeil.Money.payLeft 2 _ q312 q334 q309 (@HeckeWeil.Money.payLeaf 0 2 q309)))
      have q348 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q309 + q334 + q339) _ (@HeckeWeil.Money.payRight 2 _ _ q307 q64 (@HeckeWeil.Money.payRight 2 q306 _ q321 q64 (@HeckeWeil.Money.payLeaf 1 2 q64)))
      let q350 := q307 + (q321 + q306)
      have q351 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q309 + q334) _ (@HeckeWeil.Money.payRight 2 _ _ q313 q304 (@HeckeWeil.Money.payLeaf 2 2 q304))
      have q352 := HeckeWeil.Money.payRight _ _ _ q350 _ (@HeckeWeil.Money.payLeft 2 _ q335 q314 q309 (@HeckeWeil.Money.payLeft 2 _ q312 q334 q309 (@HeckeWeil.Money.payLeaf 0 2 q309)))
      have q354 := HeckeWeil.Money.payRight _ _ _ q350 _ (@HeckeWeil.Money.payLeft 2 q335 _ q314 q68 (@HeckeWeil.Money.payRight 2 q334 _ q312 q68 (@HeckeWeil.Money.payLeaf 0 2 q68)))
      have q355 := HeckeWeil.Money.payScale 1 2 (q350 + q315) (q350 + (q335 + q314)) q69 (HeckeWeil.Money.payNeg _ _ _ _ q354)
      have q356 := HeckeWeil.Money.payLeft _ _ _ q315 _ (@HeckeWeil.Money.payRight 1 _ q322 q307 q64 (@HeckeWeil.Money.payRight 1 q306 q316 q321 q64 (@HeckeWeil.Money.payLeaf 1 1 q64)))
      have q361 := fun (q297 : q299 = q300) (q301 : q302 = q302) (q303 : q304 = q304) (q305 : q306 = q307) (q308 : q309 = q309) (q310 : q304 < q309) => have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q326
        (HeckeWeil.Money.weakenEq _ _ q297) :); have q331 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q298 (@HeckeWeil.Money.payLeft 2 _ _ q315 q298 (@HeckeWeil.Money.payRight 2 q319 q322 q325 q298 q317)))
        (HeckeWeil.Money.payRight _ _ _ q328 _ q330) (HeckeWeil.Money.flipEq _ _ q301) :); have q337 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q333 (HeckeWeil.Money.payRight _ _ _ q328 _ q336) (HeckeWeil.Money.flipEq _ _ q303) :);
        have q338 := (HeckeWeil.Money.stepLL _ _ _ q327 (HeckeWeil.Money.stepLL _ _ _ q331 q337) :); have q346 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q345 (HeckeWeil.Money.flipEq _ _ q305) :);
        have q349 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q347 (HeckeWeil.Money.payNeg _ _ _ _ q348) (HeckeWeil.Money.weakenEq _ _ q308) :); have q353 := (HeckeWeil.Money.payLt _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q350 _ q351) q352 q310 :); have q360 := (fun (q311 : q70 ≤ q64) => have q357 := (HeckeWeil.Money.stepTL _ _ _ q353 (HeckeWeil.Money.payLe _ _ _ _ _ _ q355 q356 q311) :);
        have q358 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q346 q349) q357 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q338 q358) :) :); (HeckeWeil.Money.refuteLe _ _ q360 :)
      have q362 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 2) (@HeckeWeil.Money.NormLemma.tr _ _ q60
        (@HeckeWeil.Money.NormLemma.co₂ _ _ q58 _ _ q293 (HeckeWeil.Money.NormLemma.qp_nat 1)) (@HeckeWeil.Money.NormLemma.rpnat q58 1))
      have q363 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q61) q362
      have q364 := HeckeWeil.Money.NormLemma.tr _ _ _ q363 (HeckeWeil.Money.NormLemma.ticomm q61 q60)
      have q365 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.NormLemma.qp_nat 99)
      have q366 := HeckeWeil.Money.NormLemma.ticomm q14 (HeckeWeil.Money.NormLemma.qp 99 0)
      have q367 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q364 (HeckeWeil.Money.NormLemma.tr _ _ _ q365 q366)
      have q368 := HeckeWeil.Money.NormLemma.tr _ _ _ q367 (@HeckeWeil.Money.NormLemma.tr _ _ q298 (@HeckeWeil.Money.NormLemma.ticomm q62 _) (@HeckeWeil.Money.NormLemma.tiass _ q14 q62))
      have q369 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q368
      have q370 := HeckeWeil.Money.NormLemma.tr _ _ _ q369 (@HeckeWeil.Money.NormLemma.tr _ _ q64 (@HeckeWeil.Money.NormLemma.tiass' _ _ q63) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q63 q63
        (@HeckeWeil.Money.NormLemma.qp_mul 1 0 99 0 199 0 rfl) (@HeckeWeil.Money.NormLemma.rr q63)))
      have q371 := HeckeWeil.Money.Translate.rsub (t * Chi.mult u c.q) (cash c)
      have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q65 _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q65 (@HeckeWeil.Money.NormLemma.co₂ _ q61 q61 _ q58 (HeckeWeil.Money.NormLemma.rr q61) q293)
        (@HeckeWeil.Money.NormLemma.ticomm q61 q58)) (HeckeWeil.Money.NormLemma.tr _ _ _ q365 q366)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q65 _) (@HeckeWeil.Money.NormLemma.tiass _ q14 q65))
      have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q372
      have q374 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (@HeckeWeil.Money.NormLemma.tr _ _ q68 (@HeckeWeil.Money.NormLemma.tiass _ q66 t) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q67
        (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm q66 t)))
      have q375 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q373 q374) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q368)
      let q376 := t * (q61 * Param.X u ^ 100 * (q14 * 100)) + -(q61 * Param.P u ^ 2 * (q14 * 100))
      have q377 := HeckeWeil.Money.Translate.r_le (-(2 * cash c)) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q370) (HeckeWeil.Money.NormLemma.tr _ q376 _ q371 q375)
      have q380 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.evenPos _ 100 q55)
      have q381 := HeckeWeil.Money.DB.mulPP _ _ q380 (scale_pos c.q)
      have q382 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 199 0 q63) (HeckeWeil.Money.DB.mulPP _ _ q54 q381)
      have q396 := fun (q383 : q299 = q300) (q384 : q302 = q302) (q385 : q304 = q304) (q386 : q306 = q307) (q387 : q309 = q309) (q388 : q304 < q309) => have q390 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q298
        (@HeckeWeil.Money.payLeft 2 _ q328 q315 q298 (@HeckeWeil.Money.payRight 2 q319 q322 q325 q298 q317))) (HeckeWeil.Money.payRight _ _ _ q328 _ q330) (HeckeWeil.Money.flipEq _ _ q384) :); have q391 := (HeckeWeil.Money.stepLL _ _ _ q390
        (@HeckeWeil.Money.payLe 2 _ _ _ q304 q304 q333 (HeckeWeil.Money.payRight _ _ _ q328 _ q336) (@HeckeWeil.Money.flipEq q304 q304 q385)) :); have q392 := (HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 2 _ q320 _ q299 q300 q324 q326 (@HeckeWeil.Money.weakenEq q299 q300 q383)) q391 :); have q395 := (fun (q389 : q70 < q64) => have q393 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 1 _ q341 _ q307 q306 q342 q345 (@HeckeWeil.Money.flipEq q306 q307 q386)) (@HeckeWeil.Money.payLe 2 _ _ _ q309 q309 q347 (HeckeWeil.Money.payNeg _ _ _ _ q348) (@HeckeWeil.Money.weakenEq q309 q309 q387)))
        (@HeckeWeil.Money.stepTT _ _ _ (@HeckeWeil.Money.payLt 1 _ _ _ q304 q309 (HeckeWeil.Money.payRight _ _ _ q350 _ q351) q352 q388) (@HeckeWeil.Money.payLt 0 _ _ _ q70 q64 q355 q356 q389)) :); (HeckeWeil.Money.crash _
        (HeckeWeil.Money.stepLT _ _ _ q392 q393) :) :); (HeckeWeil.Money.refuteLt _ _ q395 :)
      have q403 := fun (q399 : q68 < 0) => have q402 := (fun (q400 : 0 ≤ q67) => have q401 := (HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q67) q400 :); (HeckeWeil.Money.absurdLe _ _ q401 q399 :) :);
        (HeckeWeil.Money.refuteLe _ _ q402 :)
      have q405 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q13 50) (HeckeWeil.Money.relax _ _ (scale_pos c.q))
      have q408 := fun (q8 : ¬-(2 * cash c) ≤ z) => have q378 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q377 q8) :); have q379 := (HeckeWeil.Money.protectCut _ q361 (HeckeWeil.Money.DB.mulScale 99 0 q63)
        (HeckeWeil.Money.NormLemma.rr q302) (HeckeWeil.Money.NormLemma.rr q304) (HeckeWeil.Money.DB.mulScale 199 0 q63) (HeckeWeil.Money.NormLemma.rr q309) q378 :); have q397 := (HeckeWeil.Money.protectCut _ q396
        (HeckeWeil.Money.DB.mulScale 99 0 q63) (HeckeWeil.Money.NormLemma.rr q302) (HeckeWeil.Money.NormLemma.rr q304) (HeckeWeil.Money.DB.mulScale 199 0 q63) (HeckeWeil.Money.NormLemma.rr q309) q378 :);
        have q398 := (HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q64) _ q70 _ (@HeckeWeil.Money.Bridge.dyadic _ q69 q72 (@HeckeWeil.Money.Bridge.left q68) 1) q382 q397 :); have q404 := (HeckeWeil.Money.DB.mulLogM _ _
        (HeckeWeil.Money.protectCut _ q403 q398) :); have q406 := (HeckeWeil.Money.protectCut _ q275 q296 q379 (HeckeWeil.Money.DB.mulLogM _ _ q398) q404 (HeckeWeil.Money.protectCut _ q403 q398) (HeckeWeil.Money.DB.mulLogP _ _ q381) q381
        (HeckeWeil.Money.DB.mulLogP _ _ q56) q405 (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) (HeckeWeil.Money.LogConst.splitLog 7 1 3 0 rfl)
        (HeckeWeil.Money.LogConst.splitLog 199 24 1 7 rfl) (HeckeWeil.Money.DB.powLog q58 2) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.mulPP _ _ q54 q56) q406 :)
      let q410 := q61 * t
      let q411 := q58 * q410
      let q412 := q14 * q411
      let q413 := Real.log q412
      let q414 := HeckeWeil.Money.scale 1 q413
      let q415 := HeckeWeil.Money.NormLemma.qp 99 0 * q412
      let q416 := Real.log q415
      let q417 := HeckeWeil.Money.scale 1 q416 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q418 := q414 + q417
      let q419 := q14 * q61
      let q420 := HeckeWeil.Money.scale 1 (Real.log q419)
      let q421 := q105 + q420
      let q422 := q60 * q419
      let q423 := HeckeWeil.Money.scale 1 (Real.log q422)
      let q424 := HeckeWeil.Money.NormLemma.qp 99 0 * q422
      let q425 := Real.log q424
      let q426 := q423 + HeckeWeil.Money.scale 1 q425
      let q427 := q421 + q426
      let q428 := q418 + q427
      let q429 := Real.log q411
      let q430 := HeckeWeil.Money.scale 1 q429
      let q431 := q93 + (HeckeWeil.Money.scale 1 (Real.log t) + q430)
      let q432 := HeckeWeil.Money.scale 1 (Real.log q410)
      have q433 := HeckeWeil.Money.payLeft _ _ _ q432 _ (HeckeWeil.Money.payLeaf 0 2 q84)
      have q434 := HeckeWeil.Money.payLeft _ _ _ q431 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q433)
      let q435 := q100 + (HeckeWeil.Money.scale 0 q84 + q432)
      let q436 := q435 + q431
      let q437 := q100 + (q91 + q432) + q431
      have q438 := HeckeWeil.Money.payScale 1 2 (q436 + q428) (q437 + q428) q84 (HeckeWeil.Money.payLeft _ _ _ q428 _ q434)
      have q439 := HeckeWeil.Money.payRight _ _ _ q436 _ (@HeckeWeil.Money.payRight 1 q427 _ q418 q79 (@HeckeWeil.Money.payLeft 1 q421 _ q426 q79 (@HeckeWeil.Money.payLeft 1 q105 q119 q420 q79 (HeckeWeil.Money.payLeaf 1 1 q79))))
      have q440 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q58 2)
      have q441 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q429)
      have q442 := HeckeWeil.Money.payRight _ _ _ q435 _ (HeckeWeil.Money.payRight _ _ _ q93 _ q441)
      let q443 := q119 + q420 + q426
      let q444 := q418 + q443
      let q445 := HeckeWeil.Money.scale 0 q429
      let q446 := q93 + (HeckeWeil.Money.scale 1 (Real.log t) + q445)
      have q447 := HeckeWeil.Money.payLeft _ _ _ q446 _ (@HeckeWeil.Money.payRight 1 _ _ q100 q84 (@HeckeWeil.Money.payLeft 1 _ q179 q432 q84 (HeckeWeil.Money.payLeaf 0 1 q84)))
      have q448 := HeckeWeil.Money.payLeft _ _ _ q446 _ (@HeckeWeil.Money.payRight 1 _ _ q100 _ (@HeckeWeil.Money.payRight 1 q432 _ q179 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      have q449 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q444 _ q447) (HeckeWeil.Money.payLeft _ _ _ q444 _ q448)
      let q451 := -q424
      let q452 := q415 + q451
      let q453 := HeckeWeil.Money.scale 1 q424
      let q454 := HeckeWeil.Money.scale 100 q422
      let q455 := HeckeWeil.Money.scale 1 q415
      let q456 := HeckeWeil.Money.scale 100 q412
      have q468 := fun (q450 : q411 ≤ 0 → 0 < q61 → 0 < q452 → q452 = q452 → q451 = q451 → q453 = q454 → 0 ≤ q60 → q455 = q456 → q419 < 0) (q457 : 0 ≤ q419) (q458 : 0 < q61) (q459 : 0 < q452) (q460 : q452 = q452) (q461 : q451 = q451)
        (q462 : q453 = q454) (q463 : 0 ≤ q60) (q464 : q455 = q456) => have q467 := (fun (q465 : q411 ≤ 0) => HeckeWeil.Money.badPair _ _ (q450 q465 q458 q459 q460 q461 q462 q463 q464) q457 :); (HeckeWeil.Money.refuteLe _ _ q467 :)
      let q478 := HeckeWeil.Money.scale 1 q451 + HeckeWeil.Money.scale 1 q452
      let q479 := q453 + q478
      have q480 := HeckeWeil.Money.payLeft _ _ _ q479 _ (@HeckeWeil.Money.payRight 1 _ _ q456 q415 (@HeckeWeil.Money.payLeft 1 _ q455 q454 q415 (@HeckeWeil.Money.payLeaf 0 1 q415)))
      let q481 := HeckeWeil.Money.scale 0 q415
      let q482 := q481 + q454
      let q483 := q456 + q482 + q479
      have q484 := HeckeWeil.Money.payScale 1 1 q483 (q456 + (q455 + q454) + q479) q415 q480
      let q485 := HeckeWeil.Money.scale 200 q412
      let q486 := q485 + q482 + q479
      have q487 := HeckeWeil.Money.payScale 1 100 q483 q486 q412 (@HeckeWeil.Money.payLeft 100 _ _ q479 q412 (@HeckeWeil.Money.payLeft 100 q456 _ q482 q412 (@HeckeWeil.Money.payLeaf 100 100 q412)))
      have q489 := HeckeWeil.Money.payLeft _ _ _ q479 _ (@HeckeWeil.Money.payRight 100 _ q482 q485 q422 (@HeckeWeil.Money.payRight 100 _ q454 q481 q422 (@HeckeWeil.Money.payLeaf 0 100 q422)))
      let q490 := HeckeWeil.Money.scale 0 q422
      let q491 := q485 + (q481 + q490)
      let q492 := q491 + q479
      have q493 := HeckeWeil.Money.payScale 1 100 q492 q486 q422 q489
      have q494 := HeckeWeil.Money.payScale 1 1 q492 (q491 + (HeckeWeil.Money.scale 2 q424 + q478)) q424 (@HeckeWeil.Money.payRight 1 q479 _ q491 q424 (@HeckeWeil.Money.payLeft 1 q453 _ q478 q424 (@HeckeWeil.Money.payLeaf 1 1 q424)))
      have q496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q452) _ (HeckeWeil.Money.payLeaf 0 1 q451)
      have q497 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q424) _ q496
      have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q451 + HeckeWeil.Money.scale 1 q452) _ (HeckeWeil.Money.payLeaf 1 1 q424)
      have q499 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q491 _ q498)
      have q502 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q451) _ (HeckeWeil.Money.payLeaf 0 1 q452)
      have q503 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payRight _ _ _ q453 _ q502)
      have q504 := HeckeWeil.Money.payLeft _ _ _ (q453 + (HeckeWeil.Money.scale 0 q451 + HeckeWeil.Money.scale 0 q452)) _ (@HeckeWeil.Money.payRight 1 _ _ q485 q415 (@HeckeWeil.Money.payLeft 1 q481 q455 q490 q415
        (@HeckeWeil.Money.payLeaf 0 1 q415)))
      have q505 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q504 (@HeckeWeil.Money.payRight 1 _ _ _ q451 (@HeckeWeil.Money.payRight 1 _ _ q453 q451 (@HeckeWeil.Money.payLeft 1 _ _ _ q451 (HeckeWeil.Money.payLeaf 0 1 q451))))
      let q507 := q485 + (q455 + q490)
      have q508 := HeckeWeil.Money.payZero 1 (q507 + (q453 + (HeckeWeil.Money.scale 1 q451 + HeckeWeil.Money.scale 0 q452)))
      have q509 := HeckeWeil.Money.payRight _ _ _ q507 _ (@HeckeWeil.Money.payRight 1 _ q478 q453 q452 (@HeckeWeil.Money.payRight 1 _ _ _ q452 (HeckeWeil.Money.payLeaf 0 1 q452)))
      have q511 := HeckeWeil.Money.payLeft _ _ _ q479 _ (@HeckeWeil.Money.payRight 100 _ _ q485 q422 (@HeckeWeil.Money.payRight 100 q490 q454 q455 q422 (@HeckeWeil.Money.payLeaf 0 100 q422)))
      have q518 := fun (q513 : 0 ≤ q419) (q514 : 0 < q61) => have q517 := (fun (q515 : q14 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q515 q514) q513 :); (HeckeWeil.Money.refuteLt _ _ q517 :)
      have q520 := HeckeWeil.Money.payLeft _ _ _ (q455 + q454) _ (HeckeWeil.Money.payLeaf 100 100 q412)
      have q521 := HeckeWeil.Money.payZero 100 (q456 + (q455 + q454) + q479)
      have q526 := fun (q469 : q411 ≤ 0) (q470 : 0 < q61) (q471 : 0 < q452) (q472 : q452 = q452) (q473 : q451 = q451) (q474 : q453 = q454) (q475 : 0 ≤ q60) (q476 : q455 = q456) => have q488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q484 q487
        (HeckeWeil.Money.weakenEq _ _ q476) :); have q495 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q493 q494 (HeckeWeil.Money.flipEq _ _ q474) :); have q500 := (HeckeWeil.Money.payLe _ _ _ _ _ _
        (HeckeWeil.Money.payRight _ _ _ q491 _ q497) q499 (HeckeWeil.Money.weakenEq _ _ q473) :); have q501 := (HeckeWeil.Money.stepLL _ _ _ q488 (HeckeWeil.Money.stepLL _ _ _ q495 q500) :);
        have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q503 q505 (HeckeWeil.Money.weakenEq _ _ q472) :); have q510 := (HeckeWeil.Money.stepLT _ _ _ q506 (HeckeWeil.Money.payLt _ _ _ _ _ _ q508 q509 q471) :); have q525 := (fun
        (q477 : 0 ≤ q419) => have q512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q511 (HeckeWeil.Money.DB.mulNN _ _ q475 q477) :); have q519 := (HeckeWeil.Money.DB.mulNB _ _
        (HeckeWeil.Money.protectCut _ q518 q477 q470) q469 :); have q522 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q479 _ q520) q521 q519 :); have q523 := (HeckeWeil.Money.stepTL _ _ _ q510
        (HeckeWeil.Money.stepLL _ _ _ q512 q522) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q501 q523) :) :); (HeckeWeil.Money.refuteLe _ _ q525 :)
      have q535 := fun (q527 : 0 < q11) (q528 : q10 ≤ q14) (q529 : q10 = q11) => have q531 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q11 q10 q18 q20 (@HeckeWeil.Money.flipEq q10 q11 q529))
        (@HeckeWeil.Money.payLe 1 _ _ _ q10 q14 q20 (@HeckeWeil.Money.payLeft 1 _ _ _ q14 (@HeckeWeil.Money.payLeaf 1 1 q14)) q528) :); have q534 := (fun (q530 : q14 < 0) => have q532 := (HeckeWeil.Money.stepTT _ _ _
        (@HeckeWeil.Money.payLt 0 _ _ _ q14 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q14 (@HeckeWeil.Money.payLeaf 1 1 q14)) (@HeckeWeil.Money.payZero 1 _) q530) (@HeckeWeil.Money.payLt 0 _ _ _ _ q11 (@HeckeWeil.Money.payZero 1 _) q18 q527) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q531 q532) :) :); (HeckeWeil.Money.refuteLt _ _ q534 :)
      have q536 := HeckeWeil.Money.protectCut _ q535 (HeckeWeil.Money.DB.mulPP _ _ q45 q53) q35 (HeckeWeil.Money.DB.rpLog _ _ _ q27 q28)
      have q537 := HeckeWeil.Money.DB.mulNN _ _ q536 (HeckeWeil.Money.relax _ _ (scale_pos c.q))
      have q538 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q66 t
      have q539 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
      have q540 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q539 (@HeckeWeil.Money.NormLemma.tr _ _ q412 (@HeckeWeil.Money.NormLemma.tiass q14 q65 t) (@HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ q411 (HeckeWeil.Money.NormLemma.rr q14)
        (@HeckeWeil.Money.NormLemma.tiass q58 q61 t)))
      have q541 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (HeckeWeil.Money.NormLemma.tr _ _ _ q538 q540)
      have q542 := HeckeWeil.Money.NormLemma.ticomm q62 (HeckeWeil.Money.NormLemma.qp 99 0 * q14)
      have q543 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q14 q62
      have q544 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q14 q62) (@HeckeWeil.Money.NormLemma.tr _ _ q422 (@HeckeWeil.Money.NormLemma.tiass q60 q61 q14) (@HeckeWeil.Money.NormLemma.co₂ _ q60 q60 _ q419
        (@HeckeWeil.Money.NormLemma.rr q60) (@HeckeWeil.Money.NormLemma.ticomm q61 q14)))
      have q545 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q539 q544
      have q546 := HeckeWeil.Money.NormLemma.tr _ _ _ q542 (HeckeWeil.Money.NormLemma.tr _ _ _ q543 q545)
      have q547 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q367 q546)
      have q548 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q373 q541) q547
      have q549 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ q376 _ q371 q548) (HeckeWeil.Money.NormLemma.rr 0)
      let q555 := q179 + q432
      let q556 := q100 + q555
      have q557 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log t) + q445) _ (HeckeWeil.Money.payLeaf 1 1 q80)
      have q558 := HeckeWeil.Money.payLeft _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q557)
      have q559 := HeckeWeil.Money.payLeft _ _ _ q445 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
      have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q80) _ q559
      have q561 := HeckeWeil.Money.payLeft _ _ _ q444 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q560)
      have q567 := fun (q562 : 0 < q411) (q563 : 0 ≤ q58) => have q566 := (fun (q564 : q410 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q563 q564) q562 :); (HeckeWeil.Money.refuteLe _ _ q566 :)
      have q571 := HeckeWeil.Money.payRight _ _ _ (q556 + (HeckeWeil.Money.scale 2 q80 + (HeckeWeil.Money.scale 2 (Real.log t) + q445))) _ (@HeckeWeil.Money.payLeft 1 _ q418 q443 q413 (@HeckeWeil.Money.payLeft 1 _ q414 q417 q413
        (@HeckeWeil.Money.payLeaf 0 1 q413)))
      let q572 := HeckeWeil.Money.scale 0 q413 + q417 + q443
      let q573 := HeckeWeil.Money.scale 2 q99 + q555
      have q574 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (Real.log t)) _ (HeckeWeil.Money.payLeaf 0 1 q429)
      have q575 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q80) _ q574
      have q576 := HeckeWeil.Money.payLeft _ _ _ q572 _ (HeckeWeil.Money.payRight _ _ _ q573 _ q575)
      have q577 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q99 (@HeckeWeil.Money.payLeft 1 q556 _ _ q99 (@HeckeWeil.Money.payLeft 1 q100 _ q555 q99 (HeckeWeil.Money.payLeaf 1 1 q99)))) q576
      have q589 := fun (q578 : q455 = q456) (q579 : q453 = q454) (q580 : q451 = q451) (q581 : q452 = q452) (q582 : 0 < q452) (q583 : 0 ≤ q422) => have q585 := (HeckeWeil.Money.stepLL _ _ _
        (@HeckeWeil.Money.payLe 1 _ q483 q486 q455 q456 q484 q487 (@HeckeWeil.Money.weakenEq q455 q456 q578)) (@HeckeWeil.Money.stepLL q486 _ _ (@HeckeWeil.Money.payLe 1 q486 q492 _ q454 q453 q493 q494
        (@HeckeWeil.Money.flipEq q453 q454 q579)) (@HeckeWeil.Money.payLe 1 _ _ _ q451 q451 (HeckeWeil.Money.payRight _ _ _ q491 _ q497) q499 (@HeckeWeil.Money.weakenEq q451 q451 q580))) :); have q588 := (fun (q584 : q412 ≤ 0) =>
        have q586 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q452 q452 q503 q505 (@HeckeWeil.Money.weakenEq q452 q452 q581)) (@HeckeWeil.Money.payLt 0 _ _ _ _ q452 q508 q509 q582))
        (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 100 _ _ _ _ q422 (@HeckeWeil.Money.payZero 100 _) q511 q583) (@HeckeWeil.Money.payLe 100 _ _ _ q412 _ (HeckeWeil.Money.payLeft _ _ _ q479 _ q520) q521 q584)) :);
        (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q585 q586) :) :); (HeckeWeil.Money.refuteLe _ _ q588 :)
      have q590 := HeckeWeil.Money.DB.mulNN _ _ (HeckeWeil.Money.DB.evenNN q58 1) q537
      have q593 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q416)
      have q594 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q413) _ q593
      let q595 := HeckeWeil.Money.scale 2 (Real.log t) + q430
      let q596 := q573 + (HeckeWeil.Money.scale 2 q80 + q595)
      have q597 := HeckeWeil.Money.payRight _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q594)
      have q598 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
      let q599 := HeckeWeil.Money.scale 0 q416
      have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q413) _ (HeckeWeil.Money.payRight _ _ _ q599 _ q598)
      have q601 := HeckeWeil.Money.payRight _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q600)
      have q602 := HeckeWeil.Money.payLeft _ _ _ (q599 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q413)
      have q603 := HeckeWeil.Money.payRight _ _ _ q596 _ (HeckeWeil.Money.payLeft _ _ _ q443 _ q602)
      let q609 := q414 + (q599 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
      let q610 := q609 + q443
      have q611 := HeckeWeil.Money.payLeft _ _ _ q555 _ (HeckeWeil.Money.payLeaf 1 1 q99)
      have q612 := HeckeWeil.Money.payLeft _ _ _ (q93 + q595) _ q611
      have q613 := HeckeWeil.Money.payLeft _ _ _ q610 _ (@HeckeWeil.Money.payRight 1 _ _ q573 q80 (@HeckeWeil.Money.payLeft 1 q93 _ q595 q80 (HeckeWeil.Money.payLeaf 1 1 q80)))
      have q614 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q610 _ q612) q613
      have q615 := HeckeWeil.Money.payRight _ _ _ q609 _ (@HeckeWeil.Money.payLeft 1 _ _ q426 _ (@HeckeWeil.Money.payRight 1 q420 _ q119 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      let q616 := q556 + (q93 + q595)
      have q622 := fun (q617 : 0 < q412) (q618 : 0 ≤ q411) => have q621 := (fun (q619 : q14 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q619 q618) q617 :); (HeckeWeil.Money.refuteLe _ _ q621 :)
      have q627 := HeckeWeil.Money.payRight _ _ _ q609 _ (@HeckeWeil.Money.payLeft 1 q421 _ q426 q79 (@HeckeWeil.Money.payLeft 1 q105 q119 q420 q79 (HeckeWeil.Money.payLeaf 1 1 q79)))
      have q628 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q616 _ q627) (HeckeWeil.Money.payRight _ _ _ q616 _ q615)
      have q629 := HeckeWeil.Money.payRight _ _ _ q609 _ (@HeckeWeil.Money.payRight 1 q426 _ q421 _ (@HeckeWeil.Money.payLeft 1 q423 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
      have q631 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q616 _ (@HeckeWeil.Money.payLeft 1 _ q609 q427 _ (@HeckeWeil.Money.payRight 1 _ _ q414 _ (HeckeWeil.Money.payRight _ _ _ q599 _ q598))))
        (HeckeWeil.Money.payRight _ _ _ q616 _ q629)
      let q632 := q414 + (q599 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
      have q633 := HeckeWeil.Money.payRight _ _ _ q632 _ (@HeckeWeil.Money.payRight 1 q426 _ q421 q425 (@HeckeWeil.Money.payRight 1 _ _ q423 q425 (@HeckeWeil.Money.payLeaf 1 1 q425)))
      let q637 := q632 + (q421 + (q423 + HeckeWeil.Money.scale 2 q425))
      have q638 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payRight 1 q431 _ q556 _ (@HeckeWeil.Money.payRight 1 _ q595 q93 _ (@HeckeWeil.Money.payLeft 1 _ _ q430 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t)))))
      have q639 := HeckeWeil.Money.payLeft _ _ _ q637 _ (@HeckeWeil.Money.payLeft 1 q556 _ q431 q84 (@HeckeWeil.Money.payRight 1 q555 _ q100 q84 (@HeckeWeil.Money.payLeft 1 q179 q91 q432 q84 (HeckeWeil.Money.payLeaf 1 1 q84))))
      have q645 := fun (q640 : 0 < q410) (q641 : 0 ≤ q61) => have q644 := (fun (q642 : t ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q641 q642) q640 :); (HeckeWeil.Money.refuteLe _ _ q644 :)
      have q647 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ (HeckeWeil.Money.NormLemma.rr t) q293
      have q648 := HeckeWeil.Money.Translate.yes _ _ q647 (And.right ht)
      have q654 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q451 + HeckeWeil.Money.scale 1 q452) _ (@HeckeWeil.Money.payRight 1 _ q453 q455 q424 (@HeckeWeil.Money.payLeaf 0 1 q424))
      have q656 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q424) _ (HeckeWeil.Money.payLeaf 1 1 q415)
      have q657 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q451 + HeckeWeil.Money.scale 0 q452) _ q656
      have q658 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q452) _ (HeckeWeil.Money.payLeaf 0 1 q451)
      have q659 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q415 + HeckeWeil.Money.scale 0 q424) _ q658
      have q665 := fun (q650 : q451 = q451) (q651 : q452 = q452) (q652 : 0 < q452) => have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q478 _ q451 q496) (HeckeWeil.Money.payNeg _ _ _ _ q654)
        (HeckeWeil.Money.weakenEq _ _ q650) :); have q660 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q452 q502) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q657 q659) (HeckeWeil.Money.weakenEq _ _ q651) :);
        have q664 := (fun (q653 : q415 ≤ q424) => have q661 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q478 q415 q656) (@HeckeWeil.Money.payLeft 1 _ _ q478 q424 (@HeckeWeil.Money.payRight 1 _ q453 q455 q424
        (@HeckeWeil.Money.payLeaf 0 1 q424))) q653 :); have q662 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q452 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ q478 _ q452
        (@HeckeWeil.Money.payRight 1 _ _ _ q452 (HeckeWeil.Money.payLeaf 0 1 q452))) q652) q661 :); have q663 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q655 q660) q662 :); (HeckeWeil.Money.crash _ q663 :) :);
        (HeckeWeil.Money.refuteLe _ _ q664 :)
      have q672 := fun (q409 : ¬z ≤ 0) => have q550 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q549 q409) :); have q551 := (HeckeWeil.Money.protectCut _ q468 (HeckeWeil.Money.protectCut _ q526) q537
        (scale_pos c.q) q550 (HeckeWeil.Money.NormLemma.rr q452) (HeckeWeil.Money.NormLemma.rr q451) (HeckeWeil.Money.DB.mulScale 99 0 q422) (HeckeWeil.Money.DB.evenNN q58 1) (HeckeWeil.Money.DB.mulScale 99 0 q412) :);
        have q552 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q551) :); have q553 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q444 _ q442) q449 q552 :);
        have q554 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q438 q439 q440) q553 :); have q568 := (HeckeWeil.Money.protectCut _ q567 q551 (HeckeWeil.Money.DB.evenNN q13 50) :);
        have q569 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q568) :); have q570 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q444 _ q448)
        (HeckeWeil.Money.payPlus _ _ _ _ _ _ q558 q561) q569 :); have q591 := (HeckeWeil.Money.protectCut _ q589 (HeckeWeil.Money.DB.mulScale 99 0 q412) (HeckeWeil.Money.DB.mulScale 99 0 q422) (HeckeWeil.Money.NormLemma.rr q451)
        (HeckeWeil.Money.NormLemma.rr q452) q550 q590 :); have q592 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q591) :); have q604 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q412) q591 :);
        have q605 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q604) :); have q606 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q597 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q601 q603) q605 :);
        have q607 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q571 q577 q592) q606 :); have q608 := (HeckeWeil.Money.stepLL _ _ _ q554 (HeckeWeil.Money.stepLL _ _ _ q570 q607) :);
        have q623 := (HeckeWeil.Money.protectCut _ q622 q591 (HeckeWeil.Money.relax _ _ q551) :); have q624 := (HeckeWeil.Money.DB.mulPP _ _ q623 (scale_pos c.q) :); have q625 := (HeckeWeil.Money.flipEq _ _
        (HeckeWeil.Money.DB.mulLogP _ _ q624) :); have q626 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q614 (HeckeWeil.Money.payRight _ _ _ q616 _ q615) q625 :); have q630 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q628
        (HeckeWeil.Money.payRight _ _ _ q616 _ q629) (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulLogP q60 q419 (@HeckeWeil.Money.DB.mulPP q60 q419 q380 q624))) :); have q634 := (HeckeWeil.Money.DB.Same.pos
        (HeckeWeil.Money.DB.scaleSame 99 0 q422) (HeckeWeil.Money.DB.mulPP _ _ q380 q624) :); have q635 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q634) :); have q636 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q631
        (HeckeWeil.Money.payRight _ _ _ q616 _ q633) q635 :); have q646 := (HeckeWeil.Money.protectCut _ q645 q568 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q649 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q638 q639
        (HeckeWeil.Money.DB.logPosLe _ _ q646 q648) :); have q666 := (HeckeWeil.Money.protectCut _ q665 (HeckeWeil.Money.NormLemma.rr q451) (HeckeWeil.Money.NormLemma.rr q452) q550 :); have q667 := (HeckeWeil.Money.Bridge.cmpLt _ _ _
        (HeckeWeil.Money.Bridge.right q424) _ _ _ (HeckeWeil.Money.Bridge.right q415) q634 q666 :); have q668 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q637 q437 q425 q633)
        (@HeckeWeil.Money.payRight 1 _ q428 q437 q416 (@HeckeWeil.Money.payLeft 1 q632 q418 q427 q416 (@HeckeWeil.Money.payRight 1 _ q417 q414 q416 q593))) q667 :); have q669 := (HeckeWeil.Money.stepLT _ _ _ q636
        (HeckeWeil.Money.stepLT _ _ _ q649 q668) :); have q670 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q626 q630) q669 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q608 q670) :)
      have q673 := And.intro (Classical.byContradiction q408) (Classical.byContradiction q672)
      exact q0 (Eq.mpr (id q5) (Eq.mpr (id q7) q673))); intro hz)
  obtain ⟨x,hx,kx,wt⟩ := (m.path w).weighted (c.P.stable_red _ (m.calA w t).stable) hz.1 hz.2
    (fun i h => c.P.red_mono _ (antitone_cut _ (by
      rw [pull, div_le_iff₀ (Chi.mult_pos ..), ← c.cash_eq, ← le_sub_iff_add_le]
      exact h))) (fun i h => c.P.red_mono _ (antitone_cut _ (by
        rw [pull, le_div_iff₀ (Chi.mult_pos ..), ← c.cash_eq, ← sub_le_iff_le_add]
        exact h.le)))
  rw [c.walk_last, c.walk_zero] at wt
  rw [c.dose.hi] at hx kx
  have hm : c.dose.g.mesh ≤ scale c.q / u.P ^ 2 := Chi.mesh ..
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := t * Chi.mult u c.q
   let q3 := HeckeWeil.Money.scale 1 x
   let q4 : ℝ := Nat.cast (Param.r u)
   let q5 := Real.log q4
   let q6 := q4 ^ 100
   let q7 := q6 ^ 2
   let q8 := scale c.q
   let q9 := q7 * q8
   let q10 := q5 * q9
   let q11 := HeckeWeil.Money.NormLemma.qp 99 0 * q10
   let q12 := -q11
   let q13 := HeckeWeil.Money.scale 1 q12
   let q14 := q6 * q8
   let q15 := t * (q5 * q14)
   let q16 := HeckeWeil.Money.NormLemma.qp 99 0 * q15
   let q17 := q16 + q12
   let q18 := HeckeWeil.Money.scale 1 q17
   let q19 := -q17
   let q20 := HeckeWeil.Money.scale 1 q19
   let q21 := q18 + q20
   let q22 := q3 + q13 + q21
   let q23 := HeckeWeil.Money.scale 1 q11
   let q24 := HeckeWeil.Money.scale 1 q16
   let q25 := q23 + q24
   let q26 := -q16
   let q27 := q11 + q26
   have q28 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 0 1 q26)
   have q29 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ q25 _ q28)
   have q30 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q26 + HeckeWeil.Money.scale 1 q27) _ (@HeckeWeil.Money.payRight 1 _ q24 q23 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))
   have q31 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q30)
   have q32 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q26)
   let q33 := HeckeWeil.Money.scale 0 q16
   have q34 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 0 1 q27)
   have q35 := HeckeWeil.Money.payLeft _ _ _ q22 _ (HeckeWeil.Money.payRight _ _ _ (q23 + q33) _ q34)
   have q36 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q26 + HeckeWeil.Money.scale 0 q27) _ (@HeckeWeil.Money.payLeft 1 q23 _ q33 q11 (@HeckeWeil.Money.payLeaf 1 1 q11))
   have q37 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q36) (@HeckeWeil.Money.payLeft 1 _ _ q22 q26 (@HeckeWeil.Money.payRight 1 _ _ _ q26 (@HeckeWeil.Money.payLeft 1 _ _ _ q26
     (HeckeWeil.Money.payLeaf 0 1 q26))))
   have q38 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q27)
   let q39 := HeckeWeil.Money.scale 1 q26
   let q40 := q39 + HeckeWeil.Money.scale 0 q27
   have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q11 + q33 + q40) _ (@HeckeWeil.Money.payLeft 1 _ _ q21 q12 (@HeckeWeil.Money.payRight 1 _ q13 q3 q12 (@HeckeWeil.Money.payLeaf 0 1 q12)))
   let q42 := q3 + HeckeWeil.Money.scale 0 q12
   have q43 := HeckeWeil.Money.payLeft _ _ _ (q42 + q21) _ (@HeckeWeil.Money.payLeft 1 _ _ q40 q11 (@HeckeWeil.Money.payLeft 1 q23 _ q33 q11 (@HeckeWeil.Money.payLeaf 1 1 q11)))
   have q44 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q12)
   have q45 := HeckeWeil.Money.payLe _ _ _ _ _ _ q41 (HeckeWeil.Money.payNeg _ _ _ _ q43) q44
   have q46 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q37 q38) q45
   have q47 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q29 q31 q32) q46
   have q48 := HeckeWeil.Money.payRight _ _ _ (q23 + q33 + q40) _ (@HeckeWeil.Money.payRight 1 _ q21 q42 q17 (@HeckeWeil.Money.payLeft 1 _ q18 q20 q17 (@HeckeWeil.Money.payLeaf 0 1 q17)))
   have q49 := HeckeWeil.Money.payLeft _ _ _ (q42 + (HeckeWeil.Money.scale 0 q17 + q20)) _ (@HeckeWeil.Money.payLeft 1 _ q25 q40 q16 (@HeckeWeil.Money.payRight 1 q33 q24 q23 q16 (@HeckeWeil.Money.payLeaf 0 1 q16)))
   let q50 := q25 + q40
   have q51 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q17 + q20) _ (@HeckeWeil.Money.payRight 1 _ q13 q3 q12 (@HeckeWeil.Money.payLeaf 0 1 q12))
   have q52 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q49 (HeckeWeil.Money.payRight _ _ _ q50 _ q51)
   have q53 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q17)
   have q54 := HeckeWeil.Money.payRight _ _ _ (q3 + q13) _ (@HeckeWeil.Money.payLeft 1 _ q18 q20 q17 (@HeckeWeil.Money.payLeaf 0 1 q17))
   have q55 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q50 _ q54)
   have q56 := HeckeWeil.Money.payRight _ _ _ (q3 + q13) _ (@HeckeWeil.Money.payRight 1 q20 _ q18 q19 (@HeckeWeil.Money.payLeaf 1 1 q19))
   have q57 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q19)
   have q58 := HeckeWeil.Money.payLe _ _ _ _ _ _ q55 (HeckeWeil.Money.payRight _ _ _ q50 _ q56) q57
   have q59 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q52 q53) q58
   have q60 := HeckeWeil.Money.payLeft _ _ _ q13 _ (HeckeWeil.Money.payLeaf 0 1 x)
   have q61 := HeckeWeil.Money.payLeft _ _ _ (q18 + HeckeWeil.Money.scale 2 q19) _ q60
   have q62 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q63 := HeckeWeil.Money.NormLemma.tr _ _ _ q62 (HeckeWeil.Money.NormLemma.rpnat q4 99)
   have q64 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X u) 100) q63
   have q65 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q64 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q66 := HeckeWeil.Money.NormLemma.tr _ _ _ q65 (HeckeWeil.Money.NormLemma.rpnat q6 1)
   have q67 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X u ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 2))) :) _ (HeckeWeil.Money.Translate.rpowN (Param.P u) 2) q66
   have q68 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q67
   have q69 := HeckeWeil.Money.NormLemma.tr _ _ _ q68 (HeckeWeil.Money.NormLemma.ticomm q8 q7)
   have q70 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q71 := HeckeWeil.Money.NormLemma.ticomm q5 (HeckeWeil.Money.NormLemma.qp 99 0)
   have q72 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q69 (HeckeWeil.Money.NormLemma.tr _ _ _ q70 q71)
   have q73 := HeckeWeil.Money.NormLemma.tr _ _ _ q72 (@HeckeWeil.Money.NormLemma.tr _ _ q11 (@HeckeWeil.Money.NormLemma.ticomm q9 _) (@HeckeWeil.Money.NormLemma.tiass _ q5 q9))
   have q74 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q14 _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q14 (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ q6 (HeckeWeil.Money.NormLemma.rr q8) q64)
     (@HeckeWeil.Money.NormLemma.ticomm q8 q6)) (HeckeWeil.Money.NormLemma.tr _ _ _ q70 q71)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q14 _) (@HeckeWeil.Money.NormLemma.tiass _ q5 q14))
   have q75 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q74
   have q76 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) (@HeckeWeil.Money.NormLemma.tr _ _ q16 (@HeckeWeil.Money.NormLemma.tiass _ _ t) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q15
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.ticomm _ t)))
   have q77 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76)
   have q78 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q73 q77
   let q79 := q8 * Param.P u ^ 2 * (q5 * 100)
   let q80 := t * (q8 * Param.X u ^ 100 * (q5 * 100))
   have q81 := HeckeWeil.Money.NormLemma.tr _ (q79 + -q80) _ (HeckeWeil.Money.Translate.rsub (cash c) q2) q78
   have q82 := HeckeWeil.Money.Translate.r_le _ _ _ _ q81 (HeckeWeil.Money.NormLemma.rr x)
   let q85 := q39 + HeckeWeil.Money.scale 1 q27
   let q86 := q25 + q85
   have q87 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q13) _ (@HeckeWeil.Money.payRight 1 q20 _ q18 q19 (@HeckeWeil.Money.payLeaf 1 1 q19))
   have q88 := HeckeWeil.Money.NormLemma.tr _ (q80 + -q79) _ (HeckeWeil.Money.Translate.rsub q2 (cash c)) (@HeckeWeil.Money.NormLemma.co₂ _ q80 q16 _ q12 (HeckeWeil.Money.NormLemma.tr _ _ _ q75 q76)
     (@HeckeWeil.Money.NormLemma.co _ q79 q11 q73))
   have q89 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q88)
   have q90 := HeckeWeil.Money.NormLemma.tr _ _ _ q89 (HeckeWeil.Money.NormLemma.pl0' q19)
   have q91 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rsub _ _) q90
   have q92 := HeckeWeil.Money.Translate.r_le _ _ _ _ q91 (HeckeWeil.Money.NormLemma.rr x)
   have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q86 _ q87) (@HeckeWeil.Money.payRight 1 _ q22 q86 x (@HeckeWeil.Money.payLeft 1 _ _ q21 x q60)) (HeckeWeil.Money.Translate.yes _ _ q92 hx)
   have q96 := fun (q1 : ¬cash c - q2 ≤ x) => have q83 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q82 q1) :); have q84 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q50 _ q61)
     (@HeckeWeil.Money.payLeft 1 q50 _ _ q27 (@HeckeWeil.Money.payRight 1 q40 _ q25 q27 (@HeckeWeil.Money.payRight 1 _ _ q39 q27 (HeckeWeil.Money.payLeaf 0 1 q27)))) q83 :); have q94 := (HeckeWeil.Money.stepLT _ _ _ q59
     (HeckeWeil.Money.stepTL _ _ _ q84 q93) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q47 q94) :)
   let q98 := HeckeWeil.Money.scale 0 q5
   let q99 := Real.log q6
   let q100 := HeckeWeil.Money.scale 2 q99
   let q101 := Real.log q7
   let q102 := HeckeWeil.Money.scale 1 q101
   let q103 := q100 + q102
   let q104 := q98 + q103
   let q105 := Real.log q8
   let q106 := HeckeWeil.Money.scale 1 q105
   let q107 := q7⁻¹
   let q108 := Real.log q107
   let q109 := q107 * q8
   let q110 := Real.log q109
   let q111 := HeckeWeil.Money.scale 1 q110
   let q112 := q106 + (HeckeWeil.Money.scale 1 q108 + q111)
   have q113 := HeckeWeil.Money.payScale 2 100 (q104 + q112) (HeckeWeil.Money.scale 200 q5 + q103 + q112) q5 (@HeckeWeil.Money.payLeft 200 _ _ _ q5 (@HeckeWeil.Money.payLeft 200 _ _ _ q5 (@HeckeWeil.Money.payLeaf 0 200 q5)))
   have q114 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 2 q103 _ q98 q99 (@HeckeWeil.Money.payLeft 2 q100 _ q102 q99 (@HeckeWeil.Money.payLeaf 2 2 q99)))
   have q115 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
   have q116 := HeckeWeil.Money.payLeft _ _ _ q112 _ (@HeckeWeil.Money.payRight 1 q103 _ q98 q101 (@HeckeWeil.Money.payRight 1 q102 _ q100 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
   have q117 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q6 2)
   have q118 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q99 q114) q116 q117
   let q119 := HeckeWeil.Money.scale 2 q101
   have q120 := HeckeWeil.Money.payRight _ _ _ (q98 + (q100 + q119)) _ (@HeckeWeil.Money.payRight 1 _ _ q106 q108 (@HeckeWeil.Money.payLeft 1 _ _ q111 q108 (@HeckeWeil.Money.payLeaf 0 1 q108)))
   let q121 := HeckeWeil.Money.scale 0 q108
   have q122 := HeckeWeil.Money.payLeft _ _ _ (q106 + (q121 + q111)) _ (@HeckeWeil.Money.payRight 1 q103 _ q98 q101 (@HeckeWeil.Money.payRight 1 q102 q119 q100 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
   have q123 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payNeg _ _ _ _ q122) (@HeckeWeil.Money.weakenEq q108 _ (@Real.log_inv q7))
   have q124 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q114 q115) (HeckeWeil.Money.stepLL _ _ _ q118 q123)
   have q125 := HeckeWeil.Money.payRight _ _ _ q104 _ (@HeckeWeil.Money.payRight 1 _ _ q106 q110 (@HeckeWeil.Money.payRight 1 _ q111 q121 q110 (@HeckeWeil.Money.payLeaf 0 1 q110)))
   let q126 := HeckeWeil.Money.scale 0 q110
   have q127 := HeckeWeil.Money.payLeft _ _ _ q126 _ (HeckeWeil.Money.payLeaf 0 1 q108)
   have q128 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q127)
   have q129 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 (@HeckeWeil.Money.payRight 1 _ _ q104 q105 (@HeckeWeil.Money.payLeft 1 q106 _ _ q105 (@HeckeWeil.Money.payLeaf 1 1 q105)))
   let q133 := q27 + q8
   have q138 := @ActData.nf E u d
   have q139 := @ActData.gal E u d
   let q140 := Levels.mesh (dose c).g
   let q141 := q19 + q140
   let q146 := q13 + q18
   let q147 := HeckeWeil.Money.scale 1 q133 + q146
   let q148 := HeckeWeil.Money.scale 1 q109
   let q149 := HeckeWeil.Money.scale 1 q141 + q148
   let q150 := q20 + HeckeWeil.Money.scale 1 q140 + q149
   let q151 := q147 + q150
   have q152 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q8 + q23)) _ (@HeckeWeil.Money.payLeft 1 q24 _ q85 q16 (@HeckeWeil.Money.payLeaf 1 1 q16))
   have q153 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q152)
   let q154 := HeckeWeil.Money.scale 2 q16
   have q155 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q27) _ (HeckeWeil.Money.payLeaf 1 1 q26)
   have q156 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q8 + q23)) _ (HeckeWeil.Money.payRight _ _ _ q154 _ q155)
   let q158 := q154 + q85
   have q159 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q8) _ (HeckeWeil.Money.payLeaf 0 1 q11)
   have q160 := HeckeWeil.Money.payLeft _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q3 _ q159)
   have q161 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q160) (HeckeWeil.Money.payLeft _ _ _ q151 _ q156)
   let q162 := HeckeWeil.Money.scale 0 q11
   have q163 := HeckeWeil.Money.payRight _ _ _ (q3 + (HeckeWeil.Money.scale 1 q8 + q162)) _ (@HeckeWeil.Money.payRight 1 q85 _ q154 q27 (@HeckeWeil.Money.payRight 1 _ _ q39 q27 (@HeckeWeil.Money.payLeaf 1 1 q27)))
   let q165 := q3 + (HeckeWeil.Money.scale 0 q8 + q162)
   have q166 := HeckeWeil.Money.payRight _ _ _ q165 _ (@HeckeWeil.Money.payRight 1 q85 _ q154 q27 (@HeckeWeil.Money.payRight 1 _ _ q39 q27 (@HeckeWeil.Money.payLeaf 1 1 q27)))
   have q167 := HeckeWeil.Money.payLeft _ _ _ (q154 + (q39 + HeckeWeil.Money.scale 2 q27)) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q8 (@HeckeWeil.Money.payLeft 1 _ _ q162 q8 (@HeckeWeil.Money.payLeaf 0 1 q8)))
   have q168 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q151 _ q166) (HeckeWeil.Money.payLeft _ _ _ q151 _ q167)
   have q169 := HeckeWeil.Money.payRight _ _ _ (q165 + q158) _ (@HeckeWeil.Money.payLeft 1 q147 _ q150 q133 (@HeckeWeil.Money.payLeft 1 _ _ q146 q133 (@HeckeWeil.Money.payLeaf 1 1 q133)))
   let q171 := HeckeWeil.Money.scale 2 q133
   let q172 := q171 + q146
   let q173 := q172 + q150
   have q174 := HeckeWeil.Money.payLeft _ _ _ q173 _ (@HeckeWeil.Money.payLeft 1 q165 _ q158 q11 (@HeckeWeil.Money.payRight 1 _ _ q3 q11 (@HeckeWeil.Money.payRight 1 q162 q23 _ q11 (HeckeWeil.Money.payLeaf 0 1 q11))))
   have q175 := HeckeWeil.Money.payLeft _ _ _ q150 _ (@HeckeWeil.Money.payRight 1 q146 _ q171 q12 (@HeckeWeil.Money.payLeft 1 q13 _ q18 q12 (@HeckeWeil.Money.payLeaf 1 1 q12)))
   let q176 := q3 + (HeckeWeil.Money.scale 0 q8 + q23)
   have q177 := HeckeWeil.Money.payRight _ _ _ (q176 + q158) _ q175
   have q179 := HeckeWeil.Money.payLeft _ _ _ q173 _ (@HeckeWeil.Money.payRight 1 _ q158 q176 q16 (@HeckeWeil.Money.payLeft 1 q24 q154 q85 q16 (@HeckeWeil.Money.payLeaf 1 1 q16)))
   have q180 := HeckeWeil.Money.payLeft _ _ _ q150 _ (@HeckeWeil.Money.payRight 1 q146 _ q171 q17 (@HeckeWeil.Money.payRight 1 q18 _ q13 q17 (@HeckeWeil.Money.payLeaf 1 1 q17)))
   let q181 := q24 + q85
   let q182 := q176 + q181
   have q186 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q140) _ (HeckeWeil.Money.payLeaf 0 1 q19)
   have q187 := HeckeWeil.Money.payRight _ _ _ (q171 + (q13 + HeckeWeil.Money.scale 2 q17)) _ (HeckeWeil.Money.payLeft _ _ _ q149 _ q186)
   let q188 := HeckeWeil.Money.scale 0 q19
   have q189 := HeckeWeil.Money.payLeft _ _ _ (q188 + HeckeWeil.Money.scale 1 q140 + q149) _ (@HeckeWeil.Money.payRight 1 q146 _ q171 q17 (@HeckeWeil.Money.payRight 1 q18 _ q13 q17 (@HeckeWeil.Money.payLeaf 1 1 q17)))
   have q190 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q182 _ q189)
   have q192 := HeckeWeil.Money.payRight _ _ _ (q188 + HeckeWeil.Money.scale 1 q140) _ (@HeckeWeil.Money.payLeft 1 _ _ q148 q141 (@HeckeWeil.Money.payLeaf 0 1 q141))
   have q193 := HeckeWeil.Money.payRight _ _ _ q182 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q192)
   have q194 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payLeaf 1 1 q140)
   let q195 := HeckeWeil.Money.scale 0 q141
   have q196 := HeckeWeil.Money.payLeft _ _ _ (q195 + q148) _ q194
   have q197 := HeckeWeil.Money.payRight _ _ _ q182 _ (HeckeWeil.Money.payRight _ _ _ q172 _ q196)
   have q198 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q182 q19 (@HeckeWeil.Money.payRight 1 _ _ q172 q19 (@HeckeWeil.Money.payLeft 1 _ _ _ q19 q186))) q197
   have q200 := HeckeWeil.Money.payLeft _ _ _ (q20 + HeckeWeil.Money.scale 2 q140 + (q195 + q148)) _ (@HeckeWeil.Money.payLeft 1 _ q171 q146 q133 (@HeckeWeil.Money.payLeaf 1 1 q133))
   have q201 := HeckeWeil.Money.payLeft _ _ _ (q147 + (q20 + HeckeWeil.Money.scale 2 q140 + (q195 + q148))) _ (@HeckeWeil.Money.payLeft 1 q176 _ q181 x (@HeckeWeil.Money.payLeft 1 q3 _ _ x (@HeckeWeil.Money.payLeaf 1 1 x)))
   have q204 := HeckeWeil.Money.payRight _ _ _ (q20 + HeckeWeil.Money.scale 2 q140) _ (@HeckeWeil.Money.payLeft 1 q195 _ q148 q141 (@HeckeWeil.Money.payLeaf 0 1 q141))
   have q205 := HeckeWeil.Money.payRight _ _ _ q182 _ (HeckeWeil.Money.payRight _ _ _ q147 _ q204)
   have q206 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q141) _ (HeckeWeil.Money.payLeaf 1 1 q109)
   have q207 := HeckeWeil.Money.payRight _ _ _ (q20 + HeckeWeil.Money.scale 1 q140) _ q206
   have q208 := HeckeWeil.Money.payRight _ _ _ q182 _ (HeckeWeil.Money.payRight _ _ _ q147 _ q207)
   have q210 := HeckeWeil.Money.payLeft _ _ _ q181 _ (@HeckeWeil.Money.payRight 1 _ _ q3 q8 (@HeckeWeil.Money.payLeft 1 _ _ q23 q8 (@HeckeWeil.Money.payLeaf 0 1 q8)))
   have q215 := fun (q130 : q26 = q26) (q131 : q27 = q27) (q132 : q133 = q133) (q134 : q12 = q12) (q135 : q17 = q17) (q136 : q19 = q19) (q137 : q141 = q141) (q142 : q133 < x) (q143 : x ≤ q141) (q144 : q140 ≤ q109) =>
     have q157 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q153 (HeckeWeil.Money.payLeft _ _ _ q151 _ q156) (HeckeWeil.Money.flipEq _ _ q130) :); have q164 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q161 (HeckeWeil.Money.payLeft _ _ _ q151 _ q163)
     (HeckeWeil.Money.flipEq _ _ q131) :); have q170 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q168 q169 (HeckeWeil.Money.flipEq _ _ q132) :); have q178 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q174) q177
     (HeckeWeil.Money.flipEq _ _ q134) :); have q183 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q179 q177) (HeckeWeil.Money.payRight _ _ _ q182 _ q180) (HeckeWeil.Money.flipEq _ _ q135) :);
     have q184 := (HeckeWeil.Money.stepLL _ _ _ q170 (HeckeWeil.Money.stepLL _ _ _ q178 q183) :); have q185 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q157 q164) q184 :); have q191 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q182 _ q187) q190 (HeckeWeil.Money.weakenEq _ _ q136) :); have q199 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q193 q198 (HeckeWeil.Money.weakenEq _ _ q137) :); have q202 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q182 _ q200) q201 q142 :); have q203 := (HeckeWeil.Money.stepLT _ _ _ q191 (HeckeWeil.Money.stepLT _ _ _ q199 q202) :); have q209 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 1 q151 _ q182 q140 (@HeckeWeil.Money.payRight 1 q150 _ q147 q140 (@HeckeWeil.Money.payLeft 1 _ _ q149 q140 q194))) q208 q144 :); have q214 := (fun (q145 : q109 < q8) =>
     have q211 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q208 (HeckeWeil.Money.payLeft _ _ _ q151 _ q210) q145 :); have q212 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q201 q205 q143)
     (HeckeWeil.Money.stepLT _ _ _ q209 q211) :); have q213 := (HeckeWeil.Money.stepLT _ _ _ q185 (HeckeWeil.Money.stepTT _ _ _ q203 q212) :); (HeckeWeil.Money.crash _ q213 :) :); (HeckeWeil.Money.refuteLt _ _ q214 :)
   have q217 := HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le x _ x q141 (HeckeWeil.Money.NormLemma.rr x) (@HeckeWeil.Money.NormLemma.co₂ _ _ q19 q140 q140 q91 (@HeckeWeil.Money.NormLemma.rr q140))) kx
   have q218 := HeckeWeil.Money.Translate.rdiv q8 (Param.P u ^ 2 :)
   have q219 := HeckeWeil.Money.NormLemma.tr _ _ _ q218 (@HeckeWeil.Money.NormLemma.tr _ _ q109 (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ q107 (HeckeWeil.Money.NormLemma.rr q8) (@HeckeWeil.Money.NormLemma.co _ _ q7 q67))
     (@HeckeWeil.Money.NormLemma.ticomm q8 q107))
   have q220 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q140) q219
   have q224 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q108) _ (HeckeWeil.Money.payLeaf 0 1 q110)
   have q225 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q106 _ q224)
   have q245 := fun (q226 : q26 = q26) (q227 : q27 = q27) (q228 : q133 = q133) (q229 : q12 = q12) (q230 : q17 = q17) (q231 : q19 = q19) (q232 : q141 = q141) (q233 : q133 < x) (q234 : x ≤ q141) (q235 : q140 ≤ q109) =>
     have q237 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q133 q133 q168 q169 (@HeckeWeil.Money.flipEq q133 q133 q228)) (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q12 q12
     (HeckeWeil.Money.payNeg _ _ _ _ q174) q177 (@HeckeWeil.Money.flipEq q12 q12 q229)) (@HeckeWeil.Money.payLe 1 _ _ _ q17 q17 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q179 q177) (HeckeWeil.Money.payRight _ _ _ q182 _ q180)
     (@HeckeWeil.Money.flipEq q17 q17 q230))) :); have q238 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q26 q26 q153 (HeckeWeil.Money.payLeft _ _ _ q151 _ q156)
     (@HeckeWeil.Money.flipEq q26 q26 q226)) (@HeckeWeil.Money.payLe 1 _ _ _ q27 q27 q161 (HeckeWeil.Money.payLeft _ _ _ q151 _ q163) (@HeckeWeil.Money.flipEq q27 q27 q227))) q237 :); have q239 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q19 q19 (HeckeWeil.Money.payRight _ _ _ q182 _ q187) q190 (@HeckeWeil.Money.weakenEq q19 q19 q231)) (@HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q141 q141 q193 q198
     (@HeckeWeil.Money.weakenEq q141 q141 q232)) (@HeckeWeil.Money.payLt 0 _ _ _ q133 x (HeckeWeil.Money.payRight _ _ _ q182 _ q200) q201 q233)) :); have q240 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 1 q151 _ q182 q140 (@HeckeWeil.Money.payRight 1 q150 _ q147 q140 (@HeckeWeil.Money.payLeft 1 _ _ q149 q140 q194))) q208 q235 :); have q244 := (fun (q236 : q109 ≤ q8) =>
     have q241 := (HeckeWeil.Money.stepLL _ _ _ q240 (@HeckeWeil.Money.payLe 1 _ _ _ q109 q8 q208 (HeckeWeil.Money.payLeft _ _ _ q151 _ q210) q236) :); have q242 := (HeckeWeil.Money.stepLL _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ x q141 q201 q205 q234) q241 :); have q243 := (HeckeWeil.Money.stepLT _ _ _ q238 (HeckeWeil.Money.stepTL _ _ _ q239 q242) :); (HeckeWeil.Money.crash _ q243 :) :); (HeckeWeil.Money.refuteLe _ _ q244 :)
   have q255 := fun (q249 : Real.log 1 ≤ q5) (q250 : Real.log 1 = 0) => have q254 := (fun (q251 : q5 < 0) => have q252 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ q5 _ (@HeckeWeil.Money.payLeft 1 q98 _ _ q5
     (@HeckeWeil.Money.payLeaf 0 1 q5)) (@HeckeWeil.Money.payZero 1 _) q251) (@HeckeWeil.Money.payLe 1 _ _ _ _ q5 (@HeckeWeil.Money.payRight 1 _ _ q98 _ (@HeckeWeil.Money.payLeaf 1 1 _)) (@HeckeWeil.Money.payLeft 1 q98 _ _ q5
     (@HeckeWeil.Money.payLeaf 0 1 q5)) q249) :); have q253 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))
     (@HeckeWeil.Money.flipEq _ _ q250)) q252 :); (HeckeWeil.Money.crash _ q253 :) :); (HeckeWeil.Money.refuteLt _ _ q254 :)
   have q256 := HeckeWeil.Money.Translate.nWhole _ _ (HeckeWeil.Money.NormLemma.rr q4)
   have q262 := fun (q257 : 0 < q6) (q258 : 0 ≤ q4) => have q261 := (fun (q259 : q4 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 99 q258 q259) q257 :); (HeckeWeil.Money.refuteLe _ _ q261 :)
   have q268 := fun (q263 : 0 < q7) (q264 : 0 ≤ q6) => have q267 := (fun (q265 : q6 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 1 q264 q265) q263 :); (HeckeWeil.Money.refuteLe _ _ q267 :)
   have q273 := fun (q269 : 0 < q107) => have q272 := (fun (q270 : q7 ≤ 0) => have q271 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q7) q270 :); (HeckeWeil.Money.absurdLe _ _ q271 q269 :) :);
     (HeckeWeil.Money.refuteLe _ _ q272 :)
   have q279 := fun (q274 : 0 < q109) (q275 : 0 ≤ q8) => have q278 := (fun (q276 : q107 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q276 q275) q274 :); (HeckeWeil.Money.refuteLe _ _ q278 :)
   have q282 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q4)
   have q289 := fun (q97 : ¬x ≤ cash c - q2 + q8) => have q216 := (HeckeWeil.Money.refuteLe _ _ (@HeckeWeil.Money.Translate.no _ _ (@HeckeWeil.Money.Translate.r_le x _ x q133 (HeckeWeil.Money.NormLemma.rr x)
     (@HeckeWeil.Money.NormLemma.co₂ _ _ q27 q8 q8 q81 (HeckeWeil.Money.NormLemma.rr q8))) q97) :); have q221 := (HeckeWeil.Money.protectCut _ q215 (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.NormLemma.rr q27)
     (HeckeWeil.Money.NormLemma.rr q133) (HeckeWeil.Money.NormLemma.rr q12) (HeckeWeil.Money.NormLemma.rr q17) (HeckeWeil.Money.NormLemma.rr q19) (HeckeWeil.Money.NormLemma.rr q141) q216 q217 (HeckeWeil.Money.Translate.yes _ _ q220 hm) :);
     have q222 := (HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q8) _ _ _ (HeckeWeil.Money.Bridge.right q109) (scale_pos c.q) q221 :); have q223 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q222) :);
     have q246 := (HeckeWeil.Money.protectCut _ q245 (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.NormLemma.rr q27) (HeckeWeil.Money.NormLemma.rr q133) (HeckeWeil.Money.NormLemma.rr q12) (HeckeWeil.Money.NormLemma.rr q17)
     (HeckeWeil.Money.NormLemma.rr q19) (HeckeWeil.Money.NormLemma.rr q141) q216 q217 (HeckeWeil.Money.Translate.yes _ _ q220 hm) :); have q247 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q8) _ _ _
     (HeckeWeil.Money.Bridge.right q109) (scale_pos c.q) q246 :); have q248 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q104 q105 (@HeckeWeil.Money.payLeft 1 q106 _ _ q105
     (@HeckeWeil.Money.payLeaf 1 1 q105))) q225 q247 :); have q280 := (HeckeWeil.Money.protectCut _ q279 q222 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) :); have q281 := (HeckeWeil.Money.protectCut _ q268
     (HeckeWeil.Money.protectCut _ q273 q280) (HeckeWeil.Money.DB.evenNN q4 50) :); have q283 := (HeckeWeil.Money.Translate.unitP _ q256 (HeckeWeil.Money.protectCut _ q262 q281 q282) :); have q284 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q4) HeckeWeil.Money.DB.onePos q283 :); have q285 := (HeckeWeil.Money.protectCut _ q255 q284 Real.log_one :); have q286 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 200 _) (@HeckeWeil.Money.payLeft 200 q104 _ q112 q5 (@HeckeWeil.Money.payLeft 200 q98 _ q103 q5 (@HeckeWeil.Money.payLeaf 0 200 q5))) q285 :); have q287 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q125 q129 q223) (HeckeWeil.Money.stepTL _ _ _ q248 q286) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q124 q287) :)
   have q291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q5)
   let q293 := q5 * q8
   have q298 := fun (q292 : q293 < 0) (q294 : 0 ≤ q8) => have q297 := (fun (q295 : 0 ≤ q5) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNN _ _ q295 q294) q292 :); (HeckeWeil.Money.refuteLe _ _ q297 :)
   let q300 := t * q6
   let q301 := q8 * q300
   let q302 := q5 * q301
   let q303 := HeckeWeil.Money.NormLemma.qp 99 0 * q302
   let q304 := HeckeWeil.Money.scale 1 q303
   let q305 := HeckeWeil.Money.scale 100 q302
   let q306 := q7 * q293
   let q307 := HeckeWeil.Money.NormLemma.qp 99 0 * q306
   let q308 := HeckeWeil.Money.scale 1 q307
   let q309 := HeckeWeil.Money.scale 100 q306
   let q310 := -q307
   let q311 := q303 + q310
   let q312 := -q311
   let q328 := Real.log q302
   let q329 := HeckeWeil.Money.scale 1 q328
   let q330 := Real.log q303
   let q331 := HeckeWeil.Money.scale 1 q330 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q332 := q329 + q331
   let q333 := HeckeWeil.Money.scale 1 (Real.log q293)
   let q334 := q102 + q333
   let q335 := HeckeWeil.Money.scale 1 (Real.log q306)
   let q336 := Real.log q307
   let q337 := q335 + HeckeWeil.Money.scale 1 q336
   let q338 := q334 + q337
   let q339 := q332 + q338
   let q340 := HeckeWeil.Money.scale 1 (Real.log q301)
   let q341 := q340 + q106
   let q342 := HeckeWeil.Money.scale 1 (Real.log t) + q341
   let q343 := Real.log q5
   let q344 := HeckeWeil.Money.scale 1 (Real.log q300)
   let q345 := HeckeWeil.Money.scale 1 q343 + q344
   have q346 := HeckeWeil.Money.payLeft _ _ _ q345 _ (HeckeWeil.Money.payLeaf 0 2 q99)
   have q347 := HeckeWeil.Money.payLeft _ _ _ q339 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q346)
   let q348 := HeckeWeil.Money.scale 0 q99
   let q349 := q348 + q345 + q342
   let q350 := q100 + q345 + q342
   have q351 := HeckeWeil.Money.payScale 1 2 (q349 + q339) (q350 + q339) q99 q347
   have q352 := HeckeWeil.Money.payRight _ _ _ q332 _ (@HeckeWeil.Money.payLeft 1 q334 _ q337 q101 (@HeckeWeil.Money.payLeft 1 q102 q119 q333 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
   let q354 := q119 + q333 + q337
   have q355 := HeckeWeil.Money.payLeft _ _ _ q354 _ (@HeckeWeil.Money.payLeft 1 _ q329 q331 q328 (@HeckeWeil.Money.payLeaf 0 1 q328))
   have q356 := HeckeWeil.Money.payLeft _ _ _ q342 _ (@HeckeWeil.Money.payRight 1 q345 _ q348 q343 (@HeckeWeil.Money.payLeft 1 _ _ q344 q343 (@HeckeWeil.Money.payLeaf 1 1 q343)))
   let q357 := HeckeWeil.Money.scale 0 q328 + q331 + q354
   let q358 := HeckeWeil.Money.scale 2 q343 + q344
   let q359 := q348 + q358
   have q360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ (@HeckeWeil.Money.payLeft 1 q340 _ q106 _ (@HeckeWeil.Money.payLeaf 1 1 _))
   have q361 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payRight _ _ _ q359 _ q360)
   have q362 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q357 _ q356) q361
   have q366 := HeckeWeil.Money.payRight _ _ _ q340 _ (HeckeWeil.Money.payLeaf 1 1 q105)
   have q367 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (Real.log t)) _ q366
   have q368 := HeckeWeil.Money.payLeft _ _ _ q357 _ (HeckeWeil.Money.payRight _ _ _ q359 _ q367)
   let q369 := HeckeWeil.Money.scale 1 (Real.log t) + (q340 + HeckeWeil.Money.scale 2 q105)
   have q370 := HeckeWeil.Money.payLeft _ _ _ q369 _ (@HeckeWeil.Money.payRight 1 q358 _ q348 _ (@HeckeWeil.Money.payRight 1 q344 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q371 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q368 (HeckeWeil.Money.payLeft _ _ _ q357 _ q370)
   have q377 := fun (q372 : 0 < q302) (q373 : 0 ≤ q5) => have q376 := (fun (q374 : q301 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q373 q374) q372 :); (HeckeWeil.Money.refuteLe _ _ q376 :)
   have q383 := fun (q378 : 0 ≤ q293) (q379 : 0 < q8) => have q382 := (fun (q380 : q5 < 0) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.mulMP _ _ q380 q379) q378 :); (HeckeWeil.Money.refuteLt _ _ q382 :)
   have q386 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q330)
   have q387 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q328) _ q386
   let q388 := q348 + (HeckeWeil.Money.scale 2 q343 + HeckeWeil.Money.scale 2 (Real.log q300)) + q369
   have q389 := HeckeWeil.Money.payRight _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q387)
   have q390 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q391 := HeckeWeil.Money.scale 0 q330
   have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q328) _ (HeckeWeil.Money.payRight _ _ _ q391 _ q390)
   have q393 := HeckeWeil.Money.payRight _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q392)
   have q394 := HeckeWeil.Money.payLeft _ _ _ (q391 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 1 q328)
   have q395 := HeckeWeil.Money.payRight _ _ _ q388 _ (HeckeWeil.Money.payLeft _ _ _ q354 _ q394)
   let q399 := q329 + (q391 + HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q400 := q399 + q354
   have q401 := HeckeWeil.Money.payLeft _ _ _ q400 _ (@HeckeWeil.Money.payRight 1 q369 _ q359 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q402 := HeckeWeil.Money.payLeft _ _ _ q358 _ (HeckeWeil.Money.payLeaf 0 1 q99)
   have q403 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (Real.log t) + (q340 + HeckeWeil.Money.scale 2 q105)) _ q402
   have q404 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q401 (HeckeWeil.Money.payLeft _ _ _ q400 _ q403)
   have q410 := fun (q405 : 0 < q301) (q406 : 0 ≤ q8) => have q409 := (fun (q407 : q300 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q406 q407) q405 :); (HeckeWeil.Money.refuteLe _ _ q409 :)
   have q415 := HeckeWeil.Money.payLeft _ _ _ q344 _ (HeckeWeil.Money.payLeaf 1 1 q343)
   have q416 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q99) _ q415
   let q417 := HeckeWeil.Money.scale 2 (Real.log t) + q341
   have q418 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q417 _ q416)
   have q419 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q418 (@HeckeWeil.Money.payLeft 1 _ _ q400 q105 (@HeckeWeil.Money.payRight 1 q417 _ _ q105 (@HeckeWeil.Money.payRight 1 q341 _ _ q105 q366)))
   have q420 := HeckeWeil.Money.payRight _ _ _ q399 _ (@HeckeWeil.Money.payLeft 1 _ _ q337 _ (@HeckeWeil.Money.payRight 1 q333 _ q119 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   let q421 := HeckeWeil.Money.scale 1 q99 + q345 + q417
   have q427 := fun (q422 : 0 < q302) (q423 : 0 ≤ q301) => have q426 := (fun (q424 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q424 q423) q422 :); (HeckeWeil.Money.refuteLe _ _ q426 :)
   have q431 := HeckeWeil.Money.payRight _ _ _ q399 _ (@HeckeWeil.Money.payLeft 1 q334 _ q337 q101 (@HeckeWeil.Money.payLeft 1 q102 q119 q333 q101 (@HeckeWeil.Money.payLeaf 1 1 q101)))
   have q432 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q421 _ q431) (HeckeWeil.Money.payRight _ _ _ q421 _ q420)
   have q433 := HeckeWeil.Money.payRight _ _ _ q399 _ (@HeckeWeil.Money.payRight 1 q337 _ q334 _ (@HeckeWeil.Money.payLeft 1 q335 _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q439 := fun (q434 : 0 < q300) (q435 : 0 ≤ q6) => have q438 := (fun (q436 : t ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q436 q435) q434 :); (HeckeWeil.Money.refuteLe _ _ q438 :)
   have q445 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ q421 _ (@HeckeWeil.Money.payLeft 1 _ q399 q338 _ (@HeckeWeil.Money.payRight 1 _ _ q329 _ (HeckeWeil.Money.payRight _ _ _ q391 _ q390))))
     (HeckeWeil.Money.payRight _ _ _ q421 _ q433)
   let q446 := q329 + (q391 + HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0)))
   have q447 := HeckeWeil.Money.payRight _ _ _ q446 _ (@HeckeWeil.Money.payRight 1 q337 _ q334 q336 (@HeckeWeil.Money.payRight 1 _ _ q335 q336 (@HeckeWeil.Money.payLeaf 1 1 q336)))
   let q451 := q446 + (q334 + (q335 + HeckeWeil.Money.scale 2 q336))
   have q452 := HeckeWeil.Money.payLeft _ _ _ q341 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log t))
   have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q99 + q345) _ q452
   have q454 := HeckeWeil.Money.payLeft _ _ _ q451 _ (@HeckeWeil.Money.payLeft 1 _ _ q342 q99 (@HeckeWeil.Money.payLeft 1 _ q100 q345 q99 (@HeckeWeil.Money.payLeaf 1 1 q99)))
   have q461 := fun (q299 : q304 = q305 → q308 = q309 → q310 = q310 → q311 = q311 → q312 = q312 → x < 0 → q312 ≤ x → 0 ≤ q306 → 0 < q302) (q313 : q307 < q303) (q314 : 0 ≤ q8) (q315 : 0 < q8) (q316 : q312 ≤ x) (q317 : t ≤ q6) (q318 : x < 0)
     (q319 : q312 = q312) (q320 : q311 = q311) (q321 : q310 = q310) (q322 : q308 = q309) (q323 : q101 = q100) (q324 : 0 ≤ q7) (q325 : q304 = q305) (q326 : 0 ≤ q6) => have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q351
     (HeckeWeil.Money.payRight _ _ _ q349 _ q352) (HeckeWeil.Money.flipEq _ _ q323) :); have q460 := (fun (q327 : 0 ≤ q293) => have q363 := (q299 q325 q322 q321 q320 q319 q318 q316 (HeckeWeil.Money.DB.mulNN _ _ q324 q327) :);
     have q364 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q363) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q349 _ q355) q362 q364 :);
     have q384 := (HeckeWeil.Money.protectCut _ q377 q363 (HeckeWeil.Money.protectCut _ q383 q327 q315) :); have q385 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q384) :); have q396 := (HeckeWeil.Money.DB.Same.pos
     (HeckeWeil.Money.DB.scaleSame 99 0 q302) q363 :); have q397 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q396) :); have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q389
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q393 q395) q397 :); have q411 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q410 q384 q314) :); have q412 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 1 _ q388 _ _ q370) q404 (HeckeWeil.Money.weakenEq _ _ q411) :); have q413 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q361 q371 q385) (HeckeWeil.Money.stepLL _ _ _ q398 q412) :);
     have q414 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q353 q365) q413 :); have q428 := (HeckeWeil.Money.protectCut _ q427 q363 (HeckeWeil.Money.relax _ _ q384) :); have q429 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.DB.mulPP _ _ q428 q315) :); have q430 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q419 (HeckeWeil.Money.payRight _ _ _ q421 _ q420) (HeckeWeil.Money.flipEq _ _ q429) :); have q440 := (HeckeWeil.Money.protectCut _ q439
     (HeckeWeil.Money.protectCut _ q410 q384 q314) q326 :); have q441 := (HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.stepTL _ _ _ q440 q317) :); have q442 := (HeckeWeil.Money.DB.mulPP _ _ q441
     (HeckeWeil.Money.DB.mulPP _ _ q428 q315) :); have q443 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q442) :); have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q432 (HeckeWeil.Money.payRight _ _ _ q421 _ q433) q443 :);
     have q448 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q306) q442 :); have q449 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q448) :); have q450 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q445
     (HeckeWeil.Money.payRight _ _ _ q421 _ q447) q449 :); have q455 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q451 _ q453) q454 (HeckeWeil.Money.DB.logPosLe _ _ q440 q317) :);
     have q456 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ q451 q350 q336 q447) (@HeckeWeil.Money.payRight 1 _ q339 q350 q330 (@HeckeWeil.Money.payLeft 1 q446 q332 q338 q330
     (@HeckeWeil.Money.payRight 1 _ q331 q329 q330 q386))) (@HeckeWeil.Money.Bridge.cmpLt _ q307 q336 (@HeckeWeil.Money.Bridge.right q307) _ q303 q330 (@HeckeWeil.Money.Bridge.right q303) q448 q313) :);
     have q457 := (HeckeWeil.Money.stepLT _ _ _ q450 (HeckeWeil.Money.stepLT _ _ _ q455 q456) :); have q458 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q430 q444) q457 :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q414 q458) :) :); (HeckeWeil.Money.refuteLe _ _ q460 :)
   let q471 := HeckeWeil.Money.scale 1 q310
   let q472 := q308 + q471
   let q473 := HeckeWeil.Money.scale 1 q311
   let q474 := HeckeWeil.Money.scale 1 q312
   let q475 := q473 + q474
   let q476 := q472 + q475
   let q477 := q3 + q305
   have q478 := HeckeWeil.Money.payRight _ _ _ q477 _ (@HeckeWeil.Money.payLeft 1 _ q304 q309 q303 (@HeckeWeil.Money.payLeaf 0 1 q303))
   let q479 := HeckeWeil.Money.scale 0 q303
   let q480 := q479 + q309
   let q481 := q477 + q480 + q476
   have q482 := HeckeWeil.Money.payScale 1 1 q481 (q477 + (q304 + q309) + q476) q303 (HeckeWeil.Money.payLeft _ _ _ q476 _ q478)
   have q483 := HeckeWeil.Money.payLeft _ _ _ q476 _ (@HeckeWeil.Money.payLeft 100 q477 _ q480 q302 (@HeckeWeil.Money.payRight 100 q305 _ q3 q302 (@HeckeWeil.Money.payLeaf 100 100 q302)))
   let q484 := HeckeWeil.Money.scale 200 q302
   let q485 := q3 + q484
   let q486 := q485 + q480 + q476
   have q487 := HeckeWeil.Money.payScale 1 100 q481 q486 q302 q483
   have q489 := HeckeWeil.Money.payLeft _ _ _ q476 _ (@HeckeWeil.Money.payRight 100 _ q480 q485 q306 (@HeckeWeil.Money.payRight 100 _ q309 q479 q306 (@HeckeWeil.Money.payLeaf 0 100 q306)))
   let q490 := HeckeWeil.Money.scale 0 q306
   let q491 := q485 + (q479 + q490)
   let q492 := q491 + q476
   have q493 := HeckeWeil.Money.payScale 1 100 q492 q486 q306 q489
   have q494 := HeckeWeil.Money.payRight _ _ _ q491 _ (@HeckeWeil.Money.payLeft 1 q472 _ q475 q307 (@HeckeWeil.Money.payLeft 1 q308 _ q471 q307 (@HeckeWeil.Money.payLeaf 1 1 q307)))
   have q495 := HeckeWeil.Money.payScale 1 1 q492 (q491 + (HeckeWeil.Money.scale 2 q307 + q471 + q475)) q307 q494
   have q497 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q307) _ (HeckeWeil.Money.payLeaf 0 1 q310)
   have q498 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q475 _ q497)
   let q499 := HeckeWeil.Money.scale 0 q310
   have q500 := HeckeWeil.Money.payLeft _ _ _ q499 _ (HeckeWeil.Money.payLeaf 1 1 q307)
   have q501 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payLeft _ _ _ q475 _ q500)
   have q503 := HeckeWeil.Money.payRight _ _ _ (q308 + q499) _ (@HeckeWeil.Money.payLeft 1 _ q473 q474 q311 (@HeckeWeil.Money.payLeaf 0 1 q311))
   let q504 := HeckeWeil.Money.scale 0 q311 + q474
   have q505 := HeckeWeil.Money.payLeft _ _ _ (q308 + q499 + q504) _ (@HeckeWeil.Money.payRight 1 _ _ q485 q303 (@HeckeWeil.Money.payLeft 1 q479 q304 q490 q303 (@HeckeWeil.Money.payLeaf 0 1 q303)))
   have q506 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q505 (@HeckeWeil.Money.payRight 1 _ _ _ q310 (@HeckeWeil.Money.payLeft 1 _ q472 q504 q310 (@HeckeWeil.Money.payRight 1 q499 q471 q308 q310 (HeckeWeil.Money.payLeaf 0 1 q310))))
   have q509 := HeckeWeil.Money.payRight _ _ _ q472 _ (@HeckeWeil.Money.payLeft 1 _ q473 q474 q311 (@HeckeWeil.Money.payLeaf 0 1 q311))
   let q510 := q304 + q490
   let q511 := q485 + q510
   have q512 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q511 _ q509)
   have q513 := HeckeWeil.Money.payRight _ _ _ q511 _ (@HeckeWeil.Money.payRight 1 q475 _ q472 q312 (@HeckeWeil.Money.payRight 1 q474 _ q473 q312 (@HeckeWeil.Money.payLeaf 1 1 q312)))
   have q515 := HeckeWeil.Money.payLeft _ _ _ (q472 + (q473 + HeckeWeil.Money.scale 2 q312)) _ (@HeckeWeil.Money.payLeft 1 _ q485 q510 x (@HeckeWeil.Money.payLeft 1 _ q3 q484 x (HeckeWeil.Money.payLeaf 0 1 x)))
   have q516 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 x + q484 + q510 + (q472 + (q473 + HeckeWeil.Money.scale 2 q312)))
   have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q484 + q510) _ (@HeckeWeil.Money.payRight 1 q475 _ q472 q312 (@HeckeWeil.Money.payRight 1 q474 _ q473 q312 (@HeckeWeil.Money.payLeaf 1 1 q312)))
   have q520 := HeckeWeil.Money.payLeft _ _ _ q476 _ (@HeckeWeil.Money.payRight 100 q510 _ q485 q306 (@HeckeWeil.Money.payRight 100 q490 q309 q304 q306 (@HeckeWeil.Money.payLeaf 0 100 q306)))
   have q522 := HeckeWeil.Money.payRight _ _ _ q3 _ (HeckeWeil.Money.payLeaf 100 100 q302)
   have q523 := HeckeWeil.Money.payLeft _ _ _ (q304 + q309) _ q522
   have q528 := fun (q462 : q304 = q305) (q463 : q308 = q309) (q464 : q310 = q310) (q465 : q311 = q311) (q466 : q312 = q312) (q467 : x < 0) (q468 : q312 ≤ x) (q469 : 0 ≤ q306) => have q488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q482 q487
     (HeckeWeil.Money.weakenEq _ _ q462) :); have q496 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q493 q495 (HeckeWeil.Money.flipEq _ _ q463) :); have q502 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q498 (HeckeWeil.Money.payNeg _ _ _ _ q501)
     (HeckeWeil.Money.weakenEq _ _ q464) :); have q507 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q491 _ q503) q506 (HeckeWeil.Money.weakenEq _ _ q465) :); have q508 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q488 q496) (HeckeWeil.Money.stepLL _ _ _ q502 q507) :); have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q512 q513 (HeckeWeil.Money.flipEq _ _ q466) :); have q517 := (HeckeWeil.Money.stepLT _ _ _ q514
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q515 q516 q467) :); have q519 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q518 (@HeckeWeil.Money.payLeft 1 _ q511 q476 x (@HeckeWeil.Money.payLeft 1 _ q485 q510 x (@HeckeWeil.Money.payLeft 1 _ q3 q484 x
     (HeckeWeil.Money.payLeaf 0 1 x)))) q468 :); have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q520 q469 :); have q527 := (fun (q470 : q302 ≤ 0) => have q524 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q476 _ q523) (@HeckeWeil.Money.payZero 100 _) q470 :); have q525 := (HeckeWeil.Money.stepLL _ _ _ q519 (HeckeWeil.Money.stepLL _ _ _ q521 q524) :); have q526 := (HeckeWeil.Money.stepLT _ _ _ q508
     (HeckeWeil.Money.stepTL _ _ _ q517 q525) :); (HeckeWeil.Money.crash _ q526 :) :); (HeckeWeil.Money.refuteLe _ _ q527 :)
   have q535 := HeckeWeil.Money.payLeft _ _ _ (q499 + q475) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q307 (@HeckeWeil.Money.payRight 1 _ q308 q304 q307 (@HeckeWeil.Money.payLeaf 0 1 q307)))
   have q537 := HeckeWeil.Money.payRight _ _ _ q499 _ (@HeckeWeil.Money.payLeft 1 _ q473 q474 q311 (@HeckeWeil.Money.payLeaf 0 1 q311))
   let q538 := HeckeWeil.Money.scale 0 q307
   have q539 := HeckeWeil.Money.payRight _ _ _ (q3 + (q304 + q538)) _ q537
   have q540 := HeckeWeil.Money.payLeft _ _ _ (q499 + q504) _ (@HeckeWeil.Money.payRight 1 _ _ q3 q303 (@HeckeWeil.Money.payLeft 1 q304 _ q538 q303 (@HeckeWeil.Money.payLeaf 1 1 q303)))
   have q541 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q540 (@HeckeWeil.Money.payRight 1 _ _ _ q310 (@HeckeWeil.Money.payLeft 1 q499 q471 q504 q310 (HeckeWeil.Money.payLeaf 0 1 q310)))
   have q543 := HeckeWeil.Money.payRight _ _ _ q471 _ (@HeckeWeil.Money.payLeft 1 _ q473 q474 q311 (@HeckeWeil.Money.payLeaf 0 1 q311))
   let q544 := HeckeWeil.Money.scale 2 q303 + q538
   let q545 := q3 + q544
   have q546 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q545 _ q543)
   have q547 := HeckeWeil.Money.payRight _ _ _ q545 _ (@HeckeWeil.Money.payRight 1 q475 _ q471 q312 (@HeckeWeil.Money.payRight 1 q474 _ q473 q312 (@HeckeWeil.Money.payLeaf 1 1 q312)))
   have q550 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 x + q544) _ (@HeckeWeil.Money.payRight 1 q475 _ q471 q312 (@HeckeWeil.Money.payRight 1 q474 _ q473 q312 (@HeckeWeil.Money.payLeaf 1 1 q312)))
   let q552 := q471 + q475
   have q553 := HeckeWeil.Money.payLeft _ _ _ q552 _ (@HeckeWeil.Money.payRight 1 _ q544 q3 q303 (@HeckeWeil.Money.payLeft 1 q304 _ q538 q303 (@HeckeWeil.Money.payLeaf 1 1 q303)))
   have q554 := HeckeWeil.Money.payLeft _ _ _ q552 _ (@HeckeWeil.Money.payRight 1 _ _ q3 q307 (@HeckeWeil.Money.payRight 1 q538 q308 q304 q307 (@HeckeWeil.Money.payLeaf 0 1 q307)))
   have q559 := fun (q529 : q310 = q310) (q530 : q311 = q311) (q531 : q312 = q312) (q532 : x < 0) (q533 : q312 ≤ x) => have q536 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q310
     (@HeckeWeil.Money.payLeft 1 q499 q471 q475 q310 (HeckeWeil.Money.payLeaf 0 1 q310))) (HeckeWeil.Money.payNeg _ _ _ _ q535) (HeckeWeil.Money.weakenEq _ _ q529) :); have q542 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q539 q541
     (HeckeWeil.Money.weakenEq _ _ q530) :); have q548 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q546 q547 (HeckeWeil.Money.flipEq _ _ q531) :); have q549 := (HeckeWeil.Money.stepLL _ _ _ q536 (HeckeWeil.Money.stepLL _ _ _ q542 q548) :);
     have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q550 (@HeckeWeil.Money.payLeft 1 _ q545 _ x (@HeckeWeil.Money.payLeft 1 _ q3 q544 x (HeckeWeil.Money.payLeaf 0 1 x))) q533 :); have q558 := (fun (q534 : q303 ≤ q307) =>
     have q555 := (HeckeWeil.Money.stepLL _ _ _ q551 (HeckeWeil.Money.payLe _ _ _ _ _ _ q553 q554 q534) :); have q556 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ x _ (@HeckeWeil.Money.payLeft 1 _ q545 _ x
     (@HeckeWeil.Money.payLeft 1 _ q3 q544 x (HeckeWeil.Money.payLeaf 0 1 x))) (@HeckeWeil.Money.payZero 1 _) q532) q555 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q549 q556) :) :); (HeckeWeil.Money.refuteLe _ _ q558 :)
   have q560 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q8) q64
   have q561 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q560 (HeckeWeil.Money.NormLemma.tr _ _ _ q70 q71)
   have q562 := HeckeWeil.Money.NormLemma.ticomm (q8 * q6) (HeckeWeil.Money.NormLemma.qp 99 0 * q5)
   have q563 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q5 (q8 * q6)
   have q564 := HeckeWeil.Money.NormLemma.tr _ _ _ q561 (HeckeWeil.Money.NormLemma.tr _ _ _ q562 q563)
   have q565 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr t) q564
   have q566 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 99 0)
   have q567 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ q301 (@HeckeWeil.Money.NormLemma.tiass q8 q6 t) (@HeckeWeil.Money.NormLemma.co₂ _ q8 q8 _ q300
     (HeckeWeil.Money.NormLemma.rr q8) (@HeckeWeil.Money.NormLemma.ticomm q6 t)))
   have q568 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q5 _ t) q567
   have q569 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q566 q568
   have q570 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ t) q569
   have q571 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm t _) q570
   have q572 := HeckeWeil.Money.NormLemma.ticomm q9 (HeckeWeil.Money.NormLemma.qp 99 0 * q5)
   have q573 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 99 0) q5 q9
   have q574 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.ticomm q5 q9) (@HeckeWeil.Money.NormLemma.tr _ _ q306 (@HeckeWeil.Money.NormLemma.tiass q7 q8 q5) (@HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ q293
     (@HeckeWeil.Money.NormLemma.rr q7) (@HeckeWeil.Money.NormLemma.ticomm q8 q5)))
   have q575 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q566 q574
   have q576 := HeckeWeil.Money.NormLemma.tr _ _ _ q572 (HeckeWeil.Money.NormLemma.tr _ _ _ q573 q575)
   have q577 := HeckeWeil.Money.NormLemma.co Neg.neg _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q72 q576)
   have q578 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q565 q571) q577
   have q579 := HeckeWeil.Money.NormLemma.tr _ (q80 + -q79) _ (HeckeWeil.Money.Translate.rsub q2 (cash c)) q578
   have q580 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q579)
   have q581 := HeckeWeil.Money.NormLemma.tr _ _ _ q580 (HeckeWeil.Money.NormLemma.pl0' q312)
   have q582 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rsub _ _) q581
   have q583 := HeckeWeil.Money.Translate.r_le _ _ _ _ q582 (HeckeWeil.Money.NormLemma.rr x)
   have q585 := HeckeWeil.Money.Translate.r_le _ (Param.P u) _ _ (HeckeWeil.Money.NormLemma.rr t) q64
   have q586 := HeckeWeil.Money.Translate.yes _ _ q585 (And.right ht)
   have q590 := HeckeWeil.Money.payRight _ _ _ q98 _ (HeckeWeil.Money.payLeaf 1 1 (Real.log 1))
   have q591 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 1 q5)
   have q597 := fun (q592 : q5 < 0) (q593 : 0 ≤ q4) => have q596 := (fun (q594 : q4 ≤ 0) => have q595 := (HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.logZero _ q593 q594) :); (HeckeWeil.Money.badPair _ _ q592 q595 :) :);
     (HeckeWeil.Money.refuteLe _ _ q596 :)
   have q602 := fun (q290 : ¬0 ≤ x) => have q584 := (HeckeWeil.Money.protectCut _ q559 (HeckeWeil.Money.NormLemma.rr q310) (HeckeWeil.Money.NormLemma.rr q311) (HeckeWeil.Money.NormLemma.rr q312) (HeckeWeil.Money.refuteLe _ _ q290)
     (HeckeWeil.Money.Translate.yes _ _ q583 hx) :); have q587 := (HeckeWeil.Money.protectCut _ q461 (HeckeWeil.Money.protectCut _ q528) q584 (HeckeWeil.Money.relax _ _ (scale_pos c.q)) (scale_pos c.q)
     (HeckeWeil.Money.Translate.yes _ _ q583 hx) q586 (HeckeWeil.Money.refuteLe _ _ q290) (HeckeWeil.Money.NormLemma.rr q312) (HeckeWeil.Money.NormLemma.rr q311) (HeckeWeil.Money.NormLemma.rr q310) (HeckeWeil.Money.DB.mulScale 99 0 q306)
     (HeckeWeil.Money.DB.powLog q6 2) (HeckeWeil.Money.DB.evenNN q6 1) (HeckeWeil.Money.DB.mulScale 99 0 q302) (HeckeWeil.Money.DB.evenNN q4 50) :); have q588 := (HeckeWeil.Money.protectCut _ q298 q587 (HeckeWeil.Money.relax _ _
     (scale_pos c.q)) :); have q589 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q291 (@HeckeWeil.Money.payZero 1 _) q588 :); have q598 := (HeckeWeil.Money.Translate.unitP _ q256 (HeckeWeil.Money.protectCut _ q597 q588 q282) :);
     have q599 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.right q4) HeckeWeil.Money.DB.onePos q598 :); have q600 := (HeckeWeil.Money.stepTL _ _ _ q589
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q590 q591 q599) :); have q601 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _))
     (@HeckeWeil.Money.flipEq _ _ Real.log_one)) q600 :); (HeckeWeil.Money.crash _ q601 :)
   have q604 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q605 := HeckeWeil.Money.NormLemma.qp 299 0 * q10
   let q606 := HeckeWeil.Money.scale 400 q15
   let q607 := HeckeWeil.Money.scale 4 q12
   let q608 := HeckeWeil.Money.scale 4 q16 + q607
   let q609 := HeckeWeil.Money.scale 4 q605 + q606 + q608
   let q610 := HeckeWeil.Money.scale 4 q11
   have q611 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeaf 0 900 q10)
   have q612 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q611
   let q613 := HeckeWeil.Money.scale 4 q17
   let q614 := HeckeWeil.Money.scale 4 q19
   let q615 := q613 + (q614 + HeckeWeil.Money.scale 4 q140)
   let q616 := HeckeWeil.Money.scale 4 q141
   let q617 := HeckeWeil.Money.scale 4 q109
   let q618 := q616 + q617
   let q619 := q5 * (q6 * q14)
   let q620 := HeckeWeil.Money.scale 400 q619
   let q621 := -q619
   let q622 := q620 + HeckeWeil.Money.scale 400 q621
   let q623 := q618 + q622
   let q624 := q615 + q623
   have q625 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q609 _ q612)
   let q626 := HeckeWeil.Money.scale 0 q10
   let q627 := HeckeWeil.Money.scale 4 x + (q626 + q610)
   let q628 := q627 + q609 + q624
   let q629 := HeckeWeil.Money.scale 4 x + (HeckeWeil.Money.scale 900 q10 + q610)
   have q630 := HeckeWeil.Money.payScale 3 300 q628 (q629 + q609 + q624) q10 q625
   have q631 := HeckeWeil.Money.payRight _ _ _ q627 _ (@HeckeWeil.Money.payLeft 3 _ _ q608 q605 (@HeckeWeil.Money.payLeft 3 _ _ q606 q605 (@HeckeWeil.Money.payLeaf 4 3 q605)))
   let q632 := HeckeWeil.Money.scale 7 q605
   let q633 := q627 + (q632 + q606 + q608) + q624
   have q634 := HeckeWeil.Money.payScale 3 1 q628 q633 q605 (HeckeWeil.Money.payLeft _ _ _ q624 _ q631)
   have q635 := HeckeWeil.Money.payLe _ _ _ _ _ _ q630 q634 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.mulScale 299 0 q10))
   have q636 := HeckeWeil.Money.payRight _ _ _ q627 _ (@HeckeWeil.Money.payLeft 400 _ _ q608 q15 (@HeckeWeil.Money.payRight 400 _ q606 q632 q15 (@HeckeWeil.Money.payLeaf 0 400 q15)))
   let q637 := HeckeWeil.Money.scale 0 q15
   let q638 := q632 + q637
   let q639 := q638 + q608
   let q640 := q627 + q639 + q624
   have q641 := HeckeWeil.Money.payScale 4 100 q640 q633 q15 (HeckeWeil.Money.payLeft _ _ _ q624 _ q636)
   have q642 := HeckeWeil.Money.payRight _ _ _ q627 _ (@HeckeWeil.Money.payRight 4 q608 _ q638 q16 (@HeckeWeil.Money.payLeft 4 _ _ q607 q16 (@HeckeWeil.Money.payLeaf 4 4 q16)))
   let q643 := q638 + (HeckeWeil.Money.scale 8 q16 + q607)
   let q644 := q627 + q643 + q624
   have q645 := HeckeWeil.Money.payScale 4 1 q640 q644 q16 (HeckeWeil.Money.payLeft _ _ _ q624 _ q642)
   have q646 := HeckeWeil.Money.payLe _ _ _ _ _ _ q641 q645 (@HeckeWeil.Money.flipEq q24 _ (@HeckeWeil.Money.DB.mulScale 99 0 q15))
   have q647 := HeckeWeil.Money.payRight _ _ _ q626 _ (HeckeWeil.Money.payLeaf 0 4 q11)
   have q648 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q647
   have q649 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q643 _ q648)
   let q650 := HeckeWeil.Money.scale 4 x + (q626 + q162) + q643 + q624
   have q651 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ (@HeckeWeil.Money.payLeft 400 q626 _ q162 q10 (@HeckeWeil.Money.payLeaf 0 400 q10))
   have q652 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q643 _ q651)
   let q653 := HeckeWeil.Money.scale 400 q10
   have q654 := HeckeWeil.Money.payScale 4 100 q650 (HeckeWeil.Money.scale 4 x + (q653 + q162) + q643 + q624) q10 q652
   have q655 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payScale 4 1 q650 q644 q11 q649) q654 (@HeckeWeil.Money.weakenEq q23 _ (@HeckeWeil.Money.DB.mulScale 99 0 q10))
   have q656 := HeckeWeil.Money.stepLL _ _ _ q635 (HeckeWeil.Money.stepLL _ _ _ q646 q655)
   have q657 := HeckeWeil.Money.payRight _ _ _ q653 _ (HeckeWeil.Money.payLeaf 0 4 q11)
   have q658 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ q657
   have q659 := HeckeWeil.Money.payLeft _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q643 _ q658)
   let q660 := HeckeWeil.Money.scale 4 x + (q653 + q610)
   have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q16) _ (HeckeWeil.Money.payLeaf 4 4 q12)
   have q662 := HeckeWeil.Money.payRight _ _ _ q660 _ (HeckeWeil.Money.payRight _ _ _ q638 _ q661)
   have q663 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q12)
   have q664 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q659) (HeckeWeil.Money.payLeft _ _ _ q624 _ q662) q663
   have q665 := HeckeWeil.Money.payRight _ _ _ q660 _ (@HeckeWeil.Money.payRight 4 q608 _ q638 q16 (@HeckeWeil.Money.payLeft 4 _ _ q607 q16 (@HeckeWeil.Money.payLeaf 4 4 q16)))
   have q666 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q624 _ q665) (HeckeWeil.Money.payLeft _ _ _ q624 _ q662)
   let q667 := q660 + q639
   have q668 := HeckeWeil.Money.payRight _ _ _ q667 _ (@HeckeWeil.Money.payLeft 4 q615 _ q623 q17 (@HeckeWeil.Money.payLeft 4 q613 _ _ q17 (@HeckeWeil.Money.payLeaf 4 4 q17)))
   have q669 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q17)
   have q670 := HeckeWeil.Money.stepLL _ _ _ q664 (HeckeWeil.Money.payLe _ _ _ _ _ _ q666 q668 q669)
   have q671 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4 q140) _ (HeckeWeil.Money.payLeaf 0 4 q19)
   have q672 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8 q17) _ q671
   have q673 := HeckeWeil.Money.payRight _ _ _ q667 _ (HeckeWeil.Money.payLeft _ _ _ q623 _ q672)
   have q674 := HeckeWeil.Money.payLeft _ _ _ (q188 + HeckeWeil.Money.scale 4 q140) _ (HeckeWeil.Money.payLeaf 4 4 q17)
   have q675 := HeckeWeil.Money.payRight _ _ _ q667 _ (HeckeWeil.Money.payLeft _ _ _ q623 _ q674)
   have q676 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q19)
   have q677 := HeckeWeil.Money.payLe _ _ _ _ _ _ q673 (HeckeWeil.Money.payNeg _ _ _ _ q675) q676
   have q678 := HeckeWeil.Money.payRight _ _ _ (q613 + (q188 + HeckeWeil.Money.scale 4 q140)) _ (@HeckeWeil.Money.payLeft 4 _ q618 q622 q141 (@HeckeWeil.Money.payLeft 4 q195 q616 q617 q141 (@HeckeWeil.Money.payLeaf 0 4 q141)))
   let q679 := q195 + q617
   let q680 := q679 + q622
   have q681 := HeckeWeil.Money.payLeft _ _ _ q680 _ (@HeckeWeil.Money.payRight 4 _ _ q613 q140 (@HeckeWeil.Money.payRight 4 _ _ q614 q140 (@HeckeWeil.Money.payLeaf 4 4 q140)))
   have q682 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 4 _ _ q667 q19 (@HeckeWeil.Money.payLeft 4 _ q615 _ q19 (@HeckeWeil.Money.payRight 4 _ _ q613 q19 q671))) (HeckeWeil.Money.payRight _ _ _ q667 _ q681)
   have q683 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.NormLemma.rr q141)
   have q684 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q667 _ q678) q682 q683
   have q685 := HeckeWeil.Money.stepLL _ _ _ q670 (HeckeWeil.Money.stepLL _ _ _ q677 q684)
   let q686 := q613 + (q614 + HeckeWeil.Money.scale 8 q140)
   have q687 := HeckeWeil.Money.payRight _ _ _ q686 _ (@HeckeWeil.Money.payRight 400 q622 _ q679 q619 (@HeckeWeil.Money.payLeft 400 q620 _ _ q619 (@HeckeWeil.Money.payLeaf 400 400 q619)))
   have q688 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q667 _ q687)
   have q689 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 800 q619) _ (HeckeWeil.Money.payLeaf 400 400 q621)
   have q690 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q679 _ q689)
   have q691 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.NormLemma.rr q621)
   have q692 := HeckeWeil.Money.payLe _ _ _ _ _ _ q688 (HeckeWeil.Money.payRight _ _ _ q667 _ q690) q691
   have q693 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 800 q621) _ (HeckeWeil.Money.payLeaf 400 400 q619)
   have q694 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payRight _ _ _ q679 _ q693)
   have q695 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ (@HeckeWeil.Money.payLeft 400 q653 _ q610 q10 (@HeckeWeil.Money.payLeaf 400 400 q10))
   let q696 := q620 + HeckeWeil.Money.scale 800 q621
   let q697 := q686 + (q679 + q696)
   have q698 := HeckeWeil.Money.payLeft _ _ _ q697 _ (HeckeWeil.Money.payLeft _ _ _ q639 _ q695)
   have q699 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q5 q8 _) (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ _
     (@HeckeWeil.Money.NormLemma.ticomm q8 _) (@HeckeWeil.Money.NormLemma.tiass q6 q6 q8)))
   have q700 := HeckeWeil.Money.Lift.equal _ _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q10 (@HeckeWeil.Money.NormLemma.tiass q5 q8 q7) (@HeckeWeil.Money.NormLemma.co₂ _ q5 q5 _ q9 (HeckeWeil.Money.NormLemma.rr q5)
     (HeckeWeil.Money.NormLemma.ticomm q8 q7))) q699 (@HeckeWeil.Money.Expand.pp q6 1 _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q6 q6 q6 (@HeckeWeil.Money.NormLemma.po1 q6) (@HeckeWeil.Money.NormLemma.rr q6)))
   have q701 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q667 _ q694) q698 (HeckeWeil.Money.flipEq _ _ q700)
   let q702 := HeckeWeil.Money.scale 4 x + (HeckeWeil.Money.scale 800 q10 + q610)
   have q703 := HeckeWeil.Money.payRight _ _ _ q702 _ (@HeckeWeil.Money.payLeft 4 _ q638 q608 q605 (@HeckeWeil.Money.payLeft 4 _ q632 q637 q605 (@HeckeWeil.Money.payLeaf 3 4 q605)))
   let q704 := HeckeWeil.Money.scale 3 q605
   let q705 := q704 + q637 + q608
   have q706 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 800 q10 + q610) _ (HeckeWeil.Money.payLeaf 4 4 x)
   have q707 := HeckeWeil.Money.payLeft _ _ _ q697 _ (HeckeWeil.Money.payLeft _ _ _ q705 _ q706)
   have q708 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q73
   have q709 := HeckeWeil.Money.NormLemma.tr _ _ _ q708 (@HeckeWeil.Money.NormLemma.tr _ _ q605 (@HeckeWeil.Money.NormLemma.tiass' _ _ q10) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q10 q10 (@HeckeWeil.Money.NormLemma.qp_mul 2 0 99 0 299 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q10)))
   have q710 := HeckeWeil.Money.Translate.r_le _ (3 * cash c) _ _ (HeckeWeil.Money.NormLemma.rr x) q709
   have q713 := HeckeWeil.Money.payLeft _ _ _ q617 _ (HeckeWeil.Money.payLeaf 0 4 q141)
   have q714 := HeckeWeil.Money.payRight _ _ _ q686 _ (HeckeWeil.Money.payLeft _ _ _ q696 _ q713)
   let q715 := q702 + q705
   have q716 := HeckeWeil.Money.payLe _ _ _ _ _ _ q707 (HeckeWeil.Money.payRight _ _ _ q715 _ q714) q217
   have q718 := HeckeWeil.Money.payLeft _ _ _ (q618 + q696) _ (@HeckeWeil.Money.payRight 4 _ _ q613 q140 (@HeckeWeil.Money.payRight 4 _ _ q614 q140 (@HeckeWeil.Money.payLeaf 4 4 q140)))
   have q719 := HeckeWeil.Money.payRight _ _ _ q615 _ (@HeckeWeil.Money.payLeft 4 q618 _ q696 q109 (@HeckeWeil.Money.payRight 4 q617 _ q616 q109 (@HeckeWeil.Money.payLeaf 4 4 q109)))
   have q720 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q715 _ q718) (HeckeWeil.Money.payRight _ _ _ q715 _ q719) (HeckeWeil.Money.Translate.yes _ _ q220 hm)
   have q721 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 x) _ (@HeckeWeil.Money.payLeft 100 _ _ q610 q10 (@HeckeWeil.Money.payLeaf 800 100 q10))
   let q722 := q616 + HeckeWeil.Money.scale 8 q109
   have q723 := HeckeWeil.Money.payLeft _ _ _ (q615 + (q722 + q696)) _ (HeckeWeil.Money.payLeft _ _ _ q705 _ q721)
   let q725 : ℝ := Nat.cast u.t
   let q726 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q725)
   let q727 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q725
   have q731 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q726) _ (HeckeWeil.Money.payLeaf 0 1 q727)
   have q732 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q731
   have q733 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q727) _ (HeckeWeil.Money.payLeaf 1 1 q726)
   have q734 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q5) _ q733
   have q740 := fun (q724 : q726 = q727) (q728 : q726 ≤ q5) (q729 : 0 < q727) => have q735 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q732 q734 (HeckeWeil.Money.flipEq _ _ q724) :); have q736 := (HeckeWeil.Money.stepLL _ _ _ q735
     (@HeckeWeil.Money.payLe 1 _ _ _ q726 q5 q734 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q728) :); have q739 := (fun (q730 : q5 ≤ 0) => have q737 := (HeckeWeil.Money.stepTL _ _ _
     (@HeckeWeil.Money.payLt 0 _ _ _ _ q727 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payRight 1 _ _ _ q727 q731) q729) (@HeckeWeil.Money.payLe 1 _ _ _ q5 _ (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5))
     (@HeckeWeil.Money.payZero 1 _) q730) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q736 q737) :) :); (HeckeWeil.Money.refuteLe _ _ q739 :)
   have q741 := HeckeWeil.Money.NormLemma.ticomm q725 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q742 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q743 := HeckeWeil.Money.DB.rpPos _ q725 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q744 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q725)
   have q745 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) u.t) q744
   have q746 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.t) q745
   have q747 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q746
   have q748 := HeckeWeil.Money.Translate.yes _ _ q747 (Param.r_eq u)
   have q749 := HeckeWeil.Money.DB.logPosLe _ _ q743 (HeckeWeil.Money.flipEq _ _ q748)
   have q758 := fun (q750 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q751 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q753 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q750 :); have q754 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 48045692 _))) q751 :); have q757 := (fun (q752 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q755 := (HeckeWeil.Money.stepTL _ _ _ q754 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q752) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q753 q755) :) :);
     (HeckeWeil.Money.refuteLe _ _ q757 :)
   have q759 := HeckeWeil.Money.protectCut _ q758 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q760 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q761 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q762 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q761
   have q763 := HeckeWeil.Money.NormLemma.tr _ _ _ q762 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q764 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q763
   have q765 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q764) (HeckeWeil.Money.NormLemma.rr q725)
   have q766 := HeckeWeil.Money.Translate.yes _ _ q765 (Param.t_big u)
   have q767 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q766
   have q768 := HeckeWeil.Money.protectCut _ q740 (HeckeWeil.Money.DB.rpLog _ _ _ q741 q742) q749 (HeckeWeil.Money.DB.mulPP _ _ q759 q767)
   have q769 := HeckeWeil.Money.stepTL _ _ _ q743 (HeckeWeil.Money.flipEq _ _ q748)
   have q770 := HeckeWeil.Money.DB.evenPos _ 2 (HeckeWeil.Money.DB.evenPos _ 100 q769)
   have q771 := HeckeWeil.Money.DB.mulPP _ _ q770 (scale_pos c.q)
   have q772 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 100 _) q723 (HeckeWeil.Money.DB.mulPP _ _ q768 q771)
   have q773 := HeckeWeil.Money.payRight _ _ _ (q629 + q705) _ (@HeckeWeil.Money.payRight 400 _ _ q615 q621 (@HeckeWeil.Money.payRight 400 q622 q696 q722 q621 (@HeckeWeil.Money.payRight 400 _ _ q620 q621
     (HeckeWeil.Money.payLeaf 400 400 q621))))
   have q774 := HeckeWeil.Money.payRight _ _ _ q629 _ (@HeckeWeil.Money.payLeft 400 _ _ q608 q15 (@HeckeWeil.Money.payRight 400 q637 q606 q704 q15 (@HeckeWeil.Money.payLeaf 0 400 q15)))
   let q775 := q615 + (q722 + q622)
   have q776 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q6 q8 q6) (@HeckeWeil.Money.NormLemma.co₂ _ q6 q6 _ q14
     (@HeckeWeil.Money.NormLemma.rr q6) (@HeckeWeil.Money.NormLemma.ticomm q8 q6)))
   have q777 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.tiass q5 q14 q6) q776
   have q778 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tineg' _ q6) (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q777)
   have q779 := HeckeWeil.Money.Translate.r_le (-Param.P u) _ _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q64) (HeckeWeil.Money.NormLemma.rr t)
   have q780 := HeckeWeil.Money.Translate.yes _ _ q779 (And.left ht)
   have q781 := HeckeWeil.Money.Lift.le _ _ _ _ _ q778 (@HeckeWeil.Money.NormLemma.ticomm _ t) q780 (@HeckeWeil.Money.relax _ _ (@HeckeWeil.Money.DB.mulPP q5 q14 q768 (@HeckeWeil.Money.DB.mulPP q6 q8 (HeckeWeil.Money.DB.evenPos _ 100 q769)
     (scale_pos c.q))))
   have q782 := HeckeWeil.Money.payLe _ _ _ _ _ _ q773 (HeckeWeil.Money.payLeft _ _ _ q775 _ q774) q781
   have q783 := HeckeWeil.Money.payLeft _ _ _ q622 _ (@HeckeWeil.Money.payRight 4 q617 _ q616 q109 (@HeckeWeil.Money.payLeaf 4 4 q109))
   let q784 := q629 + (q704 + q606 + q608)
   have q785 := HeckeWeil.Money.payRight _ _ _ q784 _ (HeckeWeil.Money.payRight _ _ _ q615 _ q783)
   have q786 := HeckeWeil.Money.payScale 1 4 (q784 + q624) (q784 + q775) q109 q785
   have q787 := HeckeWeil.Money.payRight _ _ _ q629 _ (@HeckeWeil.Money.payLeft 1 _ _ q608 q605 (@HeckeWeil.Money.payLeft 1 q704 _ q606 q605 (@HeckeWeil.Money.payLeaf 3 1 q605)))
   let q789 := HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q110
   let q790 := Real.log q605
   have q795 := fun (q788 : q789 < q790) (q791 : 0 < q605) => have q794 := (fun (q792 : q605 ≤ q617) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q605 q790 (@HeckeWeil.Money.Bridge.right q605) _ q617 q789
     (@HeckeWeil.Money.Bridge.dyadic _ q109 q110 (HeckeWeil.Money.Bridge.right q109) 2) q791 q792) q788 :); (HeckeWeil.Money.refuteLe _ _ q794 :)
   let q798 := Real.log q727
   let q800 := Real.log q10
   let q802 := Real.log q9
   let q804 := Real.log q725
   let q824 := HeckeWeil.Money.scale 16384000000 q727
   let q825 := q824 + HeckeWeil.Money.scale 40960000 (Real.log 1)
   let q826 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200855560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q825
   have q827 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _
     (HeckeWeil.Money.payLeaf 0 16384000000 q5)
   have q828 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1) _ q827
   let q829 := HeckeWeil.Money.scale 40960000 q343
   let q830 := HeckeWeil.Money.scale 163840000 q99
   let q831 := q830 + HeckeWeil.Money.scale 81920000 q101
   let q832 := q829 + q831
   let q833 := HeckeWeil.Money.scale 40960000 q802
   let q834 := HeckeWeil.Money.scale 40960000 q800
   let q835 := HeckeWeil.Money.scale 40960000 q105 + q834
   let q836 := q833 + q835
   let q837 := q832 + q836
   have q838 := HeckeWeil.Money.payLeft _ _ _ q837 _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q828)
   let q839 := HeckeWeil.Money.scale 40960000 q790
   let q840 := HeckeWeil.Money.scale 40960000 q108
   let q841 := HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q840
   let q842 := q839 + q841
   let q843 := HeckeWeil.Money.scale 40960000 q110
   let q844 := HeckeWeil.Money.scale 16384000000 q726
   let q845 := q843 + (q844 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q846 := HeckeWeil.Money.scale 40960000 q798
   let q847 := HeckeWeil.Money.scale 40960000 q804 + HeckeWeil.Money.scale 40960000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q848 := q846 + q847 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q849 := q842 + q845 + q848
   let q850 := q98 + HeckeWeil.Money.scale 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q851 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1 + q850
   let q852 := q851 + q826
   let q853 := HeckeWeil.Money.scale 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1 + (HeckeWeil.Money.scale 16384000000 q5 + HeckeWeil.Money.scale 40960000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q854 := q853 + q826 + q837
   have q855 := HeckeWeil.Money.payScale 163840000 100 (q852 + q837 + q849) (q854 + q849) q5 (HeckeWeil.Money.payLeft _ _ _ q849 _ q838)
   have q856 := HeckeWeil.Money.payLeft _ _ _ q836 _ (@HeckeWeil.Money.payRight 163840000 q831 _ q829 q99 (@HeckeWeil.Money.payLeft 163840000 q830 _ _ q99 (@HeckeWeil.Money.payLeaf 163840000 163840000 q99)))
   have q857 := HeckeWeil.Money.payLeft _ _ _ q849 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q856)
   have q859 := HeckeWeil.Money.payLeft _ _ _ q836 _ (@HeckeWeil.Money.payRight 81920000 q831 _ q829 q101 (@HeckeWeil.Money.payRight 81920000 _ _ q830 q101 (@HeckeWeil.Money.payLeaf 81920000 81920000 q101)))
   have q860 := HeckeWeil.Money.payLeft _ _ _ q849 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q859)
   have q862 := HeckeWeil.Money.payLeft _ _ _ q845 _ (@HeckeWeil.Money.payRight 40960000 _ q841 q839 q108 (@HeckeWeil.Money.payRight 40960000 q121 q840 _ q108 (@HeckeWeil.Money.payLeaf 0 40960000 q108)))
   have q863 := HeckeWeil.Money.payRight _ _ _ (q852 + (q829 + (q830 + HeckeWeil.Money.scale 163840000 q101) + q836)) _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q862)
   have q864 := HeckeWeil.Money.payLeft _ _ _ q836 _ (@HeckeWeil.Money.payRight 40960000 _ _ q829 q101 (@HeckeWeil.Money.payRight 40960000 _ _ q830 q101 (@HeckeWeil.Money.payLeaf 122880000 40960000 q101)))
   let q865 := q839 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q121) + q845
   let q866 := q865 + q848
   have q867 := HeckeWeil.Money.payLeft _ _ _ q866 _ (HeckeWeil.Money.payRight _ _ _ q852 _ q864)
   let q870 := q829 + (q830 + HeckeWeil.Money.scale 122880000 q101)
   let q871 := q870 + q836
   have q872 := HeckeWeil.Money.payLeft _ _ _ q871 _ (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q851 q826 _
     (@HeckeWeil.Money.payLeft 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q850 _
     (@HeckeWeil.Money.payLeaf 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
   let q873 := HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1 + q850
   let q874 := q873 + q826 + q871
   let q875 := q874 + q866
   have q876 := HeckeWeil.Money.payScale 40960000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q875 (q852 + q871 + q866) 1 (HeckeWeil.Money.payLeft _ _ _ q866 _ q872)
   have q877 := HeckeWeil.Money.payLeaf 40960000 40960000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q878 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1) _ (HeckeWeil.Money.payRight _ _ _ q98 _ q877)
   have q879 := HeckeWeil.Money.payLeft _ _ _ q871 _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q878)
   have q880 := HeckeWeil.Money.payScale 40960000 1 q875 (HeckeWeil.Money.scale 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1 + (q98 + HeckeWeil.Money.scale 81920000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q826 + q871 + q866)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q866 _ q879)
   have q882 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (@HeckeWeil.Money.payRight 40960000 q847 _ q846 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
   have q883 := HeckeWeil.Money.payRight _ _ _ q874 _ (HeckeWeil.Money.payRight _ _ _ q865 _ q882)
   have q885 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log 1)
   have q886 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200855560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
     (HeckeWeil.Money.payRight _ _ _ q824 _ q885)
   have q887 := HeckeWeil.Money.payLeft _ _ _ q871 _ (HeckeWeil.Money.payRight _ _ _ q873 _ q886)
   let q888 := q846 + (HeckeWeil.Money.scale 40960000 q804 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q889 := HeckeWeil.Money.payLeft _ _ _ (q865 + (q888 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))))) _ q887
   have q892 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q893 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q892
   have q894 := HeckeWeil.Money.payRight _ _ _ q865 _ (HeckeWeil.Money.payRight _ _ _ q888 _ q893)
   let q895 := q824 + HeckeWeil.Money.scale 81920000 (Real.log 1)
   let q896 := q873 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200855560000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q895) + q871
   let q897 := q888 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q898 := HeckeWeil.Money.payScale 40960000 1 (q896 + (q865 + q897)) (q896 + (q865 + (q888 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q896 _ q894)
   have q899 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))
   have q900 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q899
   have q901 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q900
   have q902 := HeckeWeil.Money.payRight _ _ _ q865 _ (HeckeWeil.Money.payRight _ _ _ q888 _ q901)
   have q903 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q898 (HeckeWeil.Money.payRight _ _ _ q896 _ q902)
   have q904 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))
   have q905 := HeckeWeil.Money.payRight _ _ _ q839 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q904)
   have q906 := HeckeWeil.Money.payLeft _ _ _ q897 _ (HeckeWeil.Money.payLeft _ _ _ q845 _ q905)
   have q908 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q909 := HeckeWeil.Money.payRight _ _ _ q873 _ (HeckeWeil.Money.payLeft _ _ _ q895 _ q908)
   let q910 := q839 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q121)
   let q911 := q910 + q845
   let q912 := q911 + (q888 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0)))))
   have q913 := HeckeWeil.Money.payLeft _ _ _ q912 _ (HeckeWeil.Money.payLeft _ _ _ q871 _ q909)
   let q914 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q895
   let q915 := q873 + q914 + q871
   have q916 := HeckeWeil.Money.payScale 40960000 2 (q915 + q912) (q896 + q912) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q913
   have q917 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))
   have q918 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q917
   have q919 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q918
   have q920 := HeckeWeil.Money.payRight _ _ _ q911 _ (HeckeWeil.Money.payRight _ _ _ q888 _ q919)
   have q921 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q916 (HeckeWeil.Money.payRight _ _ _ q896 _ q920)
   have q922 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q899
   have q923 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q922
   have q924 := HeckeWeil.Money.payRight _ _ _ q911 _ (HeckeWeil.Money.payRight _ _ _ q888 _ q923)
   have q926 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payLeaf 0 16384000000 q727)
   have q927 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q926
   have q928 := HeckeWeil.Money.payLeft _ _ _ q871 _ (HeckeWeil.Money.payRight _ _ _ q873 _ q927)
   let q929 := q888 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q930 := HeckeWeil.Money.payLeft _ _ _ (q911 + q929) _ q928
   have q931 := HeckeWeil.Money.payLeaf 16384000000 16384000000 q726
   have q932 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q931
   have q933 := HeckeWeil.Money.payRight _ _ _ q910 _ (HeckeWeil.Money.payRight _ _ _ q843 _ q932)
   let q934 := HeckeWeil.Money.scale 0 q727 + HeckeWeil.Money.scale 81920000 (Real.log 1)
   let q935 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q934
   let q936 := q873 + q935
   have q937 := HeckeWeil.Money.payRight _ _ _ (q936 + q871) _ (HeckeWeil.Money.payLeft _ _ _ q929 _ q933)
   let q940 := HeckeWeil.Money.scale 0 q105 + q834
   have q941 := HeckeWeil.Money.payLeft _ _ _ (q833 + q940) _ (@HeckeWeil.Money.payRight 40960000 q831 _ q829 q101 (@HeckeWeil.Money.payRight 40960000 _ _ q830 q101 (@HeckeWeil.Money.payLeaf 81920000 40960000 q101)))
   let q942 := HeckeWeil.Money.scale 32768000000 q726
   let q943 := q942 + HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q944 := q910 + (q843 + q943) + q929
   have q945 := HeckeWeil.Money.payLeft _ _ _ q944 _ (HeckeWeil.Money.payRight _ _ _ q936 _ q941)
   have q946 := HeckeWeil.Money.payRight _ _ _ q833 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q834 q105 (@HeckeWeil.Money.payLeaf 0 40960000 q105))
   have q947 := HeckeWeil.Money.payRight _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q870 _ q946)
   have q948 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q945 (HeckeWeil.Money.payLeft _ _ _ q944 _ q947)
   have q949 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payRight 40960000 _ _ q832 q802 (@HeckeWeil.Money.payLeft 40960000 q833 _ q940 q802 (@HeckeWeil.Money.payLeaf 40960000 40960000 q802)))
   have q951 := HeckeWeil.Money.payLeft _ _ _ q929 _ (@HeckeWeil.Money.payRight 40960000 _ _ q910 q110 (@HeckeWeil.Money.payLeft 40960000 q126 q843 q943 q110 (@HeckeWeil.Money.payLeaf 0 40960000 q110)))
   let q952 := HeckeWeil.Money.scale 81920000 q802
   let q953 := q936 + (q832 + (q952 + q940))
   let q954 := q126 + q943
   have q955 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 q108)
   have q956 := HeckeWeil.Money.payLeft _ _ _ q954 _ (HeckeWeil.Money.payRight _ _ _ q839 _ q955)
   have q957 := HeckeWeil.Money.payRight _ _ _ q953 _ (HeckeWeil.Money.payLeft _ _ _ q929 _ q956)
   have q958 := HeckeWeil.Money.payRight _ _ _ q952 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q834 q105 (@HeckeWeil.Money.payLeaf 0 40960000 q105))
   have q959 := HeckeWeil.Money.payRight _ _ _ q936 _ (HeckeWeil.Money.payRight _ _ _ q832 _ q958)
   let q960 := q839 + (HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 299 0)) + q840)
   let q961 := q960 + q954
   have q962 := HeckeWeil.Money.payLeft _ _ _ (q961 + q929) _ q959
   have q964 := HeckeWeil.Money.payRight _ _ _ q960 _ (@HeckeWeil.Money.payRight 40960000 _ q943 q126 _ (@HeckeWeil.Money.payRight 40960000 _ _ q942 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
   let q965 := HeckeWeil.Money.scale 0 q804 + HeckeWeil.Money.scale 81920000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q966 := HeckeWeil.Money.payLeft _ _ _ (q846 + q965 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0
     (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))) _ q964
   let q967 := q936 + (q832 + (q952 + q835))
   have q968 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (@HeckeWeil.Money.payRight 40960000 q965 _ q846 q804 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q804 (@HeckeWeil.Money.payLeaf 0 40960000 q804)))
   have q969 := HeckeWeil.Money.payRight _ _ _ q967 _ (HeckeWeil.Money.payRight _ _ _ q961 _ q968)
   have q970 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q967 _ q966) q969
   let q971 := q126 + (q942 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q972 := q960 + q971
   have q973 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (@HeckeWeil.Money.payLeft 40960000 q846 _ q965 q798 (@HeckeWeil.Money.payLeaf 40960000 40960000 q798))
   have q974 := HeckeWeil.Money.payRight _ _ _ q967 _ (HeckeWeil.Money.payRight _ _ _ q972 _ q973)
   have q978 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payLeft 40960000 _ q832 q836 q343 (@HeckeWeil.Money.payLeft 40960000 _ q829 q831 q343 (@HeckeWeil.Money.payLeaf 0 40960000 q343)))
   let q979 := HeckeWeil.Money.scale 81920000 q798
   let q980 := q979 + q965
   let q981 := q980 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 0 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q982 := q972 + q981
   have q983 := HeckeWeil.Money.payRight _ _ _ q936 _ (@HeckeWeil.Money.payRight 40960000 q836 _ q832 q802 (@HeckeWeil.Money.payLeft 40960000 q833 q952 q835 q802 (@HeckeWeil.Money.payLeaf 40960000 40960000 q802)))
   have q984 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q982 _ q978) (HeckeWeil.Money.payLeft _ _ _ q982 _ q983)
   let q985 := HeckeWeil.Money.scale 0 q343 + q831
   have q986 := HeckeWeil.Money.payRight _ _ _ q985 _ (@HeckeWeil.Money.payRight 40960000 q835 _ q833 q800 (@HeckeWeil.Money.payRight 40960000 q834 _ _ q800 (@HeckeWeil.Money.payLeaf 40960000 40960000 q800)))
   have q987 := HeckeWeil.Money.payLeft _ _ _ q982 _ (HeckeWeil.Money.payRight _ _ _ q936 _ q986)
   have q989 := HeckeWeil.Money.payLeft _ _ _ q971 _ (@HeckeWeil.Money.payRight 40960000 q841 _ q839 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q840 _ q904))
   let q990 := q985 + q836
   let q991 := q936 + q990
   have q992 := HeckeWeil.Money.payRight _ _ _ q991 _ (HeckeWeil.Money.payLeft _ _ _ q981 _ q989)
   have q993 := HeckeWeil.Money.payLeft _ _ _ q981 _ (@HeckeWeil.Money.payLeft 40960000 q842 _ q971 q790 (@HeckeWeil.Money.payLeft 40960000 q839 _ q841 q790 (@HeckeWeil.Money.payLeaf 40960000 40960000 q790)))
   have q995 := HeckeWeil.Money.payLeft _ _ _ q990 _ (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 _ q873 q935 _
     (@HeckeWeil.Money.payLeft 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 _ _ q850 _
     (@HeckeWeil.Money.payLeaf 0 2838937600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 _)))
   let q996 := HeckeWeil.Money.scale 81920000 q790 + q841
   let q997 := q996 + q971
   let q998 := q997 + q981
   let q999 := HeckeWeil.Money.scale 0 1 + q850
   let q1000 := q999 + q935 + q990 + q998
   have q1001 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120069172 6931 q1000 (q991 + q998) 1 (HeckeWeil.Money.payLeft _ _ _ q998 _ q995)
   have q1002 := HeckeWeil.Money.payLeft _ _ _ q990 _ (@HeckeWeil.Money.payRight 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 q935 _ q999 _
     (@HeckeWeil.Money.payLeft 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 _ _ q934 _
     (@HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 _)))
   let q1003 := q999 + (HeckeWeil.Money.scale 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002401465360000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q934) + q990 + q998
   have q1004 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120069172 10000 q1000 q1003 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q998 _ q1002)
   have q1007 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200946850000 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200518510000
     (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1008 := HeckeWeil.Money.payRight _ _ _ q999 _ (HeckeWeil.Money.payLeft _ _ _ q934 _ q1007)
   have q1009 := HeckeWeil.Money.payLeft _ _ _ q998 _ (HeckeWeil.Money.payLeft _ _ _ q990 _ q1008)
   let q1010 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200946850000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q934
   let q1011 := q999 + q1010 + q990 + q998
   have q1012 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120051851 10000 q1011 q1003 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1009
   have q1013 := HeckeWeil.Money.payLeaf 0 2839347200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832199431132 1
   have q1014 := HeckeWeil.Money.payLeft _ _ _ q1010 _ (HeckeWeil.Money.payLeft _ _ _ q850 _ q1013)
   have q1015 := HeckeWeil.Money.payLeft _ _ _ q998 _ (HeckeWeil.Money.payLeft _ _ _ q990 _ q1014)
   let q1016 := q851 + q1010 + q990 + q998
   have q1017 := HeckeWeil.Money.payScale 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120051851 6932 q1011 q1016 1 q1015
   have q1019 := HeckeWeil.Money.payLeft _ _ _ q990 _ (@HeckeWeil.Money.payRight 64920000 _ q1010 q851 _ (@HeckeWeil.Money.payLeft 64920000 _ _ q934 _
     (@HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200881930000 64920000 _)))
   let q1020 := q851 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200881930000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q934) + q990
   let q1021 := q1020 + q998
   have q1022 := HeckeWeil.Money.payScale 10000 6492 q1021 q1016 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q998 _ q1019)
   have q1023 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0))) _ q917
   have q1024 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q1023
   have q1025 := HeckeWeil.Money.payRight _ _ _ q997 _ (HeckeWeil.Money.payRight _ _ _ q980 _ q1024)
   let q1026 := q997 + (q980 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0)))))
   let q1027 := q1020 + q1026
   have q1028 := HeckeWeil.Money.payScale 10000 4096 q1021 q1027 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (HeckeWeil.Money.payRight _ _ _ q1020 _ q1025)
   have q1030 := HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1031 := HeckeWeil.Money.payRight _ _ _ q851 _ (HeckeWeil.Money.payLeft _ _ _ q934 _ q1030)
   have q1032 := HeckeWeil.Money.payLeft _ _ _ q1026 _ (HeckeWeil.Money.payLeft _ _ _ q990 _ q1031)
   let q1033 := HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q934
   let q1034 := q851 + q1033 + q990
   let q1035 := q1034 + q1026
   have q1036 := HeckeWeil.Money.payScale 10000 19021 q1035 q1027 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1032
   have q1037 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q892
   have q1038 := HeckeWeil.Money.payRight _ _ _ q997 _ (HeckeWeil.Money.payRight _ _ _ q980 _ q1037)
   have q1039 := HeckeWeil.Money.payScale 10000 4096 q1035 (q1034 + (q997 + (q980 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q1034 _ q1038)
   have q1042 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ q965 q979 _ (@HeckeWeil.Money.payRight 40960000 _ _ _ _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
   have q1043 := HeckeWeil.Money.payRight _ _ _ q1034 _ (HeckeWeil.Money.payRight _ _ _ q997 _ q1042)
   have q1044 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ (@HeckeWeil.Money.payRight 40960000 _ q847 q979 q804 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q804 (@HeckeWeil.Money.payLeaf 0 40960000 q804)))
   have q1045 := HeckeWeil.Money.payRight _ _ _ q1034 _ (HeckeWeil.Money.payRight _ _ _ q997 _ q1044)
   let q1047 := q979 + q847 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   have q1048 := HeckeWeil.Money.payLeft _ _ _ q1047 _ (@HeckeWeil.Money.payRight 16384000000 _ q971 q996 q726 (@HeckeWeil.Money.payRight 16384000000 _ _ q126 q726 (@HeckeWeil.Money.payLeft 16384000000 q844 q942 _ q726 q931)))
   let q1050 := q844 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1051 := q126 + q1050
   let q1052 := q996 + q1051
   let q1053 := q1052 + q1047
   have q1054 := HeckeWeil.Money.payLeft _ _ _ q1053 _ (@HeckeWeil.Money.payLeft 16384000000 _ _ q990 q727 (@HeckeWeil.Money.payRight 16384000000 q1033 _ q853 q727 (@HeckeWeil.Money.payRight 16384000000 q934 q895 _ q727 q926)))
   have q1057 := HeckeWeil.Money.payLeft _ _ _ q847 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q798)
   have q1058 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 11 0)) + HeckeWeil.Money.scale 40960000
     (Real.log (HeckeWeil.Money.NormLemma.qp 2 0)))) _ q1057
   let q1059 := q853 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q895)
   have q1060 := HeckeWeil.Money.payRight _ _ _ (q1059 + q990) _ (HeckeWeil.Money.payRight _ _ _ q1052 _ q1058)
   have q1061 := HeckeWeil.Money.payLeft _ _ _ q831 _ (HeckeWeil.Money.payLeaf 0 40960000 q343)
   have q1062 := HeckeWeil.Money.payRight _ _ _ q1059 _ (HeckeWeil.Money.payLeft _ _ _ q836 _ q1061)
   have q1063 := HeckeWeil.Money.payLeft _ _ _ (q1052 + q848) _ q1062
   have q1065 := HeckeWeil.Money.payLeft _ _ _ q1051 _ (@HeckeWeil.Money.payLeft 40960000 q839 _ q841 q790 (@HeckeWeil.Money.payLeaf 40960000 40960000 q790))
   let q1066 := q1059 + q837
   have q1067 := HeckeWeil.Money.payRight _ _ _ q1066 _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q1065)
   have q1068 := HeckeWeil.Money.payLeft _ _ _ q837 _ (@HeckeWeil.Money.payRight 81920000 _ q914 q853 _ (@HeckeWeil.Money.payLeft 81920000 _ _ q895 _
     (@HeckeWeil.Money.payLeaf 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200691720000 81920000 _)))
   let q1069 := q842 + q1051 + q848
   let q1070 := q853 + q914 + q837
   have q1071 := HeckeWeil.Money.payScale 40960000 2 (q1066 + q1069) (q1070 + q1069) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1069 _ q1068)
   have q1072 := HeckeWeil.Money.payLeft _ _ _ q848 _ (@HeckeWeil.Money.payRight 40960000 q1051 _ q842 q110 (@HeckeWeil.Money.payLeft 40960000 q126 q843 q1050 q110 (@HeckeWeil.Money.payLeaf 0 40960000 q110)))
   have q1073 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1071 (HeckeWeil.Money.payRight _ _ _ q1070 _ q1072)
   let q1075 := q842 + (q843 + q1050) + q848
   have q1076 := HeckeWeil.Money.payLeft _ _ _ q1075 _ (@HeckeWeil.Money.payLeft 40960000 _ _ q837 _ (@HeckeWeil.Money.payRight 40960000 _ q914 q853 _ (@HeckeWeil.Money.payRight 40960000 q825 q895 _ _
     (HeckeWeil.Money.payRight _ _ _ q824 _ q885))))
   have q1077 := HeckeWeil.Money.payLeft _ _ _ q1075 _ (@HeckeWeil.Money.payLeft 81920000 _ _ q837 _ (@HeckeWeil.Money.payRight 81920000 _ q826 q853 _ (@HeckeWeil.Money.payLeft 81920000 _ _ q825 _ q908)))
   have q1078 := HeckeWeil.Money.payScale 40960000 2 (q853 + (HeckeWeil.Money.scale 4096000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200773640000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + q825) + q837 + q1075) (q854 + q1075) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q1077
   have q1079 := HeckeWeil.Money.payRight _ _ _ q842 _ (@HeckeWeil.Money.payRight 40960000 q1050 _ q843 _ (@HeckeWeil.Money.payRight 40960000 _ _ q844 _ (@HeckeWeil.Money.payLeaf 0 40960000 _)))
   have q1080 := HeckeWeil.Money.payRight _ _ _ q854 _ (HeckeWeil.Money.payLeft _ _ _ q848 _ q1079)
   have q1086 := fun (q796 : Real.log 1 ≤ HeckeWeil.Money.scale 2 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q797 : q798 ≤ q343) (q799 : q790 = Real.log
     (HeckeWeil.Money.NormLemma.qp 299 0) + q800) (q801 : q800 = q343 + q802) (q803 : q798 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q804) (q805 : 0 < q727) (q806 : q110 = q108 + q105) (q807 : q802 = q101 + q105)
     (q808 : q726 ≤ q5) (q809 : q726 = q727) (q810 : Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q804)
     (q811 : HeckeWeil.Money.scale 19021 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) (q812 : HeckeWeil.Money.scale 6492 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ HeckeWeil.Money.scale 4096 (Real.log (HeckeWeil.Money.NormLemma.qp 2 0))) (q813 : Real.log (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log (HeckeWeil.Money.NormLemma.qp 2 0)) (q814 : Real.log (HeckeWeil.Money.NormLemma.qp 299 0) = HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + Real.log
     (HeckeWeil.Money.NormLemma.qp 11 0)) (q815 : HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q816 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0))) (q817 : Real.log 1 = 0) (q818 : Real.log (Real.exp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q819 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q820 : q108 = -q101) (q821 : q101 = q100) (q822 : q99 = HeckeWeil.Money.scale 100 q5) => have q858 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q855 q857 (HeckeWeil.Money.flipEq _ _ q822) :); have q861 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payScale 81920000 2 _ _ q99 q857) q860 (HeckeWeil.Money.flipEq _ _ q821) :); have q868 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q863 (HeckeWeil.Money.payNeg _ _ _ _ q867) (@HeckeWeil.Money.weakenEq q108 _ q820) :);
     have q869 := (HeckeWeil.Money.stepLL _ _ _ q858 (HeckeWeil.Money.stepLL _ _ _ q861 q868) :); have q881 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q876 q880 (@HeckeWeil.Money.flipEq _ _ q819) :);
     have q884 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q866 _ q879) q883 (@HeckeWeil.Money.flipEq _ _ q818) :); have q890 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 40960000 _) q889
     (HeckeWeil.Money.flipEq _ _ q817) :); have q891 := (HeckeWeil.Money.stepLL _ _ _ q881 (HeckeWeil.Money.stepLL _ _ _ q884 q890) :); have q907 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q903 (HeckeWeil.Money.payRight _ _ _ q896 _ q906)
     (@HeckeWeil.Money.flipEq _ _ q814) :); have q925 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q921 (HeckeWeil.Money.payRight _ _ _ q915 _ q924) (@HeckeWeil.Money.flipEq _ _ q813) :); have q938 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q930 q937
     (HeckeWeil.Money.flipEq _ _ q809) :); have q939 := (HeckeWeil.Money.stepLL _ _ _ q907 (HeckeWeil.Money.stepLL _ _ _ q925 q938) :); have q950 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q948 (HeckeWeil.Money.payLeft _ _ _ q944 _ q949)
     (@HeckeWeil.Money.flipEq q802 _ q807) :); have q963 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q953 _ q951) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q957 q962) (@HeckeWeil.Money.weakenEq q110 _ q806) :);
     have q975 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q970 q974 (@HeckeWeil.Money.flipEq q798 _ q803) :); have q976 := (HeckeWeil.Money.stepLL _ _ _ q950 (HeckeWeil.Money.stepLL _ _ _ q963 q975) :); have q977 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q869 q891) (HeckeWeil.Money.stepLL _ _ _ q939 q976) :); have q988 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q984 q987 (@HeckeWeil.Money.flipEq q800 _ q801) :); have q994 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q992 q987) (HeckeWeil.Money.payRight _ _ _ q991 _ q993) (@HeckeWeil.Money.flipEq q790 _ q799) :); have q1005 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1001 q1004 q816 :);
     have q1006 := (HeckeWeil.Money.stepLT _ _ _ q988 (HeckeWeil.Money.stepLT _ _ _ q994 q1005) :); have q1018 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1012 q1017 q815 :); have q1029 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1022 q1028 q812 :);
     have q1040 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1036 q1039 q811 :); have q1041 := (HeckeWeil.Money.stepTL _ _ _ q1018 (HeckeWeil.Money.stepLL _ _ _ q1029 q1040) :);
     have q1046 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1043 q1045 q810 :); have q1049 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1034 _ q1048) (@HeckeWeil.Money.payLeft 16384000000 q1034 _ _ q5
     (@HeckeWeil.Money.payLeft 16384000000 _ _ q990 q5 (@HeckeWeil.Money.payLeft 16384000000 q851 q853 q1033 q5 q828))) q808 :); have q1055 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 16384000000 _) q1054 q805 :);
     have q1056 := (HeckeWeil.Money.stepLT _ _ _ q1046 (HeckeWeil.Money.stepLT _ _ _ q1049 q1055) :); have q1064 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1060 q1063 q797 :); have q1081 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1076
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1078 q1080) q796 :); have q1085 := (fun (q823 : q790 ≤ q789) => have q1074 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1067 q1073 q823 :); have q1082 := (HeckeWeil.Money.stepLL _ _ _ q1064
     (HeckeWeil.Money.stepLL _ _ _ q1074 q1081) :); have q1083 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q1006 q1041) (HeckeWeil.Money.stepTL _ _ _ q1056 q1082) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q977 q1083) :) :); (HeckeWeil.Money.refuteLe _ _ q1085 :)
   have q1087 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1093 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q1097 := fun (q1088 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1089 : HeckeWeil.Money.scale 10000 (Real.log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q1091 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q1088 :);
     have q1092 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
     (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q1089 :); have q1096 := (fun (q1090 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q1094 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q1093 q1090 :);
     have q1095 := (HeckeWeil.Money.stepTT _ _ _ q1091 (HeckeWeil.Money.stepTT _ _ _ q1092 q1094) :); (HeckeWeil.Money.crash _ q1095 :) :); (HeckeWeil.Money.refuteLt _ _ q1096 :)
   have q1098 := HeckeWeil.Money.protectCut _ q1097 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q1099 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q1087 2) HeckeWeil.Money.DB.onePos q1098
   have q1106 := fun (q1100 : q726 = q727) (q1101 : q726 ≤ q5) => have q1105 := (fun (q1102 : q5 < q727) => have q1103 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q726 q5 q734 (@HeckeWeil.Money.payLeft 1 _ _ _ q5
     (@HeckeWeil.Money.payLeaf 1 1 q5)) q1101) (@HeckeWeil.Money.payLt 0 _ _ _ q5 q727 (@HeckeWeil.Money.payLeft 1 _ _ _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5)) q732 q1102) :); have q1104 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 1 _ _ _ q727 q726 q732 q734 (@HeckeWeil.Money.flipEq q726 q727 q1100)) q1103 :); (HeckeWeil.Money.crash _ q1104 :) :); (HeckeWeil.Money.refuteLt _ _ q1105 :)
   have q1107 := HeckeWeil.Money.protectCut _ q1106 (HeckeWeil.Money.DB.rpLog _ _ _ q741 q742) q749
   have q1108 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q727) _ _ _ (HeckeWeil.Money.Bridge.right q5) (HeckeWeil.Money.DB.mulPP _ _ q759 q767) q1107
   have q1109 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 299 0 q10) (HeckeWeil.Money.DB.mulPP _ _ q768 q771)
   have q1110 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q768 q771)
   have q1111 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q759 q767)
   have q1112 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q7) q770
   have q1113 := HeckeWeil.Money.DB.mulPP _ _ q1112 (scale_pos c.q)
   have q1114 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
   have q1115 := HeckeWeil.Money.LogConst.powBound 1 2 6492 4096 rfl
   have q1116 := HeckeWeil.Money.LogConst.splitLog 299 24 1 11 rfl
   have q1117 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1118 := HeckeWeil.Money.protectCut _ q1086 q1099 q1108 (HeckeWeil.Money.DB.mulLogP _ _ q1109) q1110 q1111 (HeckeWeil.Money.DB.mulPP _ _ q759 q767) (HeckeWeil.Money.DB.mulLogP _ _ q1113) (HeckeWeil.Money.DB.mulLogP _ _ q771) q749
     (HeckeWeil.Money.DB.rpLog _ _ _ q741 q742) (@HeckeWeil.Money.DB.logPosLe _ q725 (@Real.exp_pos _) q766) q1114 q1115
     (HeckeWeil.Money.LogConst.splitLog 11 1 2 2 rfl) q1116 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q1117 (Real.log_inv q7) (HeckeWeil.Money.DB.powLog q6 2)
     (HeckeWeil.Money.DB.powLog q4 100)
   have q1119 := HeckeWeil.Money.payLt _ _ _ _ _ _ q786 (HeckeWeil.Money.payLeft _ _ _ q624 _ q787) (HeckeWeil.Money.protectCut _ q795 q1118 q1109)
   have q1120 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q720 q772) (HeckeWeil.Money.stepLT _ _ _ q782 q1119)
   have q1122 := fun (q603 : ¬x ≤ 3 * cash c) => have q711 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q710 q603) :); have q712 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q697 _ q703) q707 q711 :); have q717 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q692 q701) (HeckeWeil.Money.stepTL _ _ _ q712 q716) :); have q1121 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q656 q685) (HeckeWeil.Money.stepTT _ _ _ q717 q1120) :); (HeckeWeil.Money.crash _ q1121 :)
   have q1123 := @Sampler.mk qi1 qi2 _ _ _ _ _ _ _ _ wt (Classical.byContradiction q96) (Classical.byContradiction q289) (Classical.byContradiction q602) (Classical.byContradiction q1122)
   exact Exists.intro _ q1123)

end Duo
end Activation.Scene
end OAI.NumberTheory.ShaFiniteness
