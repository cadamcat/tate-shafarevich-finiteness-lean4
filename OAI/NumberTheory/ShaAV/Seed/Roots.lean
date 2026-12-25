-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.GlobalTuple
public import OAI.NumberTheory.ShaAV.Seed.Prelim
public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.Seed.Inner.Majority
import OAI.NumberTheory.ShaAV.Seed.Ram.Sampling
import OAI.NumberTheory.ShaFiniteness.Pad.Transport

/-!
# Producing the marked root

We use local targets at p for the prescribed marks and for unramifiedness.
Simultaneously we force a majority orbit using a target at an auxiliary
fixed prime q. Rounding globally at the stated budget is possible thanks
to the spanning hypothesis. Finally we apply the arithmetic complete
intersection bounds and sample via the majority orbit.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real
open OAI.NumberTheory.ShaFiniteness.Seed (Often)

variable {X : AV} {u : ParamV} {p : Nat.Primes} {m : ℕ} {ι : Type}
variable {F K : Amb} {d : X.Defined F} {z : Pad p → ι → X}

lemma Marks.size' [Fintype ι] (hz : Marks u K m z) {c : ℕ} (hc : c ≤ u.Y) :
    (Fintype.card ι ≤ 1 ∧ m + c ≤ ell u) ∨ (Fintype.card ι ≤ 2 ∧ (m+1)*c ≤ ell u) := by
  rcases hz.size with h|h
  · exact .inl ⟨h.1, (Nat.add_le_add_left hc m).trans h.2⟩
  · right; rw [Nat.mul_comm]; exact ⟨h.1, (Nat.mul_le_mul_right _ hc).trans h.2⟩

variable [NNData] [NumberField F] [NumberField K]
variable {C R : ℝ} {f : Fin X.g → X → ℂ} {x : X}

lemma unram [Pads] (hFK : F ≤ K) (hun : Unram K p)
    (rep : Report d K u C R f)
    (s : ∀ e, IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField ((X.auto d).field K x)] :
    Unram ((X.auto d).field K x) p := by
  apply Action.unram_of_rep _ hFK (rep.smooth hx) hun
  intro e he y hy g hg
  have hym := rep.orbit hx hy
  have hf := Pads.unram_iff_inertia.mp hun e g.val hg
  have hgy : (X.auto d).act g y ∈ zeros f := rep.orbit hym ⟨g, hf, rfl⟩
  exact (s e he).fixed (sup_le ((le_alg K).trans (alg_le_padAlg e)) (padQ_le e)) y hym
    ((rep.rat hym).mono (alg_le_padAlg e)) _ hg (hf.sup (fixes_padQ_of_inertia hg)) hgy

lemma Majority.often [Fintype ι] (maj : Majority d K u f x)
    (hFK : F ≤ K) (hz : Marks u K m z)
    (rep : Report d K u C R f)
    (s : ∀ e, IsRep K e → Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f)
    (hx : x ∈ zeros f) [NumberField ((X.auto d).field K x)]
    {r : ℝ} (hr : 0 ≤ r)
    (hb : (r + loss u) * (ell u : ℝ)^X.g ≤ (m : ℝ)^X.g) (i : ι) :
    Often ((X.auto d).field K x) r (fun e : Pad p => X.chord (.fin e) x (z e i) < 1) := by
  apply Action.often _ hFK (rep.smooth hx) (fun e y => X.chord (.fin e) y (z e i) < 1)
  · intro e e' g hf he y hy
    have top (x : X) : X.Rat ⊤ x := fun _ => trivial
    change X.chord _ (X.act _ y) _ < 1
    rw [← hz.cov _ hf e e' he i, (d g.property).chord_act]
    refine lt_of_eq_of_lt ?_ hy
    exact (top y).chord_eq (top _) (fun a _ => he a)
  · intro e he
    exact maj.mark rep hx _ ((s e he).count i).symm.le hr hb

variable [Pads] [Inner.MajorityKit] [Mark.Target] [Volume.Theory]
variable [MetricKit] [X.Algebraic] [X.Standard]

set_option maxHeartbeats 4000000 in
theorem roots (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) :
    ∀ᶠ u in largeV X.g, Roots d S u := by
  obtain ⟨q, c, -, majority⟩ := (Inner.MajorityKit.often X hg).exists
  obtain ⟨c', mark⟩ := Mark.Target.target X hg
  obtain ⟨C, lo, bound⟩ := Volume.Theory.exists_bound X
  filter_upwards [eventual_real X.g (log q.val), eventual_nat X.g c, eventual_nat X.g c',
    eventual_real X.g C, eventual_nat X.g X.e, eventual_nat X.g (Fintype.card X.ι),
    eventually_small_primes X.g S, ParamV.eventually_dim]
    with u hq hc hc' hi he size hs hd
  intro p hp hp' K nK hFK budget m ι fin non z hz R hR hR' span r hr hb
  have defn := d.mono hFK
  have pq : p ≠ q := by
    rintro rfl
    exact (hp.trans hq).not_gt (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : ℝ := Nat.cast u.Y
                                    have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453247999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                    let q4 := log (ParamV.P u)
                                    let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 q4
                                    let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q5
                                    have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q3
                                    let q8 : ℝ := Nat.cast u.base.t
                                    let q9 := q8 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                    let q10 := log q9
                                    let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324800000000 q10
                                    let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log 1) + q11
                                    let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q12
                                    have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q7
                                    let q15 := log q8
                                    let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q15
                                    let q17 := log q4
                                    let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q17
                                    let q19 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267 (log (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q18)
                                    let q20 : ℝ := Nat.cast (Param.r u.base)
                                    let q21 := log q20
                                    let q22 := log q21
                                    let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q22
                                    let q24 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q8
                                    let q25 := log q24
                                    let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q25
                                    let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q26
                                    let q28 := q23 + q27
                                    let q29 := q19 + q28
                                    have q30 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q14
                                    let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q6
                                    let q32 := q31 + q13
                                    let q33 := q32 + q29
                                    let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453247999982670000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q6 + q13 + q29
                                    have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324799998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q33 q34 1 q30
                                    have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324799998267 58970934187398635718202819467925431045324799998267
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                    have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q36
                                    have q38 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q37
                                    have q39 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q13 _ q38
                                    have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q39
                                    have q41 := OAI.NumberTheory.HeckeWeil.Money.payScale 58970934187398635718202819467925431045324799998267 1 q33
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649599996534
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q5) + q13 + q29)
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q40
                                    have q42 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q41 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                    have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324799998267 58970934187398635718202819467925431045324799998267 (log (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                    have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q43
                                    have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q44
                                    have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q45
                                    have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q32 _ q46
                                    have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q40 q47 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                    have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 589709341873986357182028194679254310453248
                                      (log 1)
                                    have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q49
                                    have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q50
                                    have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q51
                                    let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 117941868374797271436405638935850862090649599996534 (log (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q18
                                    let q54 := q16 + q53
                                    let q55 := q54 + q28
                                    have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q52
                                    have q57 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                    have q58 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q56 q57
                                    have q59 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q58
                                    have q60 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q42 q59
                                    have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324800000000 q10
                                    have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                                      (log 1)) _ q61
                                    have q63 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q62
                                    have q64 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q63
                                    have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q64
                                    let q66 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q10
                                    let q67 := q31 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                                      (log 1) + q66))
                                    let q68 := q67 + q55
                                    have q69 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 100000000 q68
                                      (q31 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744
                                      (log 1) + q11)) + q55) q10 q65
                                    have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q54 _ q28 q15
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q16 _ q53 q15
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q15)))
                                    have q71 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q68
                                      (q67 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q15 + q53 + q28)) q15 q70
                                    have q72 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                                    have q73 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q72
                                    have q74 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q73
                                    have q75 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q69 q71 q74
                                    have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q27 q23 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q26 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 589709341873986357182028194679254310453248 _)))
                                    have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q76
                                    have q78 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q77 q70
                                    have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q25
                                    have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q79
                                    have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q80
                                    have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q81
                                    have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q82
                                    have q93 := fun (q84 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                      (q85 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                      have q87 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q84 :); have q88 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q85 :); have q91 := (fun (q86 : log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q89 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q88 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q86) :);
                                      have q90 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q87 q89 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q90 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q91 :)
                                    have q94 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q93 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                    have q95 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                    have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                    have q97 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                    have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                    have q99 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q98 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                    have q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q96 q99
                                    have q101 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q100 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                    have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q95 q101
                                    have q103 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q102
                                    have q104 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q103 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
                                    have q105 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q104 (Param.t_big u.base)
                                    have q106 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q105
                                    have q107 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q94 q106
                                    have q108 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q107
                                    have q109 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q78 q83 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q108)
                                    have q110 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                      (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                    let q111 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q25
                                    have q112 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q111 _ q110
                                    have q113 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q112
                                    have q114 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q113
                                    have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q114
                                    have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928906166208676010582450996767710394653343744 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
                                      (log 1)
                                    have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q116
                                    have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q117
                                    have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q118
                                    let q120 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q111
                                    have q121 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q54 + (q23 + q120)) _ q119
                                    have q122 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    have q132 := fun (q123 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                      (q124 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                      have q126 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) q123 :); have q127 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) q124 :); have q130 := (fun (q125 : 1 ≤ log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q128 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q127 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) q125) :); have q129 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q126 q128 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q129 :) :);
                                      (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q130 :)
                                    have q133 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q132 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                    have q134 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q122 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) q94 q133
                                    have q135 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q115 q121 q134
                                    have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q109 q135
                                    have q137 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q75 q136
                                    have q138 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q60 q137
                                    have q139 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q79
                                    let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q26
                                    have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q140 q120 q23 q25 q139
                                    have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q141
                                    let q143 := q31 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992
                                      (log 1) + q66))
                                    have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q142
                                    have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q22
                                    have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ q145
                                    have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q146
                                    have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q147
                                    have q149 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
                                    have q150 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q21
                                    let q152 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)
                                    have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q152) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)
                                    have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q21) _ q155
                                    have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q152
                                    let q158 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
                                    have q159 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q157
                                    have q160 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q21) _ q159
                                    have q166 := fun (q151 : q152 = q24) (q153 : q152 ≤ q21) => have q161 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q160 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q151) :);
                                      have q164 := (fun (q154 : q21 < q24) => have q162 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q152 q21 q160
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21)) q153) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q21 q24
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q21)) q156 q154) :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q161 q162 :);
                                      (OAI.NumberTheory.HeckeWeil.Money.crash _ q163 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q164 :)
                                    have q167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    have q168 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                    have q169 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q167 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q168)
                                    have q170 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q8 q168
                                    have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q20
                                    have q172 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                    have q173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q172 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)))
                                    have q174 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q171 q173
                                    have q175 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q174 (Param.r_eq u.base)
                                    have q176 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q170 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q175)
                                    have q177 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q166 q169 q176
                                    have q178 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q149 _ _ _ q150 q107 q177
                                    have q179 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q148 q178
                                    have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 58970934187398635718202819467925431045324799998267 q10
                                    have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999856632913733604048450537937146062280685780992
                                      (log 1)) _ q180
                                    have q182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q181
                                    have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q182
                                    let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q22
                                    let q185 := q184 + q140
                                    let q186 := q19 + q185
                                    have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q183
                                    let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q9
                                    have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q191 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
                                      (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
                                    have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
                                      (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9)
                                    have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ q193
                                    have q202 := fun (q188 : q2 ≤ q9) (q189 : rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ q2) =>
                                      have q195 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q192 q194 q188 :); have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q191 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q192 q189 :); have q200 := (fun (q190 : q9 < rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                      have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q194 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q191 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q190 :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q196 q197 :);
                                      have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q195 q198 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q199 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q200 :)
                                    have q203 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                    have q204 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                    have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                    have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                    have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                    have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q206 q207
                                    have q209 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                    have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                    have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q209 q210
                                    have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q208 q211
                                    have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q205 q212
                                    have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q213
                                    have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                    have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q214 q215
                                    have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q96 q216
                                    have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                    have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q217 q218
                                    have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q204 q219
                                    have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q203 q220
                                    have q222 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8) q221
                                    have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q222
                                    have q224 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q223 (ParamV.y_small u)
                                    have q225 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q202 q224 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ q2 _ q2 q103
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)) (@ParamV.y_big u))
                                    have q226 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) (@exp_pos _) q225
                                    have q227 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 58970934187398635718202819467925431045324799998267 _ _ q143 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 58970934187398635718202819467925431045324799998267 q19 q54 _ _ q45)) q187 q226
                                    have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log 1)
                                    let q229 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267 q10
                                    have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q228
                                    have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q230
                                    have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q231
                                    have q233 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q232
                                    have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log 1) + q229
                                    have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q234
                                    have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q236
                                    have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _ q237
                                    let q239 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q235
                                    let q240 := q31 + q239
                                    have q241 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496 1
                                      (q31 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q235) + q186) (q240 + q186) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q238
                                    have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                    have q243 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q242
                                    have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q243
                                    have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q244
                                    have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q240 _ q245
                                    have q247 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q241 q246
                                    have q248 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q122 1
                                    have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                    have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q254
                                    have q261 := fun (q249 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                      (q250 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                      have q252 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) q249 :); have q253 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) q250 :); have q259 := (fun (q251 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) => have q256 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) q255 q251 :);
                                      have q257 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q253 q256 :); have q258 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q252 q257 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q258 :) :);
                                      (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q259 :)
                                    have q262 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q261 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                    have q263 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q248 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q262
                                    have q264 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q233 q247 q263
                                    have q265 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q227 q264
                                    have q266 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q179 q265
                                    have q267 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1733 q4
                                    have q268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q267
                                    have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q268
                                    have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q269
                                    let q271 := q19 + (q184 + q27)
                                    have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q270
                                    have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 58970934187398635718202819467925431045324799998267 1733 q10
                                    have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999974999999999999999999999999999999999999999999999999999999999928316456866802024225268968573031140342890496
                                      (log 1)) _ q273
                                    have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736 (log
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q274
                                    let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
                                    let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q276
                                    have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q275
                                    have q279 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q271 _ q278
                                    have q280 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u)
                                    have q281 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q170 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q175)
                                    have q282 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q281
                                    have q283 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                    have q284 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q20 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q283 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q20 q20 _ _ q171 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q20 99))
                                    have q285 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                    have q286 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q284 q285
                                    have q287 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q286 (@And.left _ _ (@ParamV.P_bounds u))
                                    have q288 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q282 q287
                                    have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)
                                    have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q191 _ q292
                                    let q294 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u) + q191
                                    have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q294 (OAI.NumberTheory.HeckeWeil.Money.scale 1 (ParamV.P u) + q191) (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) (ParamV.P u) q293
                                    have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q294 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q2)
                                    have q302 := fun (q289 : ParamV.P u ≤ q2) (q290 : q2 ≤ q9) => have q297 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q295 q296 q289 :); have q300 := (fun (q291 : q9 < ParamV.P u) =>
                                      have q298 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q2 q9 q296 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q294 _ _ q9
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q191 _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))) q290) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q9 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q294 _ _ q9 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q191 _ _ q9 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q9))) q295 q291) :);
                                      have q299 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q297 q298 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q299 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q300 :)
                                    have q306 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496 2948546709369931785910140973396271552266240
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q306
                                    have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q277 _ q307
                                    have q309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q308
                                    let q310 := q277 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q12)
                                    let q311 := q277 + (OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q12)
                                    have q312 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 5 (q310 + q29) (q311 + q29) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q309
                                    have q313 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q311 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q28 _ q19 q22
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q23 q184 q27 q22 q145))
                                    have q314 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q312 q313
                                    have q315 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q17
                                    have q316 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267 (log (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q315
                                    have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q316
                                    have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q28 _ q317
                                    have q319 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q310 _ q318
                                    let q321 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q21
                                    have q323 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q21
                                    have q328 := fun (q320 : 0 < q321) => have q326 := (fun (q322 : q21 ≤ 0) => have q324 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q323 q322 :);
                                      (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q324 q320 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q326 :)
                                    let q330 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q321
                                    let q331 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q21
                                    let q336 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q21
                                    let q337 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q152
                                    let q338 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q24 + q337
                                    let q339 := q336 + q330 + q338
                                    have q340 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q339 (q331 + q330 + q338) q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q21
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q331 q330 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q21)))
                                    let q341 := q336 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q321
                                    have q342 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q339 (q341 + q338) q321 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q338 q321 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q330 _ q336 q321
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q321)))
                                    have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q24
                                    have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q337 _ q344
                                    have q346 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q345
                                    have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q152
                                    have q348 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q347
                                    have q349 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q348
                                    have q359 := fun (q329 : q330 = q331) (q332 : q152 = q24) (q333 : q152 ≤ q21) (q334 : 0 < q24) => have q343 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q340 q342
                                      (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q329) :); have q350 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q346 q349 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q332) :);
                                      have q351 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q343 q350 :); have q352 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q349
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q341 _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q336 q331 _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q21))) q333 :);
                                      have q357 := (fun (q335 : q321 ≤ 0) => have q353 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q338 q321
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q330 _ q331 q321 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q321))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q335 :);
                                      have q354 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q338 _ q24 q345) q334) q353 :); have q355 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q352 q354 :);
                                      have q356 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q351 q355 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q356 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q357 :)
                                    have q360 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q21
                                    have q361 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q359 q360 q169 q176 q107
                                    have q362 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q328 q361
                                    let q364 := log (q20 ^ 100)
                                    let q370 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + q336
                                    let q371 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q24
                                    let q372 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q152
                                    let q373 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q364 + q372
                                    let q374 := q371 + q373
                                    let q375 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + q331 + q374
                                    have q376 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q370 + q374) q375 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q336 q331 _ q21
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q21)))
                                    have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q364
                                    have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q372 _ q377
                                    have q379 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q371 _ q378
                                    have q380 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q370 _ q379
                                    have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q152
                                    have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q364) _ q382
                                    have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q383
                                    have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q370 _ q384
                                    have q390 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q158 _ q378
                                    let q391 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q21
                                    let q392 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4 + q391
                                    have q393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q392 _ q390
                                    have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q391 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q4)
                                    let q395 := q158 + q373
                                    have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q395 _ q394
                                    let q398 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q4 + q391
                                    have q399 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q398 + q395)
                                    have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q24
                                    have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q373 _ q400
                                    have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight 68 q395 q374 q398 q24 q401
                                    have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q394
                                    have q405 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q392 + q374) q375 q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 32 q392 _ q374 q21
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 32 q391 q331 _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q21)))
                                    have q412 := fun (q363 : q364 = q331) (q365 : q152 = q24) (q366 : q152 ≤ q21) (q367 : q364 ≤ q4) (q368 : 0 < q24) => have q381 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q380
                                      (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q363) :); have q386 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q370 q24
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q158 q371 _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q24))) q385 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q365) :);
                                      have q387 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q385 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q370 _ _ q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q336 _ _ q21
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q21))) q366 :); have q388 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q386 q387 :);
                                      have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q381 q388 :); have q397 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q393 q396 q367 :);
                                      have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q399 q402 q368 :); have q410 := (fun (q369 : q4 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q21) =>
                                      have q406 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q404 q405 q369 :); have q407 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q403 q406 :);
                                      have q408 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q397 q407 :); have q409 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q389 q408 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q409 :) :);
                                      (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q410 :)
                                    have q413 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q20 100
                                    have q414 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q282 q287
                                    have q415 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q412 q413 q169 q176 q414 q107
                                    have q416 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q21) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q21 q22 q150 5) _ _ _
                                      (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q362 q415
                                    have q417 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q314 q319 q416
                                    have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
                                    have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q276 _ q419
                                    let q421 := OAI.NumberTheory.HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999950000000000000000000000000000000000000000000000000000000000004649958543974624103227014010555112609546240
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q12
                                    have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q420
                                    let q423 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 58970934187398635718202819467925431045324799998267 (log (rexp
                                      (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q17) + q28
                                    have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ q422
                                    have q425 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q29 _ _ q17 q318) q424
                                    have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q423 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 75482795759870253719299608918944551738015744 _ q421 q277 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 75482795759870253719299608918944551738015744 _ _ q12 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999949999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496 75482795759870253719299608918944551738015744 _)))
                                    let q427 := q310 + q423
                                    have q428 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q427 (q277 + q421 + q423) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q426
                                    have q429 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q428
                                    have q430 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q425 q429
                                    have q431 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q276 + q421 + q29) q427
                                      (q17 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q430
                                    have q432 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) 128 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _
                                      (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q21 q22 q150 5) _ q4 q17 (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q4) q362 q415)
                                    have q433 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q29 q4 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ _ q421 q4
                                      (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q276 q6 _ q4 q268))) q432
                                    have q434 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 850705917302346158658436518579420528639999999975000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                      (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                    have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q12 _ q434
                                    let q436 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q6
                                    have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q436 _ q435
                                    have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ q437
                                    let q439 := q436 + q13 + q29
                                    have q440 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052863999999997500000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q439
                                      (q436 + q421 + q29) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q438
                                    have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453247999982670000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q436 _ q13 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453247999982670000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q6 _
                                      (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453247999982670000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
                                    have q442 := OAI.NumberTheory.HeckeWeil.Money.payScale 85070591730234615865843651857942052863999999997500000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q439 q34 1 q441
                                    have q443 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q440 q442 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                    have q444 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q433 q443
                                    have q448 := fun (q1 : ¬q2 < ParamV.P u) => have q303 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q302 (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1) q224 :);
                                      have q304 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q280 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q9) q288 q303 :);
                                      have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q272 q279 q304 :); have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q305 q417 :);
                                      have q445 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q418 q444 :); have q446 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q266 q445 :);
                                      have q447 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q138 q446 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q447 :)
                                    exact Classical.byContradiction q448))
  -- Local targets.
  choose a am ac ab ha using fun e => mark m (ell u) hz.pos ι (hz.size' hc') p
    (p_larger hp hc').le e (K ⊔ padQ e) (defn.mono le_sup_left) (z e) (hz.rat e) (hz.sep e)
  choose b bm bc bb maj using fun e =>
    majority K defn e (ell u) (hc.trans (by (set_option backward.isDefEq.respectTransparency false in
                                             have qq2 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                             let qq3 := log (ParamV.P u)
                                             let qq4 := OAI.NumberTheory.HeckeWeil.Money.scale 519900 qq3
                                             let qq5 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq4
                                             have qq6 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq5 _ qq2
                                             let qq7 : ℝ := Nat.cast u.base.t
                                             let qq8 := qq7 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
                                             let qq9 := log qq8
                                             let qq10 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597440000000000 qq9
                                             let qq11 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log 1) + qq10)
                                             have qq12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq6
                                             let qq13 := log qq7
                                             let qq14 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 qq13
                                             let qq15 := ParamV.P u ^ 300
                                             let qq16 := log qq15
                                             let qq17 := OAI.NumberTheory.HeckeWeil.Money.scale 1733 qq16
                                             let qq18 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log qq3)
                                             let qq19 : ℝ := Nat.cast (Param.r u.base)
                                             let qq20 := log qq19
                                             let qq21 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 (log qq20)
                                             let qq22 := qq18 + qq21
                                             let qq23 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * qq7
                                             let qq24 := log qq23
                                             let qq25 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 qq24
                                             let qq26 := qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq25)
                                             let qq27 := qq14 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq17) + qq26
                                             have qq28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq27 _ qq12
                                             let qq29 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + qq5 + qq11
                                             let qq30 := qq29 + qq27
                                             let qq31 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + qq5
                                             have qq32 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 qq30
                                               (qq31 + qq11 + qq27) 1 qq28
                                             have qq33 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                             have qq34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq4 _ qq33
                                             have qq35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ qq34
                                             have qq36 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq35
                                             have qq37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq27 _ qq36
                                             have qq38 := OAI.NumberTheory.HeckeWeil.Money.payScale 17691280256219590715460845840377629313597439999998267 1 qq30
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + qq4) + qq11 + qq27)
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) qq37
                                             have qq39 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq32 qq38 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                             have qq40 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 17691280256219590715460845840377629313597439999998267 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                             have qq41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq17 _ qq40
                                             have qq42 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq14 _ qq41
                                             have qq43 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq26 _ qq42
                                             have qq44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq29 _ qq43
                                             have qq45 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq37 qq44 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                             have qq46 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 519900 qq3
                                             have qq47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ qq46
                                             have qq48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1) _ qq47
                                             have qq49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq11 _ qq48
                                             let qq50 := qq14 + (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + qq17) + qq26
                                             have qq51 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq50 _ qq49
                                             let qq52 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq3
                                             let qq53 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974400 1 + qq52
                                             let qq54 := qq53 + qq11
                                             have qq55 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 300 (qq54 + qq50) (qq29 + qq50) qq3 qq51
                                             have qq56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1733 1733 qq16
                                             have qq57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ qq56
                                             have qq58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq14 _ qq57
                                             have qq59 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq26 _ qq58
                                             have qq60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq54 _ qq59
                                             have qq61 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 300
                                             have qq62 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq55 qq60 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq61)
                                             have qq63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq45 qq62
                                             have qq64 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq39 qq63
                                             have qq65 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 176912802562195907154608458403776293135974400
                                               (log 1)
                                             have qq66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq10 _ qq65
                                             have qq67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq66
                                             have qq68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq53 _ qq67
                                             let qq69 := OAI.NumberTheory.HeckeWeil.Money.scale 35382560512439181430921691680755258627194879999996534 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq16
                                             let qq70 := qq14 + qq69
                                             let qq71 := qq70 + qq26
                                             have qq72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq71 _ qq68
                                             have qq73 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
                                             have qq74 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 176912802562195907154608458403776293135974400 _) qq72 qq73
                                             have qq75 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597440000000000 qq9
                                             have qq76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                               (log 1)) _ qq75
                                             have qq77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq76
                                             have qq78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq53 _ qq77
                                             have qq79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq71 _ qq78
                                             let qq80 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq9
                                             let qq81 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                               (log 1) + qq80
                                             let qq82 := qq53 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq81)
                                             let qq83 := qq82 + qq71
                                             have qq84 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 100000000 qq83
                                               (qq53 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600
                                               (log 1) + qq10)) + qq71) qq9 qq79
                                             have qq85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq82 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq70 _ qq26 qq13
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq14 _ qq69 qq13
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 qq13)))
                                             have qq86 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 1 qq83
                                               (qq82 + (OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 qq13 + qq69 + qq26)) qq13 qq85
                                             have qq87 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq7
                                             have qq88 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ qq87
                                             have qq89 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 qq88
                                             have qq90 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ qq89
                                             have qq91 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq84 qq86 qq90
                                             have qq92 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq74 qq91
                                             have qq93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800 176912802562195907154608458403776293135974400
                                               (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                             have qq94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq25 _ qq93
                                             have qq95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq94
                                             have qq96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ qq95
                                             have qq97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq82 _ qq96
                                             have qq98 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq97 qq85
                                             have qq99 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 qq24
                                             have qq100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                               (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq99
                                             have qq101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq100
                                             have qq102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ qq101
                                             have qq103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq82 _ qq102
                                             have qq113 := fun (qq104 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                               (qq105 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                               have qq107 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) qq104 :); have qq108 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) qq105 :);
                                               have qq111 := (fun (qq106 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have qq109 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq108
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) qq106) :); have qq110 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq107 qq109 :);
                                               (OAI.NumberTheory.HeckeWeil.Money.crash _ qq110 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq111 :)
                                             have qq114 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq113 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                             have qq115 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
                                             have qq116 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
                                             have qq117 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                             have qq118 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
                                             have qq119 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq118 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                             have qq120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq116 qq119
                                             have qq121 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq120 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
                                             have qq122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq115 qq121
                                             have qq123 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ qq122
                                             have qq124 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq123 qq87
                                             have qq125 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq124 (Param.t_big u.base)
                                             have qq126 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) qq125
                                             have qq127 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ qq114 qq126
                                             have qq128 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ qq127
                                             have qq129 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq128
                                             have qq130 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq98 qq103 qq129
                                             have qq131 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1061476815373175442927650750422657758815846400 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000000255211775190703847597530955573826158592000000
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                             have qq132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq81 _ qq131
                                             have qq133 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq53 _ qq132
                                             let qq134 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 qq24
                                             let qq135 := qq70 + (qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                               (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq134))
                                             have qq136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq135 _ qq133
                                             let qq137 := OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq81
                                             let qq138 := qq53 + qq137 + qq135
                                             have qq139 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 10000 qq138
                                               (qq82 + qq135) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq136
                                             have qq140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq135 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 qq53 _ qq137 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _ _ qq52 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 _)))
                                             let qq141 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000353825605124391814309216916807552586271948800 1 + qq52
                                             let qq142 := qq141 + qq137
                                             have qq143 := OAI.NumberTheory.HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999997500000000000000000000000000000000000000000000000000000000025521177519070384759753095557382615859200 6932 qq138
                                               (qq142 + qq135) 1 qq140
                                             have qq144 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq139 qq143 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                             have qq145 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq130 qq144
                                             have qq146 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq92 qq145
                                             have qq147 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq64 qq146
                                             have qq148 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                               (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                             have qq149 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq134 _ qq148
                                             have qq150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq149
                                             have qq151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ qq150
                                             have qq152 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq142 _ qq151
                                             have qq153 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978848762665164999081889907488716894689139097600 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978494937060040607267580690571909342102867148800
                                               (log 1)
                                             have qq154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq80 _ qq153
                                             have qq155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq154
                                             have qq156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq141 _ qq155
                                             have qq157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq70 + (qq22 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq134))) _ qq156
                                             have qq158 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                             have qq168 := fun (qq159 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                               (qq160 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                               have qq162 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21264308 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21264308 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 3068 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30680000 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30690000 30680000 _))) qq159 :); have qq163 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 30690000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 30690000 _)))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 3069 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 21274308 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 21274308 _))) qq160 :);
                                               have qq166 := (fun (qq161 : 1 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have qq164 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq163
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 21274308 10000 _))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 30680000 10000 _)) qq161) :);
                                               have qq165 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq162 qq164 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq165 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq166 :)
                                             have qq169 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq168 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                             have qq170 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ qq158 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) qq114 qq169
                                             have qq171 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq152 qq157 qq170
                                             have qq172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ qq99
                                             have qq173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq22 _ qq172
                                             have qq174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ qq173
                                             let qq175 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                               (log 1) + qq80
                                             let qq176 := qq141 + (OAI.NumberTheory.HeckeWeil.Money.scale 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq175)
                                             have qq177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq176 _ qq174
                                             have qq178 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 (log qq20)
                                             have qq179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq18 _ qq178
                                             let qq180 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + qq25
                                             have qq181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq180 _ qq179
                                             have qq182 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ qq181
                                             have qq183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq176 _ qq182
                                             have qq184 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq23
                                             have qq185 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq20
                                             let qq187 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ qq7)
                                             have qq191 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq23
                                             have qq192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq187) _ qq191
                                             have qq193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20) _ qq192
                                             have qq194 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq187
                                             let qq195 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq23
                                             have qq196 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq194
                                             have qq197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq20) _ qq196
                                             have qq203 := fun (qq186 : qq187 = qq23) (qq188 : qq187 ≤ qq20) => have qq190 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq186 :);
                                               have qq198 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq193 qq197 qq190 :); have qq201 := (fun (qq189 : qq20 < qq23) => have qq199 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq187 qq20 qq197 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20)) qq188)
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq20 qq23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq20)) qq193 qq189) :);
                                               have qq200 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq198 qq199 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq200 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq201 :)
                                             have qq204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm qq7 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                             have qq205 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
                                             have qq206 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ qq204 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ qq205)
                                             have qq207 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ qq7 qq205
                                             have qq208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq19
                                             have qq209 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
                                             have qq210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq209 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ qq7 qq7 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) qq87))
                                             have qq211 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ qq208 qq210
                                             have qq212 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq211 (Param.r_eq u.base)
                                             have qq213 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq212
                                             have qq214 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq207 qq213
                                             have qq215 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq203 qq206 qq214
                                             have qq216 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq184 _ _ _ qq185 qq127 qq215
                                             have qq217 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq177 qq183 qq216
                                             have qq218 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1061476815373175442927650750422657758815846400 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                             have qq219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq175 _ qq218
                                             have qq220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq141 _ qq219
                                             let qq221 := qq22 + qq180
                                             let qq222 := qq70 + qq221
                                             have qq223 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq222 _ qq220
                                             let qq224 := qq141 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq175)
                                             have qq225 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 6 (qq224 + qq222) (qq176 + qq222) (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq223
                                             have qq226 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq225 qq183
                                             have qq227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq70 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq22 _ qq180 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq18 _ qq21 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                             have qq228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq224 _ qq227
                                             have qq229 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq3
                                             let qq231 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * qq20
                                             have qq233 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 qq20
                                             have qq238 := fun (qq230 : 0 < qq231) => have qq236 := (fun (qq232 : qq20 ≤ 0) => have qq234 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np qq233 qq232 :);
                                               (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ qq234 qq230 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq236 :)
                                             let qq240 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq231
                                             let qq241 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq20
                                             let qq246 := OAI.NumberTheory.HeckeWeil.Money.scale 0 qq20
                                             let qq247 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq187
                                             let qq248 := OAI.NumberTheory.HeckeWeil.Money.scale 100 qq23 + qq247
                                             let qq249 := qq246 + qq240 + qq248
                                             have qq250 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 qq249 (qq241 + qq240 + qq248) qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq20
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ qq241 qq240 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20)))
                                             let qq251 := qq246 + OAI.NumberTheory.HeckeWeil.Money.scale 2 qq231
                                             have qq252 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 qq249 (qq251 + qq248) qq231 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq248 qq231
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq240 _ qq246 qq231 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq231)))
                                             have qq256 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq23
                                             have qq257 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq247 _ qq256
                                             have qq258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq257
                                             have qq259 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 qq187
                                             have qq260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq259
                                             have qq261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq251 _ qq260
                                             have qq271 := fun (qq239 : qq240 = qq241) (qq242 : qq187 = qq23) (qq243 : qq187 ≤ qq20) (qq244 : 0 < qq23) => have qq253 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq239 :);
                                               have qq254 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq250 qq252 qq253 :); have qq255 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq242 :);
                                               have qq262 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq258 qq261 qq255 :); have qq263 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq254 qq262 :);
                                               have qq264 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq261 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq251 _ _ qq20
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq246 qq241 _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20))) qq243 :); have qq269 := (fun (qq245 : qq231 ≤ 0) =>
                                               have qq265 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ qq248 qq231 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq240 _ qq241 qq231
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq231))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) qq245 :); have qq266 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ qq23 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ qq248 _ qq23 qq257) qq244) qq265 :);
                                               have qq267 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq264 qq266 :); have qq268 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq263 qq267 :);
                                               (OAI.NumberTheory.HeckeWeil.Money.crash _ qq268 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq269 :)
                                             have qq272 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 qq20
                                             have qq273 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq271 qq272 qq206 qq214 qq127
                                             have qq274 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq238 qq273
                                             let qq276 := log (qq19 ^ 100)
                                             let qq282 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq3
                                             let qq283 := qq282 + qq246
                                             let qq284 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq23
                                             let qq285 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq276
                                             let qq286 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq187
                                             let qq287 := qq285 + qq286
                                             let qq288 := qq284 + qq287
                                             let qq289 := qq282 + qq241
                                             let qq290 := qq289 + qq288
                                             have qq291 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq283 + qq288) qq290 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ qq20
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq246 qq241 _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20)))
                                             have qq292 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq276
                                             have qq293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq286 _ qq292
                                             have qq294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq284 _ qq293
                                             have qq295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq283 _ qq294
                                             have qq298 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 qq187
                                             let qq299 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq276
                                             have qq300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq299 _ qq298
                                             have qq301 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq300
                                             have qq302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq283 _ qq301
                                             have qq308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq293
                                             let qq309 := OAI.NumberTheory.HeckeWeil.Money.scale 36 qq20
                                             let qq310 := qq282 + qq309
                                             have qq311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq310 _ qq308
                                             have qq312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq309 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq3)
                                             let qq313 := qq195 + qq287
                                             have qq314 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq313 _ qq312
                                             let qq316 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq3 + qq309
                                             have qq317 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (qq316 + qq313)
                                             have qq318 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq23
                                             have qq319 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq287 _ qq318
                                             have qq320 := OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq313 qq288 qq316 qq23 qq319
                                             have qq322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq288 _ qq312
                                             have qq323 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 qq20
                                             have qq324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq282 _ qq323
                                             have qq325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq288 _ qq324
                                             have qq326 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (qq310 + qq288) qq290 qq20 qq325
                                             have qq333 := fun (qq275 : qq276 = qq241) (qq277 : qq187 = qq23) (qq278 : qq187 ≤ qq20) (qq279 : qq276 ≤ qq3) (qq280 : 0 < qq23) =>
                                               have qq296 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq275 :); have qq297 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq291 qq295 qq296 :);
                                               have qq303 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq277 :); have qq304 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ qq283 qq23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq195 qq284 _ qq23
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq23))) qq302 qq303 :); have qq305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq302
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 qq283 _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 qq246 _ qq282 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 qq20))) qq278 :);
                                               have qq306 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq304 qq305 :); have qq307 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq297 qq306 :);
                                               have qq315 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq311 qq314 qq279 :); have qq321 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq317 qq320 qq280 :);
                                               have qq331 := (fun (qq281 : qq3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 qq20) => have qq327 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq322 qq326 qq281 :);
                                               have qq328 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq321 qq327 :); have qq329 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq315 qq328 :);
                                               have qq330 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq307 qq329 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq330 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq331 :)
                                             have qq334 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog qq19 100
                                             have qq335 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq207 qq213
                                             have qq336 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 qq335
                                             have qq337 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
                                             have qq338 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) qq19 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ qq337 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ qq19 qq19 _ _ qq208 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat qq19 99))
                                             have qq339 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
                                             have qq340 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq338 qq339
                                             have qq341 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq340 (@And.left _ _ (@ParamV.P_bounds u))
                                             have qq342 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ qq336 qq341
                                             have qq343 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq333 qq334 qq206 qq214 qq342 qq127
                                             have qq344 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 qq20) _
                                               (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq20 _ qq185 6) _ _ _ qq229 qq274 qq343
                                             have qq345 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq226 qq228 qq344
                                             have qq346 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq217 qq345
                                             have qq347 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq171 qq346
                                             let qq348 := OAI.NumberTheory.HeckeWeil.Money.scale 353825605124391814309216916807552586271948800 (log qq3) + qq21 + qq180
                                             have qq349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq348 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17691280256219590715460845840377629313597439999998267 _ qq69 qq14 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17691280256219590715460845840377629313597439999998267 _ _ _ _ qq40))
                                             have qq350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq224 _ qq349
                                             have qq351 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17691280256219590715460845840377629313597439999998267 qq9
                                             have qq352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                               (log 1)) _ qq351
                                             have qq353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq352
                                             have qq354 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq141 _ qq353
                                             let qq355 := qq14 + (OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 (log (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 3466 qq16)
                                             let qq356 := qq355 + qq348
                                             have qq357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq356 _ qq354
                                             have qq358 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq8
                                             let qq360 : ℝ := Nat.cast u.Y
                                             have qq363 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq360
                                             let qq364 := OAI.NumberTheory.HeckeWeil.Money.scale 1 qq8
                                             have qq365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq364 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _ qq363
                                             have qq366 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
                                               (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq8)
                                             have qq367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 qq360) _ qq366
                                             have qq375 := fun (qq359 : qq360 ≤ qq8) (qq361 : rexp
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) ≤ qq360) =>
                                               have qq368 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq365 qq367 qq359 :); have qq370 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq364 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq365 qq361 :);
                                               have qq373 := (fun (qq362 : qq8 < rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) =>
                                               have qq369 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq367 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ qq364 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) qq362 :); have qq371 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq369 qq370 :);
                                               have qq372 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq368 qq371 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq372 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq373 :)
                                             have qq376 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq360
                                             have qq377 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
                                             have qq378 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (Nat.cast 1) (10 ^ 8)
                                             have qq379 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
                                             have qq380 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
                                             have qq381 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
                                             have qq382 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq380 qq381
                                             have qq383 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
                                             have qq384 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
                                             have qq385 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq383 qq384
                                             have qq386 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq382 qq385
                                             have qq387 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq379 qq386
                                             have qq388 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ qq387
                                             have qq389 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
                                             have qq390 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq388 qq389
                                             have qq391 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ qq116 qq390
                                             have qq392 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
                                             have qq393 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq391 qq392
                                             have qq394 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq378 qq393
                                             have qq395 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq377 qq394
                                             have qq396 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq87 qq395
                                             have qq397 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ qq376 qq396
                                             have qq398 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq397 (ParamV.y_small u)
                                             have qq399 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq375 qq398 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ qq360 _ qq360 qq123 qq376) (@ParamV.y_big u))
                                             have qq400 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ qq358 (@exp_pos _) qq399
                                             have qq401 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq350 qq357 qq400
                                             have qq402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq355 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq22 _ qq180 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 qq18 _ qq21 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                             let qq403 := OAI.NumberTheory.HeckeWeil.Money.scale 17691280256219590715460845840377629313597439999998267 qq9
                                             let qq404 := OAI.NumberTheory.HeckeWeil.Money.scale 510423550381407695195061911147652317183999999999949999999999999999999999999999999999999999999999999999999957343699725205606349470598060626236792006246400
                                               (log 1) + qq403
                                             let qq405 := OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq404
                                             let qq406 := OAI.NumberTheory.HeckeWeil.Money.scale 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 1 + qq52 + qq405
                                             have qq407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq406 _ qq402
                                             have qq408 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq356 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ qq141 qq405 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 176912802562195907154608458403776293135974400 _ _ qq52 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 176912802562195907154608458403776293135974399999982670000000000000000000000000000000000000000000000000000000176912802562195907154608458403776293135974400 176912802562195907154608458403776293135974400 _)))
                                             have qq409 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq407 qq408
                                             have qq410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq356 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 22644838727961076115789882675683365521404723200 _ qq405 qq141 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 22644838727961076115789882675683365521404723200 _ _ qq404 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 22644838727961076115789882675683365521404723200 _)))
                                             let qq411 := qq141 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq404) + qq356
                                             have qq412 := OAI.NumberTheory.HeckeWeil.Money.payScale 176912802562195907154608458403776293135974400 128 qq411 (qq141 + qq405 + qq356) (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq410
                                             have qq413 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ qq412
                                             have qq414 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq409 qq413
                                             let qq415 := qq355 + qq221
                                             have qq416 := OAI.NumberTheory.HeckeWeil.Money.payScale 519900 340282366920938463463374607431768211456 (qq406 + qq415) qq411 (log qq3 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) qq414
                                             let qq423 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq187
                                             let qq424 := qq285 + qq423
                                             let qq425 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq23 + qq424
                                             let qq426 := qq289 + qq425
                                             have qq427 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (qq283 + qq425) qq426 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 qq283 qq289 _ qq20
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 qq246 qq241 qq282 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 qq20)))
                                             have qq430 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 qq187
                                             have qq431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq299 _ qq430
                                             have qq432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq195 _ qq431
                                             have qq433 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq283 _ qq432
                                             have qq439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq423 _ qq292
                                             have qq440 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq424 (qq299 + qq423) qq195 qq276 qq439
                                             let qq441 := OAI.NumberTheory.HeckeWeil.Money.scale 68 qq20
                                             let qq442 := qq282 + qq441
                                             have qq443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq442 _ qq440
                                             have qq444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq441 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq3)
                                             let qq445 := qq195 + qq424
                                             have qq446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq445 _ qq444
                                             let qq448 := OAI.NumberTheory.HeckeWeil.Money.scale 2 qq3 + qq441
                                             have qq449 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (qq448 + qq445)
                                             have qq450 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq23
                                             have qq451 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq424 _ qq450
                                             have qq452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq448 _ qq451
                                             have qq454 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq425 _ qq444
                                             have qq455 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 qq20
                                             have qq456 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq282 _ qq455
                                             have qq457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq425 _ qq456
                                             have qq458 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (qq442 + qq425) qq426 qq20 qq457
                                             have qq465 := fun (qq417 : qq276 = qq241) (qq418 : qq187 = qq23) (qq419 : qq187 ≤ qq20) (qq420 : qq276 ≤ qq3) (qq421 : 0 < qq23) =>
                                               have qq428 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq417 :); have qq429 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq427
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq425 _ qq283 qq276 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 qq424 _ _ qq276
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq285 qq299 qq423 qq276 qq292))) qq428 :); have qq434 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq418 :);
                                               have qq435 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ qq283 qq23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq195 _ _ qq23
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq23))) qq433 qq434 :); have qq436 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq433
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 qq283 _ _ qq20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 qq246 _ qq282 qq20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 qq20))) qq419 :);
                                               have qq437 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq435 qq436 :); have qq438 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq429 qq437 :);
                                               have qq447 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq443 qq446 qq420 :); have qq453 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq449 qq452 qq421 :);
                                               have qq463 := (fun (qq422 : qq3 < OAI.NumberTheory.HeckeWeil.Money.scale 32 qq20) => have qq459 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq454 qq458 qq422 :);
                                               have qq460 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq453 qq459 :); have qq461 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq447 qq460 :);
                                               have qq462 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq438 qq461 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq462 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq463 :)
                                             have qq466 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq465 qq334 qq206 qq214 qq342 qq127
                                             have qq467 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 qq20) _
                                               (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ qq20 _ qq185 5) _ _ _ qq229 qq274 qq466
                                             have qq468 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ qq229 128 qq467
                                             have qq469 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq416 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 qq406 _ qq415 qq3
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 519900 _ qq31 qq405 qq3 (@OAI.NumberTheory.HeckeWeil.Money.payRight 519900 qq52 qq5 _ qq3 qq47))) qq468
                                             have qq470 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq401 qq469
                                             have qq471 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log 1)
                                             have qq472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq403 _ qq471
                                             have qq473 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq472
                                             have qq474 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq31 _ qq473
                                             have qq475 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq415 _ qq474
                                             have qq476 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 22644838727961076115789882675683365521404723200 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
                                             let qq477 := OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log 1) + qq403
                                             have qq478 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq477 _ qq476
                                             have qq479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq31 _ qq478
                                             have qq480 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq415 _ qq479
                                             let qq481 := qq31 + (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq477)
                                             have qq482 := OAI.NumberTheory.HeckeWeil.Money.payScale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 1
                                               (qq31 + (OAI.NumberTheory.HeckeWeil.Money.scale 22644838727961076115789882675683365521404723200 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + qq477) + qq415) (qq481 + qq415) (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) qq480
                                             have qq483 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq355 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 qq180 _ qq22 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _ _ qq25 _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200 _)))
                                             have qq484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq481 _ qq483
                                             have qq485 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ qq482 qq484
                                             have qq486 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ qq158 1
                                             have qq492 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13385692 5000 1
                                             have qq493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 19320000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq492
                                             have qq499 := fun (qq487 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
                                               (qq488 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
                                               have qq490 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13390692 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13390692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19320000 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 19320000 _))) qq487 :); have qq491 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 19310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19330000 19310000 _)))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payScale 1931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 13385692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 13385692 _))) qq488 :);
                                               have qq497 := (fun (qq489 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
                                               have qq494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 5000 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 19320000 10000 _))) qq493 qq489 :); have qq495 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq491 qq494 :);
                                               have qq496 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq490 qq495 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq496 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq497 :)
                                             have qq500 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq499 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
                                             have qq501 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log
                                               (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq486 OAI.NumberTheory.HeckeWeil.Money.DB.onePos qq500
                                             have qq502 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ qq475 qq485 qq501
                                             have qq503 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq481 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ qq355 qq26 qq16
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 _ _ qq14 qq16 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 qq17 _ _ qq16 qq56)))
                                             have qq504 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17691280256219590715460845840377629313597439999998267 1733 qq9
                                             have qq505 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999974999999999999999999999999999999999999999999999999999999978671849862602803174735299030313118396003123200
                                               (log 1)) _ qq504
                                             have qq506 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 255211775190703847597530955573826158591999999999975000000000000000000000000000000000000000000000000000000001316688590563879290525181705996483917407846400
                                               (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ qq505
                                             have qq507 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq31 _ qq506
                                             have qq508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ qq27 _ qq507
                                             have qq509 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right qq15
                                             have qq510 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq336 qq341
                                             have qq511 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 300 qq510
                                             let qq513 : ℝ := Nat.cast (ell u)
                                             have qq518 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 qq15
                                             have qq519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ qq364 _ qq518
                                             have qq520 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (qq364 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq15) (qq364 + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq15)
                                               (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq360 + OAI.NumberTheory.HeckeWeil.Money.scale 1 qq513) qq15 qq519
                                             have qq521 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq513
                                             have qq522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 qq360) _ qq521
                                             have qq523 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (qq364 + OAI.NumberTheory.HeckeWeil.Money.scale 0 qq15) _ qq522
                                             have qq530 := fun (qq512 : qq513 = qq15) (qq514 : qq360 ≤ qq8) (qq515 : qq513 < qq360) => have qq517 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ qq512 :);
                                               have qq524 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq520 qq523 qq517 :); have qq525 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ qq524
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ qq360 qq8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq360 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq360 qq363))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq364 _ _ qq8 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq8))) qq514) :);
                                               have qq528 := (fun (qq516 : qq8 < qq15) => have qq526 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq8 qq15
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 qq364 _ _ qq8 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 qq8)))
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq15 qq519) qq516) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ qq513 qq360 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq513
                                               (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ qq513 qq521)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq360
                                               (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ qq360 qq363)) qq515) :); have qq527 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq525 qq526 :);
                                               (OAI.NumberTheory.HeckeWeil.Money.crash _ qq527 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ qq528 :)
                                             have qq531 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr qq513
                                             have qq532 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 300
                                             have qq533 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 299
                                             have qq534 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ qq339 qq533
                                             have qq535 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 299
                                             have qq536 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq534 qq535
                                             have qq537 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ qq532 qq536
                                             have qq538 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ qq531 qq537
                                             have qq539 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ qq538 (ell_eq u)
                                             have qq540 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ qq376 qq531
                                             have qq550 := fun (qq1 : ¬u.Y ≤ ell u) => have qq541 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ qq540 qq1 :); have qq542 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ qq541 :);
                                               have qq543 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ qq530 qq539 qq398 qq542 :); have qq544 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ qq509 _ _ _ qq358 qq511 qq543 :);
                                               have qq545 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ qq503 qq508 qq544 :); have qq546 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ qq502 qq545 :);
                                               have qq547 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ qq470 qq546 :); have qq548 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq347 qq547 :);
                                               have qq549 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ qq147 qq548 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ qq549 :)
                                             exact Classical.byContradiction qq550)))
  have ta (e) (i) : X.Target 1 (ell u) X.act K e (a e i) :=
    ⟨by simpa using am e i, ac e i, ab e i⟩
  have tb (e) (i) : X.Target 1 (ell u) X.act K e (b e i) :=
    ⟨bm e i, fun _ h => bc e i _ (h.mono le_sup_left), bb e i⟩
  -- Global tuple with the resulting properties.
  obtain ⟨f, hf, fa, fa', fb⟩ :=
    global_tuple defn size hp' hq (start_cost budget) hR span pq ta tb
  have s (e) (h : IsRep K e) : Mark.Success X e (K ⊔ padQ e) m (ell u) (z e) f :=
    ha e f (fun i => by simpa using (hf i).mem) (fa e h)
      (fun i j x => fa' e h i x j)
  obtain ⟨v, hv, -⟩ := exists_rep K (Classical.ofNonempty : Pad q)
  obtain ⟨x, hx, deg⟩ := maj v f (fun i => (hf i).mem) (fb v hv)
  -- Harvest arithmetic and sampling estimates.
  obtain ⟨w, hw, -⟩ := exists_rep K (Classical.ofNonempty : Pad p)
  have rep := to_report d hFK bound hR span hf (s w hw).transverse
  have majx := majority_of_degree hFK hd rep hx hc deg
  have ht := majx.height rep hx lo hi hR
  have nf := (rep.smooth hx).numberField_field K
  have le := (X.auto d).le_field K x
  exact ⟨_, nf, x, le,
    (X.auto_defined_of_le d (hFK.trans le)).mp ((rep.smooth hx).defined_field _),
    root_budget hFK hd he hs budget rep hx lo hi hR hR' ht (unram hFK budget.unram rep s hx),
    ht, majx.often hFK hz rep s hx hr hb⟩

end SAV.Approx
