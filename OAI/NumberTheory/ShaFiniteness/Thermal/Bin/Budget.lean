-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Probe

/-!
## The multiscale budget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped BigOperators

/-- We telescope along this many dyadic scales to reach below 1/N. -/
def steps (p : Param) : ℕ := ⌈p.P ^ 110⌉₊

abbrev Scales (p : Param) := Fin (steps p + 1)

def scale (n : ℕ) : ℝ := (1/2)^n

lemma scale_pos (n : ℕ) : 0 < scale n := pow_pos (by norm_num) _

lemma scale_anti : Antitone scale :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma scale_zero : scale 0 = 1 := pow_zero _

lemma scale_succ (n : ℕ) : 2 * scale (n+1) = scale n := by
  rw [scale, pow_succ, scale]; ring

lemma scale_le (n : ℕ) : scale n ≤ 1 := (scale_anti n.zero_le).trans_eq scale_zero

namespace Lab
universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  (X Y P : Lab p ι L)

/-- The budget inequality: average normalized thermal increment
and auxiliary guessing budget. -/
def Pays (t : ℝ) (I : Seg L) : Prop :=
  (𝔼 n : Scales p,
    ((X.kick (t * scale n) P).game.value I - X.game.value I) / (t * scale n)^2)
    + Y.game.value I / N ι ^ θ p <
  (1/2 + 3*δ p) * X.game.value I

variable {X Y P} {t : ℝ} {I : Seg L}

lemma Pays.move (h : X.Pays Y P t I) (r : ℝ) {c : ℝ} (hc : 0 < c) :
    (X.move r c).Pays (Y.move r c) P t I := by
  unfold Pays at *
  have hv (Z : Lab p ι L) := (Z.rebase r hc).value I
  simp_rw [move_kick, hv, ← mul_sub, mul_div_assoc, ← Finset.mul_expect, ← mul_add]
  exact (mul_lt_mul_of_pos_left h hc).trans_eq (mul_left_comm ..)

variable [Nonempty ι]

lemma Pays.pos (h : X.Pays Y P t I) : 0 < X.game.value I := by
  by_contra! hn
  unfold Pays at h
  simp only [le_antisymm hn (X.game.value_nn _), sub_zero, mul_zero] at h
  exact h.not_ge (add_nonneg
    (avg_nn fun _ => div_nonneg (Game.value_nn ..) (sq_nonneg _))
    (div_nonneg (Game.value_nn ..) (rpow_nonneg (N_pos _).le _)))

lemma Pays.split (h : X.Pays Y P t I) {z x} (ho : X.game.Opt I z x) :
    X.Pays Y P t (I.left ho.mem) ∨ X.Pays Y P t (I.right ho.mem) := by
  unfold Pays at *
  by_contra! hn
  have b := add_le_add hn.1 hn.2
  rw [← mul_add, ho.value_split, add_add_add_comm, ← Finset.expect_add_distrib, ← add_div] at b
  refine h.not_ge (b.trans (add_le_add (avg_le fun n => ?_) ?_))
  · rw [← add_div, sub_add_sub_comm, ho.value_split]
    exact div_le_div_of_nonneg_right (sub_le_sub_right
      ((kick X _ P).game.budget.split _ ho.mem) _) (sq_nonneg _)
  · exact div_le_div_of_nonneg_right (Y.game.budget.split _ ho.mem) (rpow_nonneg (N_pos _).le _)

end Lab

lemma small_exp {p : Param} {s : ℝ} (hs : 0 < s) (hs' : s ≤ δ p) :
    exp ((1/2 + δ p) * s^2) ≤ 1 + (1/2 + 2*δ p) * s^2 := by
  have := δ_pos p
  have h : (1/2 + δ p) * s^2 < 1 := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q3 := (1 / 2 + δ p) * s ^ 2
                                        let q4 : ℝ := Nat.cast p.t
                                        let q5 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q4
                                        let q6 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q5
                                        let q7 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) + q6
                                        let q8 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7
                                        let q9 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 (log s)
                                        let q10 : ℝ := Nat.cast (Param.r p)
                                        let q11 := q10 ^ 100
                                        let q12 := log q11
                                        let q13 := HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q12
                                        let q14 := log q10
                                        let q15 := q13 + HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q14
                                        let q16 := q9 + q15
                                        let q17 := log (s ^ 2)
                                        have q18 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17
                                        have q19 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 (log 1)) _ q18
                                        have q20 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeft _ _ _ q16 _ q19)
                                        let q21 := q11 ^ 1000
                                        let q22 := log q21
                                        let q23 := HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q22
                                        let q24 := q21⁻¹
                                        let q25 := log q24
                                        let q26 := HeckeWeil.Money.NormLemma.qp 0 1 + q24
                                        let q27 := s ^ 2 * q26
                                        let q28 := log q27
                                        let q29 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
                                        let q30 := log q26
                                        let q31 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30
                                        let q32 := q29 + q31
                                        let q33 := q23 + HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q25 + q32
                                        let q34 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q4)
                                        let q35 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q34
                                        let q36 := q35 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q37 := log q5
                                        let q38 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q37
                                        let q39 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q4)
                                        let q40 := q39 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        let q41 := q38 + q40
                                        let q42 := q36 + q41
                                        let q43 := q33 + q42
                                        let q44 := HeckeWeil.Money.scale 0 q17
                                        let q45 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 (log 1) + q44
                                        have q46 := HeckeWeil.Money.payRight _ _ _ q45 _
                                          (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q9 _ q15 _
                                          (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _))
                                        have q47 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q46)
                                        let q48 := HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040 (log s)
                                        let q49 := q8 + (q45 + (q48 + q15)) + q43
                                        have q50 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2
                                          (q8 + (q45 + q16) + q43) q49 (log s) q47
                                        have q51 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog s 2)
                                        have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q20) q50 q51
                                        have q53 := HeckeWeil.Money.payRight _ _ _ q45 _
                                          (@HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 _ q15 q48 q14
                                          (@HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 _ _ q13 q14
                                          (@HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q14)))
                                        have q54 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q53)
                                        let q55 := HeckeWeil.Money.scale 0 q14
                                        let q56 := q13 + q55
                                        let q57 := q48 + q56
                                        let q58 := q45 + q57
                                        let q59 := q8 + q58
                                        have q60 := HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 100
                                          (q59 + q43) q49 q14 q54
                                        have q61 := HeckeWeil.Money.payRight _ _ _ q45 _
                                          (@HeckeWeil.Money.payRight 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q56 _ q48 q12
                                          (@HeckeWeil.Money.payLeft 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q13 _ q55 q12
                                          (@HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q12)))
                                        have q62 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q61)
                                        have q63 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q10 100)
                                        have q64 := HeckeWeil.Money.stepLL _ _ _ q52 (HeckeWeil.Money.payLe _ _ _ _ _ _ q60 q62 q63)
                                        have q65 := HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q22
                                        have q66 := HeckeWeil.Money.payLeft _ _ _
                                          (HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q25) _ q65
                                        have q67 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q66)
                                        have q68 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q11 1000)
                                        have q69 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 1000 _ _ q12 q62)
                                          (HeckeWeil.Money.payRight _ _ _ q59 _ q67) q68
                                        have q70 := HeckeWeil.Money.payLeaf 0 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q25
                                        have q71 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999545130948842104718349968627261658161018306560 q22) _ q70
                                        have q72 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q71)
                                        let q73 := HeckeWeil.Money.scale 0 q25
                                        have q74 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q65)
                                        have q75 := HeckeWeil.Money.payRight _ _ _ q59 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q74)
                                        have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q59 _ q72) (HeckeWeil.Money.payNeg _ _ _ _ q75) (@HeckeWeil.Money.weakenEq q25 _ (@log_inv q21))
                                        have q77 := HeckeWeil.Money.stepLL _ _ _ q64 (HeckeWeil.Money.stepLL _ _ _ q69 q76)
                                        have q78 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                        have q79 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q78
                                        have q80 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q79)
                                        let q81 := q23 + q73
                                        let q82 := q81 + q32
                                        let q83 := q82 + q42
                                        let q84 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7
                                        let q85 := q84 + q58
                                        let q86 := q85 + q83
                                        have q87 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q86 (q59 + q83) 1
                                          (HeckeWeil.Money.payLeft _ _ _ q83 _ q80)
                                        have q88 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                        have q89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q88
                                        have q90 := HeckeWeil.Money.payLeft _ _ _ q58 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q89)
                                        have q91 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q86
                                          (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7 + q58 + q83)
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q83 _ q90)
                                        have q92 := HeckeWeil.Money.payLe _ _ _ _ _ _ q87 q91 (@HeckeWeil.Money.flipEq _ _
                                          (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                        have q93 := HeckeWeil.Money.payRight _ _ _ q36 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q40 _ q38 _
                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q39 _ (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                        have q94 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payRight _ _ _ q82 _ q93)
                                        have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q90) q94 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                        have q96 := HeckeWeil.Money.payRight _ _ _ q84 _
                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 q45 _ q57 _
                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _ _ q44 _
                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _)))
                                        let q97 := q36 + (q38 + (q39 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                                        have q98 := HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 _)
                                          (HeckeWeil.Money.payLeft _ _ _ (q82 + q97) _ q96) (HeckeWeil.Money.flipEq _ _ log_one)
                                        have q99 := HeckeWeil.Money.payLeft _ _ _ q97 _
                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q32 q81 q28
                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q29 q31 q28
                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28)))
                                        have q100 := HeckeWeil.Money.payRight _ _ _
                                          (q84 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016
                                          (log 1) + q44 + q57)) _ q99
                                        let q101 := HeckeWeil.Money.scale 0 q28
                                        have q102 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log 1)) _ q18
                                        have q103 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q102)
                                        have q104 := HeckeWeil.Money.payLeft _ _ _ (q81 + (q101 + q31) + q97) _ q103
                                        have q105 := HeckeWeil.Money.payLeft _ _ _ q97 _
                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q81 q30
                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31 _ q101 q30
                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30)))
                                        let q106 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17
                                        let q107 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999849556401631116212164353598809911228960342016 (log 1) + q106 + q57
                                        have q108 := HeckeWeil.Money.payRight _ _ _ (q84 + q107) _ q105
                                        have q109 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                        have q110 := HeckeWeil.Money.NormLemma.tr _ _ _ q109 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                        have q111 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q110
                                        have q112 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                        have q113 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q111 q112)
                                        have q114 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000 :)
                                        have q115 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                        have q116 := HeckeWeil.Money.NormLemma.tr _ _ _ q115 (HeckeWeil.Money.NormLemma.rpnat q10 99)
                                        have q117 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q10 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q116
                                        have q118 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q117 (HeckeWeil.Money.NormLemma.qp_nat 999)
                                        have q119 := HeckeWeil.Money.NormLemma.tr _ _ _ q118 (HeckeWeil.Money.NormLemma.rpnat q11 999)
                                        have q120 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1000))) :) _ (HeckeWeil.Money.Translate.rpowN
                                          (Param.P p) 1000) q119
                                        have q121 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q120)
                                        have q122 := HeckeWeil.Money.NormLemma.tr _ _ _ q121 (HeckeWeil.Money.NormLemma.ti1' q24)
                                        have q123 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q113 (HeckeWeil.Money.NormLemma.tr _ _ _ q114 q122)
                                        have q124 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                        have q125 := HeckeWeil.Money.NormLemma.tr _ _ _ q124 (HeckeWeil.Money.NormLemma.rpnat s 1)
                                        have q126 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN s 2) q125
                                        have q127 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q123 q126
                                        have q128 := HeckeWeil.Money.NormLemma.tr _ _ _ q127 (HeckeWeil.Money.NormLemma.ticomm q26 (s ^ 2 :))
                                        have q129 := HeckeWeil.Money.Translate.r_lt q3 _ _ _ q128 (HeckeWeil.Money.NormLemma.rr 1)
                                        have q134 := HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q5
                                        have q135 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q134
                                        have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q135
                                        let q137 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q30
                                        let q138 := q81 + (q101 + q137)
                                        have q139 := HeckeWeil.Money.payLeft _ _ _ (q138 + q97) _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q136)
                                        have q140 := HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q34
                                        have q141 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q140
                                        have q142 := HeckeWeil.Money.payLeft _ _ _ (q38 + (q39 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q141
                                        let q143 := HeckeWeil.Money.scale 0 q5
                                        let q144 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                          (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143) + q107
                                        have q145 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q142)
                                        have q146 := HeckeWeil.Money.NormLemma.ticomm q4 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q147 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                        have q148 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q146 q147)
                                        have q151 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q152 := HeckeWeil.Money.scale 5104235503814076951950619111476523171839999999999999999999999999999999999999999999999999999999999954513094884210471834996862726165816101830656000000 q34
                                        have q153 := HeckeWeil.Money.payLeft _ _ _ (q38 + (HeckeWeil.Money.scale 0 (log q4) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ (HeckeWeil.Money.payRight _ _ _ q152 _ q151)
                                        have q154 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q153)
                                        have q155 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log q4)
                                        have q156 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q155
                                        have q157 := HeckeWeil.Money.payRight _ _ _ (q152 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                          (HeckeWeil.Money.payRight _ _ _ q38 _ q156)
                                        have q158 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q138 _ q157)
                                        let q159 := q152 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                        have q160 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q37
                                        have q161 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log q4) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q160
                                        have q162 := HeckeWeil.Money.payRight _ _ _ q138 _ (HeckeWeil.Money.payRight _ _ _ q159 _ q161)
                                        have q171 := fun (q163 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q164 : HeckeWeil.Money.scale 10000 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q166 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                          (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                          (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q163 :); have q167 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
                                          (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q164 :);
                                          have q170 := (fun (q165 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q168 := (HeckeWeil.Money.stepTL _ _ _ q167 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _
                                          (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q165) :); (HeckeWeil.Money.crash _
                                          (HeckeWeil.Money.stepTT _ _ _ q166 q168) :) :); (HeckeWeil.Money.refuteLe _ _ q170 :)
                                        have q172 := HeckeWeil.Money.protectCut _ q171 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                        have q173 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                        have q174 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                        have q175 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q174
                                        have q176 := HeckeWeil.Money.NormLemma.tr _ _ _ q175 (@HeckeWeil.Money.NormLemma.ti1' _)
                                        have q177 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q176
                                        have q178 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q177) (HeckeWeil.Money.NormLemma.rr q4)
                                        have q179 := HeckeWeil.Money.Translate.yes _ _ q178 (Param.t_big p)
                                        have q180 := HeckeWeil.Money.DB.mulPP _ _ q172 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q179)
                                        have q181 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q180)
                                        have q182 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q154 q158) (HeckeWeil.Money.payRight _ _ _ q144 _ q162) q181
                                        have q183 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q184 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q143 _ q183)
                                        let q185 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q37
                                        let q186 := q159 + (q185 + (HeckeWeil.Money.scale 0 (log q4) + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                                        let q187 := q138 + q186
                                        have q188 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payLeft _ _ _ q107 _ q184)
                                        let q189 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143
                                        let q190 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q189 + q107 + q187
                                        have q191 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q190
                                          (q144 + q187) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q188
                                        have q192 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                        have q193 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q192
                                        have q194 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeft _ _ _ q189 _ q193)
                                        let q195 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q189
                                        have q196 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q190
                                          (q195 + q107 + q187) 1 (HeckeWeil.Money.payLeft _ _ _ q187 _ q194)
                                        have q197 := HeckeWeil.Money.payLt _ _ _ _ _ _ q191 q196 HeckeWeil.Money.LogConst.upper
                                        have q198 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                          (log 1)
                                        have q199 := HeckeWeil.Money.payLeft _ _ _ q57 _ (HeckeWeil.Money.payLeft _ _ _ q106 _ q198)
                                        have q200 := HeckeWeil.Money.payLeft _ _ _ q187 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q199)
                                        have q201 := HeckeWeil.Money.payLeft _ _ _ q186 _
                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q81 q28
                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q101 q29 q137 q28
                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28)))
                                        let q202 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999925367910157432092439358827599634868790624256 (log 1) + q106
                                        let q203 := q195 + (q202 + q57)
                                        have q206 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                        have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log q4)) _ q206
                                        have q208 := HeckeWeil.Money.payRight _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q185 _ q207)
                                        let q209 := q29 + q137
                                        let q210 := q81 + q209
                                        have q211 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q208)
                                        have q212 := HeckeWeil.Money.payRight _ _ _ q210 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q159 _
                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q40 q185 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q39 _ _ q155)))
                                        have q213 := HeckeWeil.Money.payLe _ _ _ _ _ _ q211 (HeckeWeil.Money.payRight _ _ _ q203 _ q212) (@HeckeWeil.Money.DB.logPosLe _ q4 (@exp_pos _) q179)
                                        have q214 := HeckeWeil.Money.payRight _ _ _ q195 _
                                          (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _ q57 q202 _
                                          (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q9 q48 q56 _
                                          (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 _)))
                                        let q215 := q185 + q40
                                        let q216 := q159 + q215
                                        have q217 := HeckeWeil.Money.payLeft _ _ _ (q210 + q216) _ q214
                                        have q218 := HeckeWeil.Money.payLeft _ _ _ q216 _
                                          (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q81 _ q209 q25
                                          (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q73 _ q23 q25
                                          (@HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q25)))
                                        let q219 := q195 + (q202 + (q9 + q56))
                                        have q220 := HeckeWeil.Money.DB.logPosLe _ _ hs (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le s _ s q24 (HeckeWeil.Money.NormLemma.rr s)
                                          (HeckeWeil.Money.NormLemma.tr _ _ _ q114 q122)) hs')
                                        have q221 := HeckeWeil.Money.payLe _ _ _ _ _ _ q217 (HeckeWeil.Money.payRight _ _ _ q219 _ q218) q220
                                        let q224 := q23 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q25
                                        let q225 := q224 + q209
                                        have q226 := HeckeWeil.Money.payRight _ _ _ q225 _
                                          (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 _ q159 q215 q34
                                          (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q35 q152 _ q34 q140))
                                        have q227 := HeckeWeil.Money.payRight _ _ _ q9 _
                                          (@HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q55 _ q13 q14
                                          (@HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000000 q14))
                                        have q228 := HeckeWeil.Money.payRight _ _ _ q195 _ (HeckeWeil.Money.payRight _ _ _ q202 _ q227)
                                        let q229 := q35 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                        let q230 := q229 + q215
                                        let q231 := q225 + q230
                                        have q232 := HeckeWeil.Money.DB.rpPos _ q4 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                        have q233 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q4)
                                        have q234 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q233
                                        have q235 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q234
                                        have q236 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q10) q235
                                        have q237 := HeckeWeil.Money.Translate.yes _ _ q236 (Param.r_eq p)
                                        have q238 := HeckeWeil.Money.DB.logPosLe _ _ q232 (HeckeWeil.Money.flipEq _ _ q237)
                                        have q239 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q219 _ q226) (HeckeWeil.Money.payLeft _ _ _ q231 _ q228) q238
                                        let q240 := q202 + q16
                                        have q241 := HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915327998267 q5
                                        have q242 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
                                        have q243 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q242
                                        have q244 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q243)
                                        have q245 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@HeckeWeil.Money.payZero 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915327998267 _) q244 q180
                                        have q246 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30
                                        have q247 := HeckeWeil.Money.payRight _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q246)
                                        let q248 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915327998267 q5
                                        let q249 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 0 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) + q248) + q240
                                        have q250 := HeckeWeil.Money.payRight _ _ _ q249 _ (HeckeWeil.Money.payLeft _ _ _ q230 _ q247)
                                        have q251 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q252 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q248 _ q251)
                                        let q253 := q224 + q32 + q230
                                        have q254 := HeckeWeil.Money.payLeft _ _ _ q253 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q252)
                                        let q255 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                          (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q248) + q240
                                        have q256 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q249 + q253)
                                          (q255 + q253) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q254
                                        have q257 := HeckeWeil.Money.payLeft _ _ _ q230 _
                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q224 _ q32 q25
                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q23 q25
                                          (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25)))
                                        have q258 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q256 (HeckeWeil.Money.payRight _ _ _ q255 _ q257)
                                        have q264 := fun (q259 : 0 < q27) (q260 : (0 ≤ s ^ 2 :)) => have q263 := (fun (q261 : q26 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q260 q261) q259 :);
                                          (HeckeWeil.Money.refuteLe _ _ q263 :)
                                        let q269 := HeckeWeil.Money.scale 2 q24
                                        have q270 := HeckeWeil.Money.payLeaf 2 2 (HeckeWeil.Money.NormLemma.qp 0 1)
                                        have q271 := HeckeWeil.Money.payLeft _ _ _ (q269 + HeckeWeil.Money.scale 0 q26) _ q270
                                        have q272 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q26) _ (HeckeWeil.Money.payLeaf 2 2 q24)
                                        have q273 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1)) _ q272
                                        have q275 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q24 + HeckeWeil.Money.scale 0 q26)) (HeckeWeil.Money.scale 4
                                          (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q24 + HeckeWeil.Money.scale 0 q26)) (HeckeWeil.Money.NormLemma.qp 0 1) (@HeckeWeil.Money.payLeft 2 _ _ _ _ q270)
                                        have q276 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q24) _ (HeckeWeil.Money.payLeaf 0 1 q26)
                                        have q277 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ q276
                                        let q278 := HeckeWeil.Money.scale 1 q26
                                        have q279 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + (q269 + q278)) (HeckeWeil.Money.scale 2
                                          (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q24 + q278)) q24 (@HeckeWeil.Money.payRight 2 _ _ _ q24 (@HeckeWeil.Money.payLeft 2 q269 _ _ q24 (HeckeWeil.Money.payLeaf 2 2 q24)))
                                        have q280 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (@HeckeWeil.Money.payRight 1 q278 _ q269 q26 (@HeckeWeil.Money.payLeaf 1 1 q26))
                                        have q284 := fun (q266 : q26 = q26) (q267 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) < q26) => have q274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q26
                                          (@HeckeWeil.Money.payRight 2 _ _ q269 q26 (@HeckeWeil.Money.payLeaf 0 2 q26))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q271 q273) (HeckeWeil.Money.weakenEq _ _ q266) :); have q283 := (fun
                                          (q268 : q269 ≤ q26) => have q281 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q275 q277 q267) (HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q280 q268) :); (HeckeWeil.Money.crash _
                                          (HeckeWeil.Money.stepLT _ _ _ q274 q281) :) :); (HeckeWeil.Money.refuteLe _ _ q283 :)
                                        have q290 := fun (q285 : HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1) < q30) (q286 : 0 < q26) => have q289 := (fun
                                          (q287 : q26 ≤ HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q26 q30 (HeckeWeil.Money.Bridge.right q26) _ _ _
                                          (@HeckeWeil.Money.Bridge.dyadic _ _ _ (@HeckeWeil.Money.Bridge.right _) 1) q286 q287) q285 :); (HeckeWeil.Money.refuteLe _ _ q289 :)
                                        let q295 := q17 + q30
                                        let q304 := HeckeWeil.Money.scale 2 q22
                                        let q305 := q304 + HeckeWeil.Money.scale 2 q25
                                        let q306 := HeckeWeil.Money.scale 200000 q14 + q305
                                        let q307 := HeckeWeil.Money.scale 1 q28
                                        let q308 := HeckeWeil.Money.scale 200000 q34
                                        let q309 := HeckeWeil.Money.scale 1 q30 + q308
                                        let q310 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q307 + q309
                                        let q311 := q306 + q310
                                        let q312 := HeckeWeil.Money.scale 200000 q5
                                        let q313 := q312 + HeckeWeil.Money.scale 1 (log 1)
                                        let q314 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q313
                                        let q315 := HeckeWeil.Money.scale 2 (log s) + HeckeWeil.Money.scale 2000 q12
                                        have q316 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payLeaf 0 1 q17)
                                        have q317 := HeckeWeil.Money.payLeft _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q314 _ q316)
                                        have q318 := HeckeWeil.Money.payRight _ _ _ q314 _ (@HeckeWeil.Money.payRight 2 q315 _ q44 _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ (@HeckeWeil.Money.payLeaf 2 2 _)))
                                        let q319 := HeckeWeil.Money.scale 4 (log s) + HeckeWeil.Money.scale 2000 q12
                                        let q320 := q44 + q319
                                        let q321 := q314 + q320
                                        let q322 := q321 + q311
                                        have q323 := HeckeWeil.Money.payScale 1 2 (q314 + (q44 + q315) + q311) q322 (log s) (HeckeWeil.Money.payLeft _ _ _ q311 _ q318)
                                        have q325 := HeckeWeil.Money.payRight _ _ _ q321 _ (@HeckeWeil.Money.payLeft 200000 _ q306 q310 q14 (@HeckeWeil.Money.payLeft 200000 q55 _ q305 q14 (@HeckeWeil.Money.payLeaf 0 200000 q14)))
                                        let q326 := q55 + q305
                                        let q327 := q326 + q310
                                        have q328 := HeckeWeil.Money.payScale 2000 100 (q321 + q327) q322 q14 q325
                                        have q329 := HeckeWeil.Money.payRight _ _ _ q314 _ (@HeckeWeil.Money.payRight 2000 q319 _ q44 q12 (@HeckeWeil.Money.payRight 2000 _ _ _ q12 (@HeckeWeil.Money.payLeaf 2000 2000 q12)))
                                        have q331 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payRight 2 q305 _ q55 q22 (@HeckeWeil.Money.payLeft 2 q304 _ _ q22 (@HeckeWeil.Money.payLeaf 2 2 q22)))
                                        have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q22) _ (HeckeWeil.Money.payLeaf 0 2 q25)
                                        have q335 := HeckeWeil.Money.payLeft _ _ _ q310 _ (HeckeWeil.Money.payRight _ _ _ q55 _ q334)
                                        have q336 := HeckeWeil.Money.payLeft _ _ _ q310 _ (@HeckeWeil.Money.payRight 2 _ _ q55 q22 (@HeckeWeil.Money.payLeft 2 q304 _ q73 q22 (@HeckeWeil.Money.payLeaf 2 2 q22)))
                                        have q337 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q336)
                                        let q339 := q55 + (q304 + q73)
                                        have q340 := HeckeWeil.Money.payLeaf 0 1 (log (HeckeWeil.Money.NormLemma.qp 0 1))
                                        have q341 := HeckeWeil.Money.payLeft _ _ _ q309 _ (HeckeWeil.Money.payLeft _ _ _ q307 _ q340)
                                        have q342 := HeckeWeil.Money.payRight _ _ _ q321 _ (HeckeWeil.Money.payRight _ _ _ q339 _ q341)
                                        have q343 := HeckeWeil.Money.payRight _ _ _ q312 _ (HeckeWeil.Money.payLeaf 1 1 (log 1))
                                        have q344 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q343
                                        let q345 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q307
                                        let q346 := q345 + q309
                                        let q347 := q339 + q346
                                        have q348 := HeckeWeil.Money.payLeft _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q344)
                                        have q349 := HeckeWeil.Money.payLeaf 0 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q350 := HeckeWeil.Money.payLeft _ _ _ (q312 + HeckeWeil.Money.scale 2 (log 1)) _ q349
                                        have q351 := HeckeWeil.Money.payLeft _ _ _ q347 _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q350)
                                        have q352 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q348 (HeckeWeil.Money.payNeg _ _ _ _ q351)
                                        have q354 := HeckeWeil.Money.payRight _ _ _ q339 _ (@HeckeWeil.Money.payLeft 1 _ q345 q309 q28 (@HeckeWeil.Money.payRight 1 q101 q307 _ q28 (@HeckeWeil.Money.payLeaf 0 1 q28)))
                                        let q355 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q312 + HeckeWeil.Money.scale 2 (log 1))
                                        have q356 := HeckeWeil.Money.payRight _ _ _ (q355 + q320) _ q354
                                        let q357 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q101
                                        have q358 := HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payLeft 1 _ _ q308 q30 (@HeckeWeil.Money.payLeaf 1 1 q30))
                                        let q359 := HeckeWeil.Money.scale 1 q17 + q319
                                        have q360 := HeckeWeil.Money.payRight _ _ _ (q355 + q359) _ (HeckeWeil.Money.payRight _ _ _ q339 _ q358)
                                        have q361 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q17 (@HeckeWeil.Money.payRight 1 q320 _ q355 q17 (@HeckeWeil.Money.payLeft 1 q44 _ q319 q17
                                          (HeckeWeil.Money.payLeaf 0 1 q17)))) q360
                                        have q364 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (log 1)) _ (HeckeWeil.Money.payLeaf 0 200000 q5)
                                        have q365 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q364
                                        let q366 := HeckeWeil.Money.scale 2 q30
                                        let q367 := q366 + q308
                                        have q368 := HeckeWeil.Money.payLeft _ _ _ (q339 + (q357 + q367)) _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q365)
                                        have q369 := HeckeWeil.Money.payRight _ _ _ q339 _ (@HeckeWeil.Money.payRight 200000 q367 _ q357 q34 (@HeckeWeil.Money.payRight 200000 q308 _ q366 q34 (@HeckeWeil.Money.payLeaf 200000 200000 q34)))
                                        have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q143 + HeckeWeil.Money.scale 2 (log 1)) + q359) _ q369
                                        let q372 := q366 + HeckeWeil.Money.scale 400000 q34
                                        have q373 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payLeaf 1 1 (log 1))
                                        have q374 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q373
                                        have q375 := HeckeWeil.Money.payLeft _ _ _ (q339 + (q357 + q372)) _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q374)
                                        have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 1 q28)
                                        have q377 := HeckeWeil.Money.payRight _ _ _ q339 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q376)
                                        let q378 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q143 + HeckeWeil.Money.scale 1 (log 1))
                                        have q379 := HeckeWeil.Money.payRight _ _ _ (q378 + q359) _ q377
                                        have q380 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2000 q12) _ (HeckeWeil.Money.payLeaf 2 2 (log s))
                                        have q381 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q17) _ q380
                                        let q382 := q345 + q372
                                        have q383 := HeckeWeil.Money.payLeft _ _ _ (q339 + q382) _ (HeckeWeil.Money.payRight _ _ _ q378 _ q381)
                                        have q384 := HeckeWeil.Money.payLeft _ _ _ q382 _ (@HeckeWeil.Money.payRight 2 _ q305 q55 q25 (@HeckeWeil.Money.payRight 2 q73 _ q304 q25 (HeckeWeil.Money.payLeaf 0 2 q25)))
                                        let q385 := HeckeWeil.Money.scale 1 q17 + q315
                                        let q386 := q378 + q385
                                        have q389 := HeckeWeil.Money.payRight _ _ _ q345 _ (@HeckeWeil.Money.payRight 200000 q308 _ q366 q34 (@HeckeWeil.Money.payLeaf 200000 200000 q34))
                                        have q390 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payRight _ _ _ q326 _ q389)
                                        have q391 := HeckeWeil.Money.payLeft _ _ _ q305 _ (HeckeWeil.Money.payLeaf 0 200000 q14)
                                        have q392 := HeckeWeil.Money.payLeft _ _ _ (q345 + q367) _ q391
                                        have q394 := HeckeWeil.Money.payLeft _ _ _ (q306 + (q345 + q367)) _ (@HeckeWeil.Money.payLeft 200000 q378 _ q385 q5 (@HeckeWeil.Money.payRight 200000 _ q313 _ q5
                                          (@HeckeWeil.Money.payLeft 200000 q143 q312 _ q5 (HeckeWeil.Money.payLeaf 0 200000 q5))))
                                        have q396 := HeckeWeil.Money.payRight _ _ _ q345 _ (@HeckeWeil.Money.payLeft 1 _ q366 q308 q30 (@HeckeWeil.Money.payLeaf 1 1 q30))
                                        let q397 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q313 + q385
                                        have q398 := HeckeWeil.Money.payRight _ _ _ q397 _ (HeckeWeil.Money.payRight _ _ _ q306 _ q396)
                                        let q399 := q306 + q346
                                        let q400 := q314 + q385
                                        have q401 := HeckeWeil.Money.payScale 1 1 (q397 + q399) (q400 + q399) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 1 q397 _ _ _ (@HeckeWeil.Money.payLeft 1 _ q314 q385 _
                                          (@HeckeWeil.Money.payLeft 1 _ _ q313 _ q349)))
                                        have q402 := HeckeWeil.Money.payRight _ _ _ q400 _ (HeckeWeil.Money.payRight _ _ _ q306 _ q341)
                                        have q408 := fun (q291 : 0 < q5) (q292 : q34 ≤ q14) (q293 : q34 = q5) (q294 : q28 = q295) (q296 : log s ≤ q25) (q297 : log 1 ≤ q28) (q298 : log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) (q299 : q25 = -q22) (q300 : q22 = HeckeWeil.Money.scale 1000 q12) (q301 : q12 = HeckeWeil.Money.scale 100 q14) (q302 : q17 = HeckeWeil.Money.scale 2 (log s)) =>
                                          have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q317 q323 (HeckeWeil.Money.weakenEq _ _ q302) :); have q330 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q328 (HeckeWeil.Money.payLeft _ _ _ q327 _ q329)
                                          (HeckeWeil.Money.flipEq _ _ q301) :); have q332 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2 1000 _ _ q12 (HeckeWeil.Money.payLeft _ _ _ q327 _ q329))
                                          (HeckeWeil.Money.payRight _ _ _ q321 _ q331) (HeckeWeil.Money.flipEq _ _ q300) :); have q333 := (HeckeWeil.Money.stepLL _ _ _ q324 (HeckeWeil.Money.stepLL _ _ _ q330 q332) :);
                                          have q338 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q321 _ q335) q337 (@HeckeWeil.Money.weakenEq q25 _ q299) :); have q353 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q352
                                          (@HeckeWeil.Money.weakenEq _ _ q298) :); have q362 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q356 q361 (HeckeWeil.Money.weakenEq _ _ q294) :); have q363 := (HeckeWeil.Money.stepLL _ _ _ q338
                                          (HeckeWeil.Money.stepLL _ _ _ q353 q362) :); have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q370 (HeckeWeil.Money.flipEq _ _ q293) :); have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q383
                                          (HeckeWeil.Money.payRight _ _ _ q386 _ q384) q296 :); have q388 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q375 q379 q297) q387 :);
                                          have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q390 (HeckeWeil.Money.payRight _ _ _ q386 _ q392) q292 :); have q395 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                          (@HeckeWeil.Money.payZero 200000 _) q394 q291 :); have q407 := (fun (q303 : q30 ≤ HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1)) =>
                                          have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q398 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q401 q402) q303 :); have q404 := (HeckeWeil.Money.stepLT _ _ _ q393
                                          (HeckeWeil.Money.stepTL _ _ _ q395 q403) :); have q405 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q371 q388) q404 :); have q406 := (HeckeWeil.Money.stepLT _ _ _
                                          (HeckeWeil.Money.stepLL _ _ _ q333 q363) q405 :); (HeckeWeil.Money.crash _ q406 :) :); (HeckeWeil.Money.refuteLe _ _ q407 :)
                                        let q412 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) + q248
                                        let q413 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q412 + q240
                                        have q414 := HeckeWeil.Money.payRight _ _ _ q413 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q230 q33 q37
                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q41 q215 q229 q37 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q38 q185 q40 q37 q160)))
                                        have q415 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                        have q416 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q415
                                        have q417 := HeckeWeil.Money.payLeft _ _ _ q240 _ (HeckeWeil.Money.payLeft _ _ _ q412 _ q416)
                                        let q418 := q33 + q230
                                        have q419 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q414 (HeckeWeil.Money.payLeft _ _ _ q418 _ q417)
                                        have q420 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744
                                          (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q421 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q248 _ q420)
                                        have q422 := HeckeWeil.Money.payLeft _ _ _ q418 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q421)
                                        let q423 := q255 + q418
                                        have q424 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q423
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q412 + q240 + q418) (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0)) q422
                                        have q425 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q419 (HeckeWeil.Money.payNeg _ _ _ _ q424)
                                        let q426 := q33 + (q229 + q41)
                                        have q427 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q413 + q426) q423 (q37 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))) q425
                                        have q428 := HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915327998267 1733 q5
                                        have q429 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q428
                                        have q430 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q429
                                        have q431 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payLeft _ _ _ q240 _ q430)
                                        have q432 := HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q431 (@HeckeWeil.Money.Bridge.tangent _ q5 q37 (@HeckeWeil.Money.Bridge.right q5) 128 q180)
                                        let q433 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                          (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6)
                                        have q434 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q202 q16 _
                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q106 _
                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 589709341873986357182028194679254310453248 _)))
                                        let q435 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924778200815558106082176799404955614480171008 (log 1) + q106 + q16
                                        have q436 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                          (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q437 := HeckeWeil.Money.payRight _ _ _
                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q436)
                                        have q438 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payLeft _ _ _ q435 _ q437)
                                        let q439 := q8 + q435
                                        have q440 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q433 + q435 + q426) (q439 + q426) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q438
                                        have q441 := HeckeWeil.Money.payRight _ _ _ q439 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q42 q33 _
                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q229 q36 q41 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q35 _ q151)))
                                        have q442 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        let q457 := HeckeWeil.Money.scale 5317200000 q5
                                        let q458 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q457
                                        let q459 := HeckeWeil.Money.scale 6931 1 + q458
                                        have q460 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 35448 (log s)) _ (HeckeWeil.Money.payLeaf 0 17724 q17)
                                        have q461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log 1)) _ q460
                                        let q462 := HeckeWeil.Money.scale 53172000 q12
                                        let q463 := HeckeWeil.Money.scale 53172 q22
                                        let q464 := q462 + (HeckeWeil.Money.scale 5317200000 q14 + q463)
                                        let q465 := HeckeWeil.Money.scale 17724 q28
                                        let q466 := HeckeWeil.Money.scale 5317200000 q34
                                        let q467 := HeckeWeil.Money.scale 17724 q30 + q466
                                        let q468 := HeckeWeil.Money.scale 53172 q25 + q465 + q467
                                        let q469 := q464 + q468
                                        have q470 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payRight _ _ _ q459 _ q461)
                                        have q471 := HeckeWeil.Money.payRight _ _ _ q44 _ (HeckeWeil.Money.payLeaf 35448 35448 (log s))
                                        have q472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log 1)) _ q471
                                        have q473 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payRight _ _ _ q459 _ q472)
                                        let q474 := q44 + HeckeWeil.Money.scale 70896 (log s)
                                        let q475 := q459 + (HeckeWeil.Money.scale 17724 (log 1) + q474)
                                        let q476 := q475 + q469
                                        have q477 := HeckeWeil.Money.payScale 17724 2 (q459 + (HeckeWeil.Money.scale 17724 (log 1) + (q44 + HeckeWeil.Money.scale 35448 (log s))) + q469) q476 (log s) q473
                                        have q479 := HeckeWeil.Money.payLeft _ _ _ q468 _ (@HeckeWeil.Money.payRight 5317200000 _ _ q462 q14 (@HeckeWeil.Money.payLeft 5317200000 q55 _ q463 q14 (@HeckeWeil.Money.payLeaf 0 5317200000 q14)))
                                        let q480 := q462 + (q55 + q463)
                                        have q481 := HeckeWeil.Money.payScale 53172000 100 (q475 + (q480 + q468)) q476 q14 (HeckeWeil.Money.payRight _ _ _ q475 _ q479)
                                        have q482 := HeckeWeil.Money.payRight _ _ _ q475 _ (@HeckeWeil.Money.payLeft 53172000 q480 _ q468 q12 (@HeckeWeil.Money.payLeft 53172000 q462 _ _ q12 (@HeckeWeil.Money.payLeaf 53172000 53172000 q12)))
                                        have q484 := HeckeWeil.Money.payLeft _ _ _ q468 _ (@HeckeWeil.Money.payRight 53172 _ _ q462 q22 (@HeckeWeil.Money.payRight 53172 q463 _ q55 q22 (@HeckeWeil.Money.payLeaf 53172 53172 q22)))
                                        have q487 := HeckeWeil.Money.payRight _ _ _ (q462 + (q55 + HeckeWeil.Money.scale 106344 q22)) _ (@HeckeWeil.Money.payLeft 53172 _ _ q467 q25 (@HeckeWeil.Money.payLeft 53172 q73 _ q465 q25
                                          (@HeckeWeil.Money.payLeaf 0 53172 q25)))
                                        let q488 := q73 + q465
                                        let q489 := q488 + q467
                                        have q490 := HeckeWeil.Money.payLeft _ _ _ q489 _ (@HeckeWeil.Money.payRight 53172 _ _ q462 q22 (@HeckeWeil.Money.payRight 53172 q463 _ q55 q22 (@HeckeWeil.Money.payLeaf 53172 53172 q22)))
                                        have q491 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q475 _ q490)
                                        have q493 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeaf 17724 17724 (log 1))
                                        have q494 := HeckeWeil.Money.payLeft _ _ _ (q480 + q489) _ (HeckeWeil.Money.payRight _ _ _ q459 _ q493)
                                        have q496 := HeckeWeil.Money.payRight _ _ _ q480 _ (@HeckeWeil.Money.payLeft 17724 _ q488 q467 q28 (@HeckeWeil.Money.payRight 17724 q101 q465 q73 q28 (@HeckeWeil.Money.payLeaf 0 17724 q28)))
                                        have q497 := HeckeWeil.Money.payRight _ _ _ (q459 + (HeckeWeil.Money.scale 35448 (log 1) + q474)) _ q496
                                        let q498 := q73 + q101
                                        have q499 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 70896 (log s)) _ (HeckeWeil.Money.payLeaf 0 17724 q17)
                                        have q500 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 (log 1)) _ q499
                                        have q501 := HeckeWeil.Money.payLeft _ _ _ (q480 + (q498 + q467)) _ (HeckeWeil.Money.payRight _ _ _ q459 _ q500)
                                        have q502 := HeckeWeil.Money.payRight _ _ _ q480 _ (@HeckeWeil.Money.payRight 17724 q467 _ q498 q30 (@HeckeWeil.Money.payLeft 17724 _ _ q466 q30 (@HeckeWeil.Money.payLeaf 17724 17724 q30)))
                                        let q503 := HeckeWeil.Money.scale 17724 q17 + HeckeWeil.Money.scale 70896 (log s)
                                        let q504 := HeckeWeil.Money.scale 35448 (log 1) + q503
                                        have q505 := HeckeWeil.Money.payRight _ _ _ (q459 + q504) _ q502
                                        have q507 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 5317200000 q5)
                                        have q508 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q507
                                        let q509 := HeckeWeil.Money.scale 35448 q30
                                        let q510 := q509 + q466
                                        have q511 := HeckeWeil.Money.payLeft _ _ _ (q480 + (q498 + q510)) _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q508)
                                        have q512 := HeckeWeil.Money.payRight _ _ _ q480 _ (@HeckeWeil.Money.payRight 5317200000 q510 _ q498 q34 (@HeckeWeil.Money.payRight 5317200000 q466 _ q509 q34
                                          (@HeckeWeil.Money.payLeaf 5317200000 5317200000 q34)))
                                        let q513 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143
                                        let q514 := HeckeWeil.Money.scale 6931 1 + q513 + q504
                                        let q517 := q509 + HeckeWeil.Money.scale 10634400000 q34
                                        let q518 := q480 + (q498 + q517)
                                        have q519 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                        have q520 := HeckeWeil.Money.payLeft _ _ _ q518 _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q519)
                                        let q521 := HeckeWeil.Money.scale 0 1 + q513 + q504 + q518
                                        have q522 := HeckeWeil.Money.payScale 1 6931 q521 (q514 + q518) 1 q520
                                        have q523 := HeckeWeil.Money.payLeaf 27724 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q524 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q143 _ q523)
                                        have q525 := HeckeWeil.Money.payLeft _ _ _ q518 _ (HeckeWeil.Money.payLeft _ _ _ q504 _ q524)
                                        let q526 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q143)
                                        have q527 := HeckeWeil.Money.payScale 1 10000 q521 (q526 + q504 + q518) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q525
                                        have q528 := HeckeWeil.Money.payRight _ _ _ q73 _ (HeckeWeil.Money.payLeaf 0 17724 q28)
                                        have q529 := HeckeWeil.Money.payRight _ _ _ q480 _ (HeckeWeil.Money.payLeft _ _ _ q517 _ q528)
                                        have q530 := HeckeWeil.Money.payRight _ _ _ (q526 + (HeckeWeil.Money.scale 17724 (log 1) + q503)) _ q529
                                        have q532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 q17) _ (HeckeWeil.Money.payLeaf 35448 35448 (log s))
                                        have q533 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 (log 1)) _ q532
                                        have q534 := HeckeWeil.Money.payLeft _ _ _ (q480 + (q488 + q517)) _ (HeckeWeil.Money.payRight _ _ _ q526 _ q533)
                                        have q535 := HeckeWeil.Money.payRight _ _ _ q480 _ (@HeckeWeil.Money.payLeft 35448 q488 _ q517 q25 (@HeckeWeil.Money.payLeft 35448 q73 _ q465 q25 (@HeckeWeil.Money.payLeaf 0 35448 q25)))
                                        let q536 := HeckeWeil.Money.scale 17724 (log 1) + (HeckeWeil.Money.scale 17724 q17 + HeckeWeil.Money.scale 35448 (log s))
                                        let q537 := q526 + q536
                                        let q540 := HeckeWeil.Money.scale 35448 q25 + q465
                                        have q541 := HeckeWeil.Money.payRight _ _ _ q540 _ (@HeckeWeil.Money.payRight 5317200000 q466 _ q509 q34 (@HeckeWeil.Money.payLeaf 5317200000 5317200000 q34))
                                        have q542 := HeckeWeil.Money.payRight _ _ _ q537 _ (HeckeWeil.Money.payRight _ _ _ q480 _ q541)
                                        let q543 := q540 + q510
                                        have q544 := HeckeWeil.Money.payLeft _ _ _ q543 _ (@HeckeWeil.Money.payRight 5317200000 _ _ q462 q14 (@HeckeWeil.Money.payLeft 5317200000 q55 _ q463 q14 (@HeckeWeil.Money.payLeaf 0 5317200000 q14)))
                                        have q546 := HeckeWeil.Money.payLeft _ _ _ (q464 + q543) _ (@HeckeWeil.Money.payLeft 5317200000 q526 _ q536 q5 (@HeckeWeil.Money.payRight 5317200000 _ _ _ q5
                                          (@HeckeWeil.Money.payRight 5317200000 q143 q457 _ q5 (HeckeWeil.Money.payLeaf 0 5317200000 q5))))
                                        have q548 := HeckeWeil.Money.payRight _ _ _ q540 _ (@HeckeWeil.Money.payLeft 17724 _ q509 q466 q30 (@HeckeWeil.Money.payLeaf 17724 17724 q30))
                                        let q549 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 37724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q457) + q536
                                        have q550 := HeckeWeil.Money.payRight _ _ _ q549 _ (HeckeWeil.Money.payRight _ _ _ q464 _ q548)
                                        have q551 := HeckeWeil.Money.payLeaf 37724 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q551)
                                        let q553 := q464 + (q540 + q467)
                                        have q554 := HeckeWeil.Money.payLeft _ _ _ q553 _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q552)
                                        let q555 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q457) + q536
                                        have q556 := HeckeWeil.Money.payScale 17724 1 (q549 + q553) (q555 + q553) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q554
                                        have q557 := HeckeWeil.Money.payRight _ _ _ q464 _ (@HeckeWeil.Money.payLeft 17724 q540 _ q467 q25 (@HeckeWeil.Money.payLeft 17724 _ _ q465 q25 (@HeckeWeil.Money.payLeaf 35448 17724 q25)))
                                        have q558 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q556 (HeckeWeil.Money.payRight _ _ _ q555 _ q557)
                                        have q559 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                        have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q559)
                                        have q561 := HeckeWeil.Money.payLeft _ _ _ q469 _ (HeckeWeil.Money.payLeft _ _ _ q536 _ q560)
                                        have q562 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q458 + q536 + q469) (q555 + q469) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q561
                                        have q568 := fun (q443 : q17 = HeckeWeil.Money.scale 2 (log s)) (q444 : q12 = HeckeWeil.Money.scale 100 q14) (q445 : q22 = HeckeWeil.Money.scale 1000 q12) (q446 : q25 = -q22) (q447 : log 1 = 0)
                                          (q448 : q28 = q295) (q449 : q34 = q5) (q450 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q451 : log 1 ≤ q28) (q452 : log s ≤ q25)
                                          (q453 : q34 ≤ q14) (q454 : 0 < q5) (q455 : q30 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q25) => have q478 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q470 q477
                                          (HeckeWeil.Money.weakenEq _ _ q443) :); have q483 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q481 q482 (HeckeWeil.Money.flipEq _ _ q444) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                          (@HeckeWeil.Money.payScale 53172 1000 _ _ q12 q482) (HeckeWeil.Money.payRight _ _ _ q475 _ q484) (HeckeWeil.Money.flipEq _ _ q445) :); have q486 := (HeckeWeil.Money.stepLL _ _ _ q478
                                          (HeckeWeil.Money.stepLL _ _ _ q483 q485) :); have q492 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q475 _ q487) q491 (@HeckeWeil.Money.weakenEq q25 _ q446) :);
                                          have q495 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 17724 _) q494 (HeckeWeil.Money.flipEq _ _ q447) :); have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q497
                                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ q501 q505) (HeckeWeil.Money.weakenEq _ _ q448) :); have q515 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q511 (HeckeWeil.Money.payRight _ _ _ q514 _ q512)
                                          (HeckeWeil.Money.flipEq _ _ q449) :); have q516 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q492 q495) (HeckeWeil.Money.stepLL _ _ _ q506 q515) :);
                                          have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 17724 _ _ q518 _ (@HeckeWeil.Money.payRight 17724 _ q504 q526 _ (@HeckeWeil.Money.payLeft 17724 _ _ q503 _
                                          (HeckeWeil.Money.payLeaf 17724 17724 (log 1))))) q530 q451 :); have q538 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q534 (HeckeWeil.Money.payRight _ _ _ q537 _ q535) q452 :);
                                          have q539 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q522 q527 q450) (HeckeWeil.Money.stepLL _ _ _ q531 q538) :); have q545 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q542
                                          (HeckeWeil.Money.payRight _ _ _ q537 _ q544) q453 :); have q547 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 5317200000 _) q546 q454 :); have q567 := (fun
                                          (q456 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q563 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q562 (@HeckeWeil.Money.payLeft 6931 _ _ q469 _
                                          (@HeckeWeil.Money.payLeft 6931 _ q459 q536 _ (@HeckeWeil.Money.payLeft 6931 _ _ q458 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q456 :); have q564 := (HeckeWeil.Money.stepTT _ _ _
                                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q550 q558 q455) q563 :); have q565 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q545 q547) q564 :); have q566 := (HeckeWeil.Money.stepLT _ _ _
                                          (HeckeWeil.Money.stepLL _ _ _ q486 q516) (HeckeWeil.Money.stepTT _ _ _ q539 q565) :); (HeckeWeil.Money.crash _ q566 :) :); (HeckeWeil.Money.refuteLt _ _ q567 :)
                                        have q575 := fun (q1 : ¬q3 < 1) => have q130 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q129 q1) :);
                                          have q131 := (HeckeWeil.Money.stepTL _ _ _ HeckeWeil.Money.DB.onePos q130 :); have q132 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q131) :);
                                          have q133 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q100 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q108) q132 :); have q149 := (HeckeWeil.Money.stepLL _ _ _ q133
                                          (HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q145 q148) :); have q150 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q92 q95) (HeckeWeil.Money.stepLL _ _ _ q98 q149) :);
                                          have q204 := (HeckeWeil.Money.DB.logPosLe _ _ HeckeWeil.Money.DB.onePos q130 :); have q205 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q200 (HeckeWeil.Money.payRight _ _ _ q203 _ q201) q204 :);
                                          have q222 := (HeckeWeil.Money.stepLL _ _ _ q205 (HeckeWeil.Money.stepLL _ _ _ q213 q221) :); have q223 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q182 q197) q222 :);
                                          have q265 := (HeckeWeil.Money.protectCut _ q264 q131 (HeckeWeil.Money.DB.evenNN s 1) :); have q409 := (HeckeWeil.Money.protectCut _ q408 q180 q238 (HeckeWeil.Money.DB.rpLog _ _ _ q146 q147)
                                          (HeckeWeil.Money.DB.mulLogP _ _ q131) q220 q204 (HeckeWeil.Money.LogConst.ratLog 0 1) (log_inv q21) (HeckeWeil.Money.DB.powLog q11 1000) (HeckeWeil.Money.DB.powLog q10 100)
                                          (HeckeWeil.Money.DB.powLog s 2) :); have q410 := (HeckeWeil.Money.protectCut _ q284 (HeckeWeil.Money.NormLemma.rr q26) (HeckeWeil.Money.protectCut _ q290 q409 q265) :);
                                          have q411 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q26) _ q269 _ (@HeckeWeil.Money.Bridge.dyadic _ q24 q25 (@HeckeWeil.Money.Bridge.right q24) 1) q265 q410 :);
                                          have q569 := (HeckeWeil.Money.protectCut _ q568 (HeckeWeil.Money.DB.powLog s 2) (HeckeWeil.Money.DB.powLog q10 100) (HeckeWeil.Money.DB.powLog q11 1000) (log_inv q21) log_one
                                          (HeckeWeil.Money.DB.mulLogP _ _ q131) (HeckeWeil.Money.DB.rpLog _ _ _ q146 q147) HeckeWeil.Money.LogConst.lower q204 q220 q238 q180 q411 :); have q570 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                          (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q442 2) HeckeWeil.Money.DB.onePos q569 :);
                                          have q571 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q426 _ q434) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q440 q441) q570 :); have q572 := (HeckeWeil.Money.stepTL _ _ _
                                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q250 q258 q411) (HeckeWeil.Money.stepLL _ _ _ q432 q571) :); have q573 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q239 q245) q572 :);
                                          have q574 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q77 q150) (HeckeWeil.Money.stepTT _ _ _ q223 q573) :); (HeckeWeil.Money.crash _ q574 :)
                                        exact Classical.byContradiction q575)
  refine (exp_bound_div_one_sub_of_interval (by positivity) h).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  have b : (1/2 + 2*δ p) * (1/2 + δ p) * s^2 ≤ δ p := by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q3 := (1 / 2 + 2 * δ p) * (1 / 2 + δ p) * s ^ 2
                                                          let q4 : ℝ := Nat.cast (Param.r p)
                                                          let q5 := q4 ^ 100
                                                          let q6 := q5 ^ 1000
                                                          let q7 := q6⁻¹
                                                          let q8 := HeckeWeil.Money.NormLemma.qp 0 1 + q7
                                                          let q9 := s ^ 2 * q8
                                                          let q10 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103993068 q9
                                                          let q11 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000340282366920938463463374607431768211456000000000 1 + q10
                                                          let q12 := q11 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q13 : ℝ := Nat.cast p.t
                                                          let q14 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q13
                                                          let q15 := HeckeWeil.Money.scale 1000000000 q14
                                                          let q16 := q15 + HeckeWeil.Money.scale 340282366920938463463374607431768211456000010000 (log 1)
                                                          let q17 := log q4
                                                          let q18 := log q5
                                                          have q19 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000000 q18) _ (HeckeWeil.Money.payLeaf 0 1000000000 q17)
                                                          have q20 := HeckeWeil.Money.payRight _ _ _ q12 _ (HeckeWeil.Money.payRight _ _ _ q16 _ q19)
                                                          let q21 := log q6
                                                          let q22 := HeckeWeil.Money.scale 10000 q21
                                                          let q23 := log q7
                                                          let q24 := q22 + HeckeWeil.Money.scale 10000 q23
                                                          let q25 := log q8
                                                          let q26 := HeckeWeil.Money.scale 10000 q25
                                                          let q27 := HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q26
                                                          let q28 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q13)
                                                          let q29 := HeckeWeil.Money.scale 1000000000 q28
                                                          let q30 := q29 + HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q31 := log q14
                                                          let q32 := HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 q31
                                                          let q33 := log q13
                                                          let q34 := HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 q33
                                                          let q35 := q34 + HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          let q36 := q32 + q35
                                                          let q37 := q30 + q36
                                                          let q38 := q24 + q27 + q37
                                                          let q39 := HeckeWeil.Money.scale 0 q17
                                                          let q40 := HeckeWeil.Money.scale 10000000 q18 + q39
                                                          let q41 := q16 + q40
                                                          let q42 := q12 + q41
                                                          let q43 := HeckeWeil.Money.scale 10000000 q18 + HeckeWeil.Money.scale 1000000000 q17
                                                          let q44 := q16 + q43
                                                          let q45 := q12 + q44
                                                          have q46 := HeckeWeil.Money.payScale 10000000 100 (q42 + q38) (q45 + q38) q17 (HeckeWeil.Money.payLeft _ _ _ q38 _ q20)
                                                          have q47 := HeckeWeil.Money.payRight _ _ _ q12 _ (@HeckeWeil.Money.payRight 10000000 q40 _ q16 q18 (@HeckeWeil.Money.payLeft 10000000 _ _ q39 q18
                                                            (@HeckeWeil.Money.payLeaf 10000000 10000000 q18)))
                                                          have q48 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
                                                          have q49 := HeckeWeil.Money.payLe _ _ _ _ _ _ q46 (HeckeWeil.Money.payLeft _ _ _ q38 _ q47) q48
                                                          have q50 := HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payLeft 10000 q24 _ q27 q21 (@HeckeWeil.Money.payLeft 10000 q22 _ _ q21 (@HeckeWeil.Money.payLeaf 10000 10000 q21)))
                                                          have q51 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q5 1000)
                                                          have q52 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 10000 1000 _ _ q18 (HeckeWeil.Money.payLeft _ _ _ q38 _ q47)) (HeckeWeil.Money.payRight _ _ _ q42 _ q50) q51
                                                          have q53 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 q21) _ (HeckeWeil.Money.payLeaf 0 10000 q23)
                                                          have q54 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q53)
                                                          let q55 := HeckeWeil.Money.scale 0 q23
                                                          have q56 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeaf 10000 10000 q21)
                                                          have q57 := HeckeWeil.Money.payLeft _ _ _ q37 _ (HeckeWeil.Money.payLeft _ _ _ q27 _ q56)
                                                          have q58 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q42 _ q57)
                                                          have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q42 _ q54) q58 (@HeckeWeil.Money.weakenEq q23 _ (@log_inv q6))
                                                          have q60 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                          have q61 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q60)
                                                          let q62 := q22 + q55
                                                          let q63 := q62 + q27
                                                          let q64 := q63 + q37
                                                          have q65 := HeckeWeil.Money.payLeft _ _ _ q64 _ (HeckeWeil.Money.payLeft _ _ _ q41 _ q61)
                                                          let q66 := HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 1 + q10
                                                          let q67 := q66 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q68 := q67 + q41
                                                          let q69 := q68 + q64
                                                          have q70 := HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q69
                                                            (q42 + q64) 1 q65
                                                          have q71 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have q72 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44236707699722000250238698966129867489280000020000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q71
                                                          have q73 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q66 _ q72)
                                                          have q74 := HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000000 1 q69 (q66 + (HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q41 + q64)
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q64 _ q73)
                                                          have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ q70 q74 (@HeckeWeil.Money.flipEq _ _
                                                            (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                          have q76 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q49 q52) (HeckeWeil.Money.stepLL _ _ _ q59 q75)
                                                          have q77 := HeckeWeil.Money.payRight _ _ _ q30 _ (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000000 q35 _ q32 _
                                                            (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000000 _ _ q34 _
                                                            (@HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 340282366920938463463374607431768211456000000000 _)))
                                                          have q78 := HeckeWeil.Money.payRight _ _ _ q68 _ (HeckeWeil.Money.payRight _ _ _ q63 _ q77)
                                                          have q79 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q73) q78 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
                                                          have q80 := HeckeWeil.Money.payRight _ _ _ q67 _ (@HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000010000 q16 _ q40 _
                                                            (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000010000 _ _ q15 _
                                                            (@HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000010000 340282366920938463463374607431768211456000010000 _)))
                                                          let q81 := q30 + (q32 + (q34 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
                                                          let q82 := q63 + q81
                                                          have q83 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 340282366920938463463374607431768211456000010000 _) (HeckeWeil.Money.payLeft _ _ _ q82 _ q80)
                                                            (HeckeWeil.Money.flipEq _ _ log_one)
                                                          let q84 := q66 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q85 := HeckeWeil.Money.payLeaf 680564733841876926926749214863536422912000010000 10000 (log 1)
                                                          have q86 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q85)
                                                          have q87 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payRight _ _ _ q84 _ q86)
                                                          have q88 := HeckeWeil.Money.payLeaf 44236707699722000250238698966129867489280000020000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q89 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q88
                                                          have q90 := HeckeWeil.Money.payLeft _ _ _ (q15 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000020000 (log 1) + q40) _ (HeckeWeil.Money.payRight _ _ _ q66 _ q89)
                                                          have q91 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q82 _ q90)
                                                          have q92 := HeckeWeil.Money.payLeft _ _ _ q81 _ (@HeckeWeil.Money.payRight 10000 q27 _ q62 _ (@HeckeWeil.Money.payLeft 10000 _ _ q26 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                                                          let q93 := q15 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000010000 (log 1)
                                                          have q94 := HeckeWeil.Money.payRight _ _ _ (q84 + (q93 + q40)) _ q92
                                                          have q95 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q87 q91) q94 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
                                                          have q96 := HeckeWeil.Money.payRight _ _ _ q84 _ (@HeckeWeil.Money.payLeft 1000000000 _ q93 q40 q14 (@HeckeWeil.Money.payLeft 1000000000 _ q15 _ q14
                                                            (@HeckeWeil.Money.payLeaf 0 1000000000 q14)))
                                                          let q97 := q62 + (HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q26)
                                                          have q98 := HeckeWeil.Money.payLeaf 1000000000 1000000000 q28
                                                          have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q98
                                                          have q100 := HeckeWeil.Money.payLeft _ _ _ (q32 + (q34 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q99
                                                          let q101 := HeckeWeil.Money.scale 0 q14
                                                          let q102 := q101 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000010000 (log 1)
                                                          let q103 := q102 + q40
                                                          let q104 := q84 + q103
                                                          have q105 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q100)
                                                          have q106 := HeckeWeil.Money.NormLemma.ticomm q13 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q107 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q108 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q106 q107)
                                                          have q109 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ (q97 + q81) _ q96) q105 q108
                                                          have q110 := HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211456000000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q111 := HeckeWeil.Money.scale 2000000000 q28
                                                          have q112 := HeckeWeil.Money.payLeft _ _ _ (q32 + (HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _
                                                            (HeckeWeil.Money.payRight _ _ _ q111 _ q110)
                                                          have q113 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q112)
                                                          have q114 := HeckeWeil.Money.payLeaf 0 340282366920938463463374607431768211456000000000 q33
                                                          have q115 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q114
                                                          have q116 := HeckeWeil.Money.payRight _ _ _ (q111 + HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _
                                                            (HeckeWeil.Money.payRight _ _ _ q32 _ q115)
                                                          have q117 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q116)
                                                          let q118 := q111 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q119 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 340282366920938463463374607431768211456000000000 q31
                                                          have q120 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q119
                                                          have q121 := HeckeWeil.Money.payRight _ _ _ q97 _ (HeckeWeil.Money.payRight _ _ _ q118 _ q120)
                                                          have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 6931 q9)
                                                          have q127 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q126
                                                          let q128 := HeckeWeil.Money.scale 0 q9
                                                          have q129 := HeckeWeil.Money.payLeft _ _ _ (q128 + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 6931 6931 1)
                                                          have q130 := HeckeWeil.Money.payScale 1 10000 (HeckeWeil.Money.scale 6931 1 + (q128 + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                            (HeckeWeil.Money.scale 6931 1 + (q128 + HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ q128 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                                                          have q133 := HeckeWeil.Money.payLeaf 10000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q134 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 q9) _ q133
                                                          have q135 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q134
                                                          have q136 := HeckeWeil.Money.payZero 10000 (HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 6931 q9 + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                          have q140 := fun (q122 : q9 < 1) (q123 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q124 : 0 < q9) =>
                                                            have q131 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6931 _ _ _ q129) q130 q123 :); have q132 := (HeckeWeil.Money.stepTT _ _ _
                                                            (HeckeWeil.Money.payLt _ _ _ _ _ _ q127 q129 q122) q131 :); have q139 := (fun (q125 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q137 := (HeckeWeil.Money.stepTL _ _ _
                                                            (@HeckeWeil.Money.payLt 6930 _ _ _ _ q9 (@HeckeWeil.Money.payZero 6931 _) (@HeckeWeil.Money.payRight 6931 _ _ _ q9 (@HeckeWeil.Money.payLeft 6931 q128 _ _ q9
                                                            (HeckeWeil.Money.payLeaf 0 6931 q9))) q124) (HeckeWeil.Money.payLe _ _ _ _ _ _ q135 q136 q125) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q132 q137) :) :);
                                                            (HeckeWeil.Money.refuteLe _ _ q139 :)
                                                          have q141 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                          have q142 := HeckeWeil.Money.NormLemma.tr _ _ _ q141 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
                                                          have q143 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q142
                                                          have q144 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
                                                          have q145 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q143 q144)
                                                          have q146 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000 :)
                                                          have q147 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                          have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ q147 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                                                          have q149 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q148
                                                          have q150 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q149 (HeckeWeil.Money.NormLemma.qp_nat 999)
                                                          have q151 := HeckeWeil.Money.NormLemma.tr _ _ _ q150 (HeckeWeil.Money.NormLemma.rpnat q5 999)
                                                          have q152 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 1000))) :) _ (HeckeWeil.Money.Translate.rpowN
                                                            (Param.P p) 1000) q151
                                                          have q153 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q152)
                                                          have q154 := HeckeWeil.Money.NormLemma.tr _ _ _ q153 (HeckeWeil.Money.NormLemma.ti1' q7)
                                                          have q155 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q145 (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)
                                                          have q156 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr s) (HeckeWeil.Money.NormLemma.qp_nat 1)
                                                          have q157 := HeckeWeil.Money.NormLemma.tr _ _ _ q156 (HeckeWeil.Money.NormLemma.rpnat s 1)
                                                          have q158 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN s 2) q157
                                                          have q159 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q155 q158
                                                          have q160 := HeckeWeil.Money.NormLemma.tr _ _ _ q159 (HeckeWeil.Money.NormLemma.ticomm q8 (s ^ 2 :))
                                                          have q161 := HeckeWeil.Money.Translate.r_lt ((1 / 2 + δ p) * s ^ 2 :) _ _ _ q160 (HeckeWeil.Money.NormLemma.rr 1)
                                                          have q162 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q6) (HeckeWeil.Money.DB.evenNN q5 500)
                                                          have q163 := HeckeWeil.Money.DB.addPN _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1) q162
                                                          have q164 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.evenPos _ 2 hs) q163
                                                          have q165 := HeckeWeil.Money.protectCut _ q140 (HeckeWeil.Money.Translate.yes _ _ q161 h) HeckeWeil.Money.LogConst.lower q164
                                                          have q166 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                          have q167 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                            (@HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                            (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                          have q168 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q167
                                                          have q169 := HeckeWeil.Money.NormLemma.tr _ _ _ q168 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                          have q170 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q169
                                                          have q171 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q170) (HeckeWeil.Money.NormLemma.rr q13)
                                                          have q172 := HeckeWeil.Money.Translate.yes _ _ q171 (Param.t_big p)
                                                          have q173 := HeckeWeil.Money.DB.mulPP _ _ q165 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q172)
                                                          have q174 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q173)
                                                          have q175 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q113 q117) (HeckeWeil.Money.payRight _ _ _ q104 _ q121) q174
                                                          have q176 := HeckeWeil.Money.stepLL _ _ _ q95 (HeckeWeil.Money.stepLL _ _ _ q109 q175)
                                                          have q177 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q79 q83) q176
                                                          have q178 := HeckeWeil.Money.payLeaf 0 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103993068 q9
                                                          have q179 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000 1) _ q178
                                                          have q180 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q179
                                                          let q181 := HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 q31
                                                          let q182 := q97 + (q118 + (q181 + (HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 680564733841876926926749214863536422912000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))))
                                                          have q183 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q180)
                                                          have q184 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103993068 1
                                                          have q185 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q184)
                                                          have q186 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q185)
                                                          have q187 := HeckeWeil.Money.payLt _ _ _ _ _ _ q183 q186 (HeckeWeil.Money.Translate.yes _ _ q161 h)
                                                          let q188 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999970015678956394586353461283091542312279343103993068 1 + q128
                                                          have q189 := HeckeWeil.Money.payLeaf 20000 44236707699722000250238698966129867489280000010000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q190 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q189
                                                          have q191 := HeckeWeil.Money.payLeft _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q188 _ q190)
                                                          let q192 := q188 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 20000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) + q103 + q182
                                                          have q193 := HeckeWeil.Money.payScale 4423670769972200025023869896612986748928000001 10000 q192 (q188 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q103 + q182) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q182 _ q191)
                                                          have q194 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999970015678956394586353461283091542312279343103993068 30664885777447290573465466123321224143568896006932 1
                                                          have q195 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 20000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q194)
                                                          have q196 := HeckeWeil.Money.payLeft _ _ _ q182 _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q195)
                                                          let q197 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912000000000 1 + q128 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 20000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) + q103
                                                          have q198 := HeckeWeil.Money.payScale 4423670769972200025023869896612986748928000001 6932 q192 (q197 + q182) 1 q196
                                                          have q199 := HeckeWeil.Money.payLt _ _ _ _ _ _ q193 q198 HeckeWeil.Money.LogConst.upper
                                                          have q200 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000000000 340282366920938463463374607431768211456000000000 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have q201 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q33) _ q200
                                                          have q202 := HeckeWeil.Money.payRight _ _ _ q118 _ (HeckeWeil.Money.payRight _ _ _ q181 _ q201)
                                                          have q203 := HeckeWeil.Money.payRight _ _ _ q197 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q202)
                                                          have q204 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000000 _ _ q118 q33
                                                            (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000000 _ q35 q181 q33
                                                            (@HeckeWeil.Money.payLeft 340282366920938463463374607431768211456000000000 _ q34 _ q33 q114)))
                                                          have q205 := HeckeWeil.Money.payLe _ _ _ _ _ _ q203 (HeckeWeil.Money.payRight _ _ _ q197 _ q204) (@HeckeWeil.Money.DB.logPosLe _ q13 (@exp_pos _) q172)
                                                          let q206 := q181 + q35
                                                          have q207 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912000000000 1) _ q178
                                                          have q208 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 20000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q207
                                                          have q209 := HeckeWeil.Money.payLeft _ _ _ (q97 + (q118 + q206)) _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q208)
                                                          have q210 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payZero 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887103993068 _) q209 q164
                                                          have q211 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q187 q199) (HeckeWeil.Money.stepLT _ _ _ q205 q210)
                                                          let q212 := HeckeWeil.Money.scale 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000680564733841876926926749214863536422912000000000 1 + q10
                                                          let q213 := q212 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 20000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q214 := HeckeWeil.Money.payRight _ _ _ (q213 + q103) _ (@HeckeWeil.Money.payRight 1000000000 _ _ q97 q28 (@HeckeWeil.Money.payLeft 1000000000 _ q118 q206 q28
                                                            (@HeckeWeil.Money.payLeft 1000000000 q29 q111 _ q28 q98)))
                                                          have q215 := HeckeWeil.Money.DB.rpPos _ q13 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                          have q216 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q13)
                                                          have q217 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q216
                                                          have q218 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q217
                                                          have q219 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q218
                                                          have q220 := HeckeWeil.Money.Translate.yes _ _ q219 (Param.r_eq p)
                                                          have q221 := HeckeWeil.Money.DB.logPosLe _ _ q215 (HeckeWeil.Money.flipEq _ _ q220)
                                                          have q222 := HeckeWeil.Money.payLe _ _ _ _ _ _ q214 (@HeckeWeil.Money.payLeft 1000000000 _ _ _ q17 (@HeckeWeil.Money.payRight 1000000000 q103 _ q213 q17
                                                            (@HeckeWeil.Money.payRight 1000000000 q40 q43 q102 q17 q19))) q221
                                                          let q223 := q11 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 43556142965880123323311949751266331066368000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q224 := q102 + q43
                                                          let q225 := q223 + q224
                                                          let q226 := q29 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q227 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q119)
                                                          have q228 := HeckeWeil.Money.payRight _ _ _ q225 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q227)
                                                          have q229 := HeckeWeil.Money.payLeaf 3402823669209384634633746074317682114560000000000000000000000000000000000000000000000000000000000000340282366920938463463374607431768211456000000000 340282366920938463463374607431768211456000000000 1
                                                          have q230 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 43556142965880123323311949751266331066368000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q229)
                                                          let q231 := q97 + (q226 + q206)
                                                          have q232 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q224 _ q230)
                                                          have q233 := HeckeWeil.Money.payLeaf 20000 43556142965880123323311949751266331066368000000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q234 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q233
                                                          have q235 := HeckeWeil.Money.payLeft _ _ _ q224 _ (HeckeWeil.Money.payRight _ _ _ q212 _ q234)
                                                          let q236 := q213 + q224 + q231
                                                          have q237 := HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000000 128 q236 (q212 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 43556142965880123323311949751266331066368000020000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q224 + q231) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q231 _ q235)
                                                          have q238 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q228 q232) (HeckeWeil.Money.payNeg _ _ _ _ q237)
                                                          let q239 := q226 + q36
                                                          let q240 := q97 + q239
                                                          let q241 := q31 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q242 := HeckeWeil.Money.payScale 1000000000 340282366920938463463374607431768211456 (q225 + q240) q236 q241 q238
                                                          have q243 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 680564733841876926926749214863536422912000010000 (log 1)) _ (HeckeWeil.Money.payLeaf 0 1000000000 q14)
                                                          have q244 := HeckeWeil.Money.payRight _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q43 _ q243)
                                                          have q245 := HeckeWeil.Money.payLe _ _ _ _ _ _ q242 (HeckeWeil.Money.payLeft _ _ _ q240 _ q244) (@HeckeWeil.Money.Bridge.tangent _ q14 q31
                                                            (@HeckeWeil.Money.Bridge.right q14) 128 q173)
                                                          have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 10000 q25)
                                                          have q247 := HeckeWeil.Money.payLeft _ _ _ q239 _ (HeckeWeil.Money.payRight _ _ _ q62 _ q246)
                                                          let q248 := q93 + q43
                                                          let q249 := q223 + q248
                                                          have q250 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066368000020000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q251 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q250
                                                          have q252 := HeckeWeil.Money.payLeft _ _ _ q248 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q251)
                                                          let q253 := HeckeWeil.Money.scale 0 q25
                                                          let q254 := HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q253
                                                          let q255 := q62 + q254 + q239
                                                          let q256 := q11 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 43556142965880123323311949751266331066368000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q257 := q256 + q248
                                                          have q258 := HeckeWeil.Money.payScale 10000 1 (q249 + q255) (q257 + q255) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q255 _ q252)
                                                          have q259 := HeckeWeil.Money.payRight _ _ _ q257 _ (@HeckeWeil.Money.payLeft 10000 _ _ q239 q23 (@HeckeWeil.Money.payLeft 10000 q62 q24 q254 q23
                                                            (@HeckeWeil.Money.payRight 10000 q55 _ q22 q23 (HeckeWeil.Money.payLeaf 0 10000 q23))))
                                                          let q263 := HeckeWeil.Money.scale 2 q7
                                                          have q264 := HeckeWeil.Money.payLeaf 2 2 (HeckeWeil.Money.NormLemma.qp 0 1)
                                                          let q265 := HeckeWeil.Money.scale 0 q8
                                                          have q266 := HeckeWeil.Money.payLeft _ _ _ (q263 + q265) _ q264
                                                          have q267 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (@HeckeWeil.Money.payLeft 2 q263 _ q265 q7
                                                            (@HeckeWeil.Money.payLeaf 2 2 q7))
                                                          have q269 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q7 + q265)) (HeckeWeil.Money.scale 4
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q7 + q265)) (HeckeWeil.Money.NormLemma.qp 0 1) (@HeckeWeil.Money.payLeft 2 _ _ _ _ q264)
                                                          have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q7) _ (HeckeWeil.Money.payLeaf 0 1 q8)
                                                          have q271 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _ q270
                                                          let q272 := HeckeWeil.Money.scale 1 q8
                                                          have q273 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) + (q263 + q272)) (HeckeWeil.Money.scale 2
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) + (HeckeWeil.Money.scale 4 q7 + q272)) q7 (@HeckeWeil.Money.payRight 2 _ _ _ q7 (@HeckeWeil.Money.payLeft 2 q263 _ _ q7
                                                            (@HeckeWeil.Money.payLeaf 2 2 q7)))
                                                          have q278 := fun (q260 : q8 = q8) (q261 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) < q8) => have q268 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payRight 2 _ _ _ q8 (@HeckeWeil.Money.payRight 2 _ _ q263 q8 (@HeckeWeil.Money.payLeaf 0 2 q8))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q266 q267)
                                                            (HeckeWeil.Money.weakenEq _ _ q260) :); have q277 := (fun (q262 : q263 ≤ q8) => have q274 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q273 (@HeckeWeil.Money.payRight 1 _ _ _ q8
                                                            (@HeckeWeil.Money.payRight 1 q272 _ q263 q8 (@HeckeWeil.Money.payLeaf 1 1 q8))) q262 :); have q275 := (HeckeWeil.Money.stepTL _ _ _
                                                            (HeckeWeil.Money.payLt _ _ _ _ _ _ q269 q271 q261) q274 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q268 q275) :) :); (HeckeWeil.Money.refuteLe _ _ q277 :)
                                                          have q284 := fun (q279 : HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1) < q25) (q280 : 0 < q8) => have q283 := (fun
                                                            (q281 : q8 ≤ HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q8 q25
                                                            (HeckeWeil.Money.Bridge.right q8) _ _ _ (@HeckeWeil.Money.Bridge.dyadic _ _ _ (@HeckeWeil.Money.Bridge.right _) 1) q280 q281) q279 :); (HeckeWeil.Money.refuteLe _ _ q283 :)
                                                          let q286 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q241
                                                          let q287 := log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q33
                                                          let q288 := HeckeWeil.Money.NormLemma.qp 1 0 * q7
                                                          let q289 := HeckeWeil.Money.NormLemma.qp 0 1 + q288
                                                          let q290 := q8 * q289
                                                          let q291 := log q290
                                                          let q292 := log q289
                                                          let q293 := q25 + q292
                                                          let q294 := log q288
                                                          let q295 := log (HeckeWeil.Money.NormLemma.qp 1 0) + q23
                                                          let q296 := log (s ^ 2 * q290)
                                                          let q297 := log (s ^ 2)
                                                          let q298 := q297 + q291
                                                          let q299 := HeckeWeil.Money.scale 2 (log s)
                                                          let q300 := -q21
                                                          let q301 := HeckeWeil.Money.scale 1000 q18
                                                          let q302 := HeckeWeil.Money.scale 100 q17
                                                          let q303 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q294
                                                          have q330 := fun (q285 : (q286 ≤ q14) → (q25 ≤ HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1)) → (q31 = q287) → (0 < q14) → (q291 = q293) → (q294 = q295) → (q296 = q298) → (q28 ≤ q17) → (q28 = q14) → (log s ≤ q23) → (q23 < q296) → (log
                                                            (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33) → (log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (HeckeWeil.Money.NormLemma.qp 1 0)) → (HeckeWeil.Money.scale 10000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) → (HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) → (log 1 = 0) → (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) → (HeckeWeil.Money.scale 1
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1) → (q297 = q299) → (q23 = q300) → (q21 = q301) → (q18 = q302) → (@LT.lt ℝ _ 0 1) → q303 ≤ q292)
                                                            (q304 : q292 < q303) (q305 : q286 ≤ q14) (q306 : q31 = q287) (q307 : 0 < q14) (q308 : q291 = q293) (q309 : q294 = q295) (q310 : q296 = q298) (q311 : q28 ≤ q17) (q312 : q28 = q14)
                                                            (q313 : log s ≤ q23) (q314 : q23 < q296) (q315 : log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33) (q316 : log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (HeckeWeil.Money.NormLemma.qp 1 0)) (q317 : HeckeWeil.Money.scale 10000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q318 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q319 : log 1 = 0) (q320 : log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                            (q321 : HeckeWeil.Money.scale 1
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                            (q322 : q297 = q299) (q323 : q23 = q300) (q324 : q21 = q301) (q325 : q18 = q302) (q326 : @LT.lt ℝ _ 0 1) => have q329 := (fun (q327 : q25 ≤ HeckeWeil.Money.scale 1 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1)) =>
                                                            have q328 := (q285 q305 q327 q306 q307 q308 q309 q310 q311 q312 q313 q314 q315 q316 q317 q318 q319 q320 q321 q322 q323 q324 q325 q326 :);
                                                            (HeckeWeil.Money.badPair _ _ q304 q328 :) :); (HeckeWeil.Money.refuteLe _ _ q329 :)
                                                          let q356 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q297
                                                          let q357 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                            (log s)
                                                          let q358 := q356 + q357
                                                          let q359 := HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640 q23 + q358
                                                          let q360 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q18
                                                          have q361 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q17
                                                          let q362 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21
                                                          have q363 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q361)
                                                          let q364 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q14
                                                          let q365 := q364 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log 1)
                                                          let q366 := HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q365
                                                          let q367 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q366
                                                          have q368 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q363)
                                                          let q369 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q294
                                                          let q370 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q291
                                                          let q371 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25
                                                          let q372 := q371 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q292
                                                          let q373 := q370 + q372
                                                          let q374 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1)) + q369 + q373
                                                          let q375 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q296
                                                          let q376 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q28
                                                          let q377 := q375 + (q376 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                          let q378 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q31
                                                          let q379 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q33
                                                          let q380 := q379 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          let q381 := q378 + q380
                                                          let q382 := q374 + (q377 + q381)
                                                          let q383 := q360 + (q39 + q362)
                                                          let q384 := q383 + q359
                                                          let q385 := q360 + (HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q17 + q362) + q359
                                                          let q386 := q367 + q385
                                                          have q387 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 100
                                                            (q367 + q384 + q382) (q386 + q382) q17 (HeckeWeil.Money.payLeft _ _ _ q382 _ q368)
                                                          have q388 := HeckeWeil.Money.payRight _ _ _ q367 _
                                                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q383 _ q359 q18
                                                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q360 _ _ q18
                                                            (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q18)))
                                                          have q390 := HeckeWeil.Money.payLeft _ _ _ q359 _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q360 q21
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q362 _ q39 q21
                                                            (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21)))
                                                          have q391 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q390)
                                                          have q393 := HeckeWeil.Money.payRight _ _ _
                                                            (q360 + (q39 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q21)) _
                                                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q358 q23
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23))
                                                          have q394 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q393)
                                                          let q395 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q23
                                                          have q396 := HeckeWeil.Money.payLeft _ _ _ (q395 + q358) _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q360 q21
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q362 _ q39 q21
                                                            (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21)))
                                                          have q397 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q396)
                                                          have q399 := HeckeWeil.Money.payRight _ _ _ q383 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q358 q395 q297
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q356 q357 q297
                                                            (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q297)))
                                                          have q400 := HeckeWeil.Money.payLeft _ _ _ q382 _ (HeckeWeil.Money.payRight _ _ _ q367 _ q399)
                                                          have q401 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                            (log s)
                                                          let q402 := HeckeWeil.Money.scale 0 q297
                                                          have q403 := HeckeWeil.Money.payRight _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q402 _ q401)
                                                          have q404 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q403)
                                                          let q405 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520
                                                            (log s)
                                                          let q406 := q383 + (q395 + (q402 + q405))
                                                          let q407 := q367 + q406 + q382
                                                          have q408 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2
                                                            (q367 + (q383 + (q395 + (q402 + q357))) + q382) q407 (log s) (HeckeWeil.Money.payLeft _ _ _ q382 _ q404)
                                                          have q410 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                          have q411 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q410
                                                          have q412 := HeckeWeil.Money.payLeft _ _ _ q406 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q411)
                                                          let q413 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q366 + q406
                                                          let q414 := q413 + q382
                                                          have q415 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q414 q407 1
                                                            (HeckeWeil.Money.payLeft _ _ _ q382 _ q412)
                                                          have q416 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          have q417 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q416
                                                          have q418 := HeckeWeil.Money.payLeft _ _ _ q406 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q417)
                                                          have q419 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q414
                                                            (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q366 + q406 + q382)
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q382 _ q418)
                                                          have q423 := HeckeWeil.Money.payRight _ _ _ q377 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q380 _ q378 _
                                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q379 _
                                                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                          have q424 := HeckeWeil.Money.payRight _ _ _ q413 _ (HeckeWeil.Money.payRight _ _ _ q374 _ q423)
                                                          have q426 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999961504536394968073505315357410458925774405632
                                                            (log 1)
                                                          have q427 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q364 _ q426)
                                                          have q428 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q427
                                                          let q429 := q378 + (q379 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                          let q430 := q377 + q429
                                                          have q431 := HeckeWeil.Money.payLeft _ _ _ (q374 + q430) _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q428)
                                                          have q433 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log (HeckeWeil.Money.NormLemma.qp 0 1))
                                                          have q434 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeft _ _ _ q369 _ q433)
                                                          have q435 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q364 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))) + q406) _ (HeckeWeil.Money.payLeft _ _ _ q430 _ q434)
                                                          have q436 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log 1)
                                                          have q437 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q364 _ q436)
                                                          have q438 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q437
                                                          let q439 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q369 + q373
                                                          let q440 := q439 + q430
                                                          have q441 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q438)
                                                          have q442 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q443 := HeckeWeil.Money.payLeft _ _ _
                                                            (q364 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)) _ q442
                                                          have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q443
                                                          have q445 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q444)
                                                          have q446 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q441 (HeckeWeil.Money.payNeg _ _ _ _ q445)
                                                          have q449 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q14
                                                          have q450 := HeckeWeil.Money.payLeft _ _ _
                                                            (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)) _ q449
                                                          have q451 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q450
                                                          have q452 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q451
                                                          have q453 := HeckeWeil.Money.payLeft _ _ _ q440 _ (HeckeWeil.Money.payLeft _ _ _ q406 _ q452)
                                                          have q454 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q28
                                                          have q455 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q454
                                                          have q456 := HeckeWeil.Money.payLeft _ _ _ q429 _ (HeckeWeil.Money.payRight _ _ _ q375 _ q455)
                                                          let q457 := q101 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)
                                                          let q458 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q457)
                                                          let q459 := q458 + q406
                                                          have q460 := HeckeWeil.Money.payRight _ _ _ q459 _ (HeckeWeil.Money.payRight _ _ _ q439 _ q456)
                                                          have q462 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q296
                                                          let q463 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 q28
                                                          have q464 := HeckeWeil.Money.payLeft _ _ _ (q463 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q462
                                                          have q465 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q429 _ q464)
                                                          have q466 := HeckeWeil.Money.payRight _ _ _ q383 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q395 q297
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q402 q356 q405 q297
                                                            (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q297)))
                                                          let q467 := HeckeWeil.Money.scale 0 q296
                                                          let q468 := q467 + (q463 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                          let q469 := q468 + q429
                                                          have q470 := HeckeWeil.Money.payLeft _ _ _ (q439 + q469) _ (HeckeWeil.Money.payRight _ _ _ q458 _ q466)
                                                          have q471 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q369) _
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q370 _ q372 q291
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q291))
                                                          let q472 := q356 + q405
                                                          let q473 := q383 + (q395 + q472)
                                                          let q474 := q458 + q473
                                                          have q475 := HeckeWeil.Money.payRight _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q471)
                                                          have q477 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q294
                                                          have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ q477
                                                          have q479 := HeckeWeil.Money.payLeft _ _ _
                                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q291 + q372) _ q478
                                                          have q480 := HeckeWeil.Money.payRight _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q479)
                                                          let q481 := HeckeWeil.Money.scale 0 q294
                                                          let q482 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q481
                                                          let q483 := q482 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q291 + q372) + q469
                                                          have q484 := HeckeWeil.Money.payLeft _ _ _ q483 _
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q458 _ q473 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ _ _
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q457 _ q442)))
                                                          let q485 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q457)
                                                          have q486 := HeckeWeil.Money.payRight _ _ _ q485 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q383 q23
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q395 _ q472 q23
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q23)))
                                                          have q487 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q484 (HeckeWeil.Money.payLeft _ _ _ q483 _ q486)
                                                          have q491 := HeckeWeil.Money.payLeft _ _ _ q469 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q373 _ q482 q291
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q370 _ q372 q291
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q291)))
                                                          let q492 := q383 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23 + q472)
                                                          let q493 := q485 + q492
                                                          have q494 := HeckeWeil.Money.payRight _ _ _ q482 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q372 _ q370 q25
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q371 _ _ q25
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25)))
                                                          have q495 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q494)
                                                          have q496 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q292
                                                          have q497 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25) _ q496
                                                          have q498 := HeckeWeil.Money.payRight _ _ _ q482 _ (HeckeWeil.Money.payRight _ _ _ q370 _ q497)
                                                          have q499 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q498)
                                                          let q501 := HeckeWeil.Money.scale 0 q33 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                          have q502 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          have q503 := HeckeWeil.Money.payRight _ _ _ q467 _ (HeckeWeil.Money.payRight _ _ _ q463 _ q502)
                                                          have q504 := HeckeWeil.Money.payLeft _ _ _ (q378 + q501) _ q503
                                                          let q505 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q292
                                                          let q506 := q482 + (q370 + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25 + q505))
                                                          have q507 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q504)
                                                          have q508 := HeckeWeil.Money.payRight _ _ _ q468 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q501 _ q378 q33
                                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q379 _ q33 (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q33)))
                                                          have q509 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q508)
                                                          let q510 := q463 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          let q511 := q467 + q510
                                                          have q512 := HeckeWeil.Money.payRight _ _ _ q511 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q378 _ q501 q31
                                                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q31))
                                                          have q513 := HeckeWeil.Money.payRight _ _ _ q493 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q512)
                                                          have q515 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q457 _ q515)
                                                          let q517 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q31
                                                          let q518 := q506 + (q511 + (q517 + q501))
                                                          have q519 := HeckeWeil.Money.payLeft _ _ _ q518 _ (HeckeWeil.Money.payLeft _ _ _ q492 _ q516)
                                                          let q520 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q457
                                                          let q521 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q520 + q492 + q518
                                                          have q522 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q521
                                                            (q493 + q518) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q519
                                                          have q523 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                          have q524 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q523
                                                          have q525 := HeckeWeil.Money.payLeft _ _ _ q492 _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q524)
                                                          let q526 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q520
                                                          let q527 := q526 + q492
                                                          have q528 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q521
                                                            (q527 + q518) 1 (HeckeWeil.Money.payLeft _ _ _ q518 _ q525)
                                                          have q530 := HeckeWeil.Money.payRight _ _ _ q511 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q501 q517 _
                                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _
                                                            (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                          have q531 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q530)
                                                          have q532 := HeckeWeil.Money.payRight _ _ _ q511 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q380 q517 q33
                                                            (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q379 _ q33 (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q33)))
                                                          have q533 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payRight _ _ _ q506 _ q532)
                                                          have q534 := HeckeWeil.Money.payRight _ _ _ q526 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q383 q23
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q395 _ q472 q23
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q23)))
                                                          let q535 := q517 + q380
                                                          have q536 := HeckeWeil.Money.payLeft _ _ _ (q506 + (q511 + q535)) _ q534
                                                          have q537 := HeckeWeil.Money.payRight _ _ _ (q526 + q473) _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q506 q296
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q511 _ q535 q296
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q467 q375 q510 q296 q462)))
                                                          have q538 := HeckeWeil.Money.payRight _ _ _ q526 _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q383 _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q358 q472 q395 _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q357 q405 q356 _ q401)))
                                                          let q539 := q506 + (q375 + q510 + q535)
                                                          have q540 := HeckeWeil.Money.payRight _ _ _ q526 _
                                                            (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q359 q383 q23
                                                            (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q395 _ q358 q23
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q23)))
                                                          have q545 := HeckeWeil.Money.payRight _ _ _ q506 _
                                                            (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 _ _ q535 q28
                                                            (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 _ q510 q375 q28
                                                            (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q376 q463 _ q28 q454)))
                                                          have q546 := HeckeWeil.Money.payRight _ _ _ (q526 + q384) _ q545
                                                          have q548 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q14
                                                          have q549 := HeckeWeil.Money.payLeft _ _ _
                                                            (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)) _ q548
                                                          have q550 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q549
                                                          have q551 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q550
                                                          let q552 := q375 + (q376 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
                                                          let q553 := q552 + q535
                                                          have q554 := HeckeWeil.Money.payLeft _ _ _ (q506 + q553) _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q551)
                                                          have q556 := HeckeWeil.Money.payRight _ _ _ q482 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q370 q25
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q371 _ q505 q25
                                                            (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25)))
                                                          let q557 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q14 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)
                                                          let q558 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q557) + q385
                                                          have q559 := HeckeWeil.Money.payRight _ _ _ q558 _ (HeckeWeil.Money.payLeft _ _ _ q553 _ q556)
                                                          have q560 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q561 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q557 _ q560)
                                                          let q562 := q482 + (q370 + (q371 + q505)) + q553
                                                          have q563 := HeckeWeil.Money.payLeft _ _ _ q562 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q561)
                                                          let q564 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q557) + q385
                                                          have q565 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1
                                                            (q558 + q562) (q564 + q562) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q563
                                                          have q566 := HeckeWeil.Money.payLeft _ _ _ (q370 + (q371 + q505)) _
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q481 _ q433)
                                                          have q567 := HeckeWeil.Money.payRight _ _ _ q564 _ (HeckeWeil.Money.payLeft _ _ _ q553 _ q566)
                                                          let q570 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1)) + q481
                                                          have q571 := HeckeWeil.Money.payRight _ _ _ q570 _
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q372 _ q370 q292
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q505 q371 q292 q496))
                                                          have q572 := HeckeWeil.Money.payRight _ _ _ q564 _ (HeckeWeil.Money.payLeft _ _ _ q553 _ q571)
                                                          have q573 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q574 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q557 _ q573)
                                                          let q575 := q570 + q373 + q553
                                                          have q576 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q574)
                                                          let q577 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q557) + q385
                                                          have q578 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1
                                                            (q564 + q575) (q577 + q575) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q576
                                                          have q579 := HeckeWeil.Money.payRight _ _ _ q577 _
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q374 q553 q294
                                                            (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q570 _ q373 q294
                                                            (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q481 q369 _ q294 q477)))
                                                          have q581 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q31
                                                          have q582 := HeckeWeil.Money.payRight _ _ _ q552 _ (HeckeWeil.Money.payLeft _ _ _ q380 _ q581)
                                                          let q583 := HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999961765532970396433306791765734359091992592384 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + q557
                                                          let q584 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q583 + q385
                                                          have q585 := HeckeWeil.Money.payRight _ _ _ q584 _ (HeckeWeil.Money.payRight _ _ _ q374 _ q582)
                                                          have q586 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                          have q587 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q586
                                                          have q588 := HeckeWeil.Money.payLeft _ _ _ q385 _ (HeckeWeil.Money.payLeft _ _ _ q583 _ q587)
                                                          let q589 := q374 + q553
                                                          have q590 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q585 (HeckeWeil.Money.payLeft _ _ _ q589 _ q588)
                                                          have q591 := HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640 75482795759870253719299608918944551738015744
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q592 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q557 _ q591)
                                                          have q593 := HeckeWeil.Money.payLeft _ _ _ q589 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q592)
                                                          let q594 := q577 + q589
                                                          have q595 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q594
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q583 + q385 + q589) (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) q593
                                                          have q596 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q590 (HeckeWeil.Money.payNeg _ _ _ _ q595)
                                                          let q597 := q374 + (q552 + q381)
                                                          have q598 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q584 + q597) q594 q241 q596
                                                          have q599 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 1733 q14
                                                          have q600 := HeckeWeil.Money.payLeft _ _ _
                                                            (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962683955078716046219679413799817434395312128
                                                            (log 1)) _ q599
                                                          have q601 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999961765532970396433306791765734359091992592384 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ q600
                                                          have q602 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q601
                                                          have q603 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q602)
                                                          have q604 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 589709341873986357182028194679254310453248
                                                            (log 1)
                                                          have q605 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999961765532970396433306791765734359091992592384 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q364 _ q604)
                                                          have q606 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q605
                                                          have q607 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q606)
                                                          have q608 := HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999961765532970396433306791765734359091992592384 1179418683747972714364056389358508620906496
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q609 := HeckeWeil.Money.payRight _ _ _
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q365 _ q608)
                                                          have q610 := HeckeWeil.Money.payLeft _ _ _ q597 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q609)
                                                          have q611 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
                                                            (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999961765532970396433306791765734359091992592384
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q365) + q385 + q597) (q386 + q597) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q610
                                                          have q612 := HeckeWeil.Money.payLeft _ _ _ q381 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q375 _
                                                            (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q376 _ q502))
                                                          have q613 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payRight _ _ _ q374 _ q612)
                                                          have q614 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q622 := fun (q331 : q18 = q302 → q21 = q301 → q23 = q300 → q297 = q299 → log 1 = 0 → log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0) → q28 = q14 → q296 = q298 → q294 = q295 → q291 = q293 → q23 < q296 → log s ≤ q23 → q28 ≤ q17 → 0 < q14 → q25 ≤ HeckeWeil.Money.scale 1 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1) → q292 < q303 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q332 : q286 ≤ q14) (q333 : q25 ≤ HeckeWeil.Money.scale 1 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1)) (q334 : q31 = q287) (q335 : 0 < q14) (q336 : q291 = q293) (q337 : q294 = q295) (q338 : q296 = q298)
                                                            (q339 : q28 ≤ q17) (q340 : q28 = q14) (q341 : log s ≤ q23) (q342 : q23 < q296) (q343 : log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q33) (q344 : log
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log (HeckeWeil.Money.NormLemma.qp 1 0)) (q345 : HeckeWeil.Money.scale 10000 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q346 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                            (q347 : log 1 = 0) (q348 : log (rexp
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                            (q349 : HeckeWeil.Money.scale 1
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                            (q350 : q297 = q299) (q351 : q23 = q300) (q352 : q21 = q301) (q353 : q18 = q302) (q354 : @LT.lt ℝ _ 0 1) => have q389 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q387
                                                            (HeckeWeil.Money.payLeft _ _ _ q382 _ q388) (HeckeWeil.Money.flipEq _ _ q353) :); have q392 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1000 _ _ q18
                                                            (HeckeWeil.Money.payLeft _ _ _ q382 _ q388)) q391 (HeckeWeil.Money.flipEq _ _ q352) :); have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q394 (HeckeWeil.Money.payNeg _ _ _ _ q397)
                                                            (HeckeWeil.Money.weakenEq _ _ q351) :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q400 q408 (HeckeWeil.Money.weakenEq _ _ q350) :);
                                                            have q420 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q415 q419 (@HeckeWeil.Money.flipEq _ _ q349) :); have q421 := (HeckeWeil.Money.stepLL _ _ _ q398
                                                            (HeckeWeil.Money.stepLL _ _ _ q409 q420) :); have q422 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q389 q392) q421 :);
                                                            have q425 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q382 _ q418) q424 (@HeckeWeil.Money.flipEq _ _ q348) :);
                                                            have q432 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q431
                                                            (@HeckeWeil.Money.payZero 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999961504536394968073505315357410458925774405632 _)
                                                            (HeckeWeil.Money.weakenEq _ _ q347) :); have q447 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q435 q446 (@HeckeWeil.Money.weakenEq _ _ q344) :);
                                                            have q448 := (HeckeWeil.Money.stepLL _ _ _ q425 (HeckeWeil.Money.stepLL _ _ _ q432 q447) :); have q461 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q460
                                                            (HeckeWeil.Money.flipEq _ _ q340) :); have q476 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q459 _ q465) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q470 q475)
                                                            (HeckeWeil.Money.weakenEq _ _ q338) :); have q488 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q480 q487 (HeckeWeil.Money.weakenEq _ _ q337) :);
                                                            have q489 := (HeckeWeil.Money.stepLL _ _ _ q461 (HeckeWeil.Money.stepLL _ _ _ q476 q488) :); have q490 := (HeckeWeil.Money.stepLL _ _ _ q422
                                                            (HeckeWeil.Money.stepLL _ _ _ q448 q489) :); have q500 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q493 _ q491)
                                                            (HeckeWeil.Money.payPlus _ _ _ _ _ _ q495 q499) (HeckeWeil.Money.weakenEq _ _ q336) :); have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payPlus _ _ _ _ _ _ q507 q509) q513 (HeckeWeil.Money.flipEq _ _ q334) :); have q529 := (HeckeWeil.Money.stepLT _ _ _ q514
                                                            (HeckeWeil.Money.payLt _ _ _ _ _ _ q522 q528 q345) :); have q541 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q539 _ q538)
                                                            (HeckeWeil.Money.payLeft _ _ _ q539 _ q540) q341 :); have q542 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q536 q537 q342) q541 :);
                                                            have q543 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q531 q533 q343) q542 :); have q544 := (HeckeWeil.Money.stepTT _ _ _
                                                            (HeckeWeil.Money.stepLT _ _ _ q500 q529) q543 :); have q547 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q546
                                                            (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 _ _ _ q17
                                                            (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q384 q385 q526 q17
                                                            (HeckeWeil.Money.payLeft _ _ _ q359 _ q363))) q339 :); have q555 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payZero 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 _) q554 q335 :);
                                                            have q568 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q559 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q565 q567) q333 :); have q569 := (HeckeWeil.Money.stepLT _ _ _ q547
                                                            (HeckeWeil.Money.stepTL _ _ _ q555 q568) :); have q621 := (fun (q355 : q292 < q303) => have q580 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q572
                                                            (HeckeWeil.Money.payPlus _ _ _ _ _ _ q578 q579) q355 :); have q615 := (q331 q353 q352 q351 q350 q347 q344 q340 q338 q337 q336 q342 q341 q339 q335 q333 q355 q346 :);
                                                            have q616 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                            (HeckeWeil.Money.Bridge.dyadic _ _ _ q614 2) q354 q615 :); have q617 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q607 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q611 q613) q616 :);
                                                            have q618 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q598 q603 q332) q617 :); have q619 := (HeckeWeil.Money.stepTT _ _ _ q569
                                                            (HeckeWeil.Money.stepTL _ _ _ q580 q618) :); have q620 := (HeckeWeil.Money.stepLT _ _ _ q490 (HeckeWeil.Money.stepTT _ _ _ q544 q619) :); (HeckeWeil.Money.crash _ q620 :) :);
                                                            (HeckeWeil.Money.refuteLt _ _ q621 :)
                                                          let q641 := HeckeWeil.Money.scale 1772400000 q14
                                                          let q642 := q641 + HeckeWeil.Money.scale 8862 (log 1)
                                                          let q643 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q642
                                                          let q644 := HeckeWeil.Money.scale 17724 q21
                                                          let q645 := q644 + HeckeWeil.Money.scale 26586 q23
                                                          have q646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724000 q18) _ (HeckeWeil.Money.payLeaf 0 1772400000 q17)
                                                          have q647 := HeckeWeil.Money.payRight _ _ _ q643 _ (HeckeWeil.Money.payLeft _ _ _ q645 _ q646)
                                                          let q648 := HeckeWeil.Money.scale 8862 q297 + HeckeWeil.Money.scale 17724 (log s)
                                                          let q649 := HeckeWeil.Money.scale 8862 q294
                                                          let q650 := HeckeWeil.Money.scale 8862 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q649
                                                          let q651 := HeckeWeil.Money.scale 8862 q291
                                                          let q652 := HeckeWeil.Money.scale 8862 q25
                                                          let q653 := q651 + q652
                                                          let q654 := HeckeWeil.Money.scale 8862 q292
                                                          let q655 := HeckeWeil.Money.scale 8862 q296
                                                          let q656 := q655 + HeckeWeil.Money.scale 1772400000 q28
                                                          let q657 := q653 + (q654 + q656)
                                                          let q658 := q648 + q650 + q657
                                                          let q659 := HeckeWeil.Money.scale 17724000 q18 + q39
                                                          let q660 := q659 + q645
                                                          let q661 := HeckeWeil.Money.scale 17724000 q18 + HeckeWeil.Money.scale 1772400000 q17 + q645
                                                          let q662 := q643 + q661
                                                          let q663 := q662 + q658
                                                          have q664 := HeckeWeil.Money.payScale 17724000 100 (q643 + q660 + q658) q663 q17 (HeckeWeil.Money.payLeft _ _ _ q658 _ q647)
                                                          have q665 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payLeft 17724000 q659 _ q645 q18 (@HeckeWeil.Money.payLeft 17724000 _ _ q39 q18
                                                            (@HeckeWeil.Money.payLeaf 17724000 17724000 q18)))
                                                          have q667 := HeckeWeil.Money.payRight _ _ _ q643 _ (@HeckeWeil.Money.payRight 17724 q645 _ q659 q21 (@HeckeWeil.Money.payLeft 17724 q644 _ _ q21
                                                            (@HeckeWeil.Money.payLeaf 17724 17724 q21)))
                                                          have q669 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q21) _ (HeckeWeil.Money.payLeaf 8862 17724 q23)
                                                          have q670 := HeckeWeil.Money.payRight _ _ _ q643 _ (HeckeWeil.Money.payRight _ _ _ q659 _ q669)
                                                          have q671 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8862 q23) _ (HeckeWeil.Money.payLeaf 17724 17724 q21)
                                                          have q672 := HeckeWeil.Money.payRight _ _ _ q643 _ (HeckeWeil.Money.payRight _ _ _ q659 _ q671)
                                                          have q673 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q672)
                                                          have q675 := HeckeWeil.Money.payLeft _ _ _ q657 _ (@HeckeWeil.Money.payLeft 8862 _ q648 q650 q297 (@HeckeWeil.Money.payLeft 8862 q402 _ _ q297
                                                            (@HeckeWeil.Money.payLeaf 0 8862 q297)))
                                                          let q676 := q659 + (q644 + HeckeWeil.Money.scale 8862 q23)
                                                          let q677 := q643 + q676
                                                          have q678 := HeckeWeil.Money.payRight _ _ _ q402 _ (HeckeWeil.Money.payLeaf 17724 17724 (log s))
                                                          have q679 := HeckeWeil.Money.payLeft _ _ _ q657 _ (HeckeWeil.Money.payLeft _ _ _ q650 _ q678)
                                                          let q680 := q402 + HeckeWeil.Money.scale 35448 (log s)
                                                          let q681 := q680 + q650 + q657
                                                          have q682 := HeckeWeil.Money.payScale 8862 2 (q677 + (q402 + HeckeWeil.Money.scale 17724 (log s) + q650 + q657)) (q677 + q681) (log s) (HeckeWeil.Money.payRight _ _ _ q677 _ q679)
                                                          have q685 := HeckeWeil.Money.payRight _ _ _ q641 _ (HeckeWeil.Money.payLeaf 0 8862 (log 1))
                                                          have q686 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q685
                                                          have q687 := HeckeWeil.Money.payLeft _ _ _ q681 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q686)
                                                          have q689 := HeckeWeil.Money.payLeft _ _ _ q657 _ (@HeckeWeil.Money.payRight 8862 _ q650 q680 _ (@HeckeWeil.Money.payLeft 8862 _ _ q649 _ (@HeckeWeil.Money.payLeaf 0 8862 _)))
                                                          have q690 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q641 + HeckeWeil.Money.scale 0
                                                            (log 1)) + q676) _ q689
                                                          have q691 := HeckeWeil.Money.payLeaf 27724 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q692 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q691
                                                          have q693 := HeckeWeil.Money.payLeft _ _ _ q676 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q692)
                                                          let q694 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q649
                                                          let q695 := q680 + q694
                                                          let q696 := q695 + q657
                                                          have q697 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q696 _ q693)
                                                          have q698 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 _ q677 _ _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q686)) q697
                                                          have q700 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 8862 (log 1)) _ (HeckeWeil.Money.payLeaf 0 1772400000 q14)
                                                          have q701 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q700
                                                          have q702 := HeckeWeil.Money.payLeft _ _ _ q696 _ (HeckeWeil.Money.payLeft _ _ _ q676 _ q701)
                                                          have q703 := HeckeWeil.Money.payRight _ _ _ q653 _ (@HeckeWeil.Money.payRight 1772400000 q656 _ q654 q28 (@HeckeWeil.Money.payRight 1772400000 _ _ q655 q28
                                                            (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q28)))
                                                          let q704 := q101 + HeckeWeil.Money.scale 8862 (log 1)
                                                          let q705 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q704 + q676
                                                          have q706 := HeckeWeil.Money.payRight _ _ _ q705 _ (HeckeWeil.Money.payRight _ _ _ q695 _ q703)
                                                          let q708 := HeckeWeil.Money.scale 3544800000 q28
                                                          have q709 := HeckeWeil.Money.payLeft _ _ _ q708 _ (HeckeWeil.Money.payLeaf 0 8862 q296)
                                                          have q710 := HeckeWeil.Money.payRight _ _ _ q653 _ (HeckeWeil.Money.payRight _ _ _ q654 _ q709)
                                                          have q711 := HeckeWeil.Money.payRight _ _ _ q705 _ (HeckeWeil.Money.payRight _ _ _ q695 _ q710)
                                                          let q712 := q654 + (q467 + q708)
                                                          have q713 := HeckeWeil.Money.payLeft _ _ _ (q653 + q712) _ (@HeckeWeil.Money.payLeft 8862 q680 _ q694 q297 (@HeckeWeil.Money.payLeft 8862 q402 _ _ q297
                                                            (@HeckeWeil.Money.payLeaf 0 8862 q297)))
                                                          let q714 := HeckeWeil.Money.scale 8862 q297 + HeckeWeil.Money.scale 35448 (log s)
                                                          have q715 := HeckeWeil.Money.payRight _ _ _ (q714 + q694) _ (@HeckeWeil.Money.payLeft 8862 q653 _ q712 q291 (@HeckeWeil.Money.payLeft 8862 q651 _ q652 q291
                                                            (@HeckeWeil.Money.payLeaf 8862 8862 q291)))
                                                          have q716 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q705 _ q713) (HeckeWeil.Money.payRight _ _ _ q705 _ q715)
                                                          have q718 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 0 8862 q294)
                                                          let q719 := HeckeWeil.Money.scale 17724 q291 + q652 + q712
                                                          have q720 := HeckeWeil.Money.payLeft _ _ _ q719 _ (HeckeWeil.Money.payRight _ _ _ q714 _ q718)
                                                          let q721 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q704
                                                          have q722 := HeckeWeil.Money.payRight _ _ _ q721 _ (@HeckeWeil.Money.payRight 8862 _ _ q659 q23 (@HeckeWeil.Money.payRight 8862 _ _ q644 q23
                                                            (@HeckeWeil.Money.payLeaf 8862 8862 q23)))
                                                          let q723 := q714 + q482
                                                          let q724 := q723 + q719
                                                          have q725 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 q705 _ _ _ (@HeckeWeil.Money.payLeft 8862 _ _ q676 _ (@HeckeWeil.Money.payLeft 8862 _ _ q704 _ q692)))
                                                            (HeckeWeil.Money.payLeft _ _ _ q724 _ q722)
                                                          have q729 := HeckeWeil.Money.payRight _ _ _ q723 _ (@HeckeWeil.Money.payLeft 8862 q653 _ q712 q291 (@HeckeWeil.Money.payLeft 8862 q651 _ q652 q291
                                                            (@HeckeWeil.Money.payLeaf 8862 8862 q291)))
                                                          let q730 := q721 + (q659 + (q644 + HeckeWeil.Money.scale 17724 q23))
                                                          have q731 := HeckeWeil.Money.payRight _ _ _ q723 _ (@HeckeWeil.Money.payLeft 8862 q653 _ q712 q25 (@HeckeWeil.Money.payRight 8862 q652 _ q651 q25
                                                            (@HeckeWeil.Money.payLeaf 8862 8862 q25)))
                                                          let q732 := q651 + HeckeWeil.Money.scale 17724 q25
                                                          have q733 := HeckeWeil.Money.payLeft _ _ _ (q467 + q708) _ (HeckeWeil.Money.payLeaf 8862 8862 q292)
                                                          have q734 := HeckeWeil.Money.payRight _ _ _ q723 _ (HeckeWeil.Money.payRight _ _ _ q732 _ q733)
                                                          have q735 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q730 _ q731) (HeckeWeil.Money.payRight _ _ _ q730 _ q734)
                                                          let q737 := q721 + q676
                                                          let q738 := HeckeWeil.Money.scale 17724 q292
                                                          have q739 := HeckeWeil.Money.payRight _ _ _ q732 _ (HeckeWeil.Money.payRight _ _ _ q738 _ q709)
                                                          have q740 := HeckeWeil.Money.payRight _ _ _ q737 _ (HeckeWeil.Money.payRight _ _ _ q723 _ q739)
                                                          have q742 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8862 q297) _ (HeckeWeil.Money.payLeaf 17724 17724 (log s))
                                                          let q743 := q732 + (q738 + (q655 + q708))
                                                          have q744 := HeckeWeil.Money.payLeft _ _ _ q743 _ (HeckeWeil.Money.payLeft _ _ _ q482 _ q742)
                                                          have q745 := HeckeWeil.Money.payRight _ _ _ q721 _ (@HeckeWeil.Money.payRight 17724 _ q645 q659 q23 (@HeckeWeil.Money.payRight 17724 _ _ q644 q23
                                                            (HeckeWeil.Money.payLeaf 8862 17724 q23)))
                                                          let q746 := q648 + q482
                                                          have q747 := HeckeWeil.Money.payLeft _ _ _ (q746 + q743) _ q745
                                                          have q749 := HeckeWeil.Money.payRight _ _ _ q732 _ (@HeckeWeil.Money.payRight 1772400000 q656 _ q738 q28 (@HeckeWeil.Money.payRight 1772400000 _ q708 q655 q28
                                                            (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q28)))
                                                          have q750 := HeckeWeil.Money.payRight _ _ _ (q721 + q660) _ (HeckeWeil.Money.payRight _ _ _ q746 _ q749)
                                                          let q753 := q738 + q656
                                                          let q754 := q746 + (q732 + q753)
                                                          have q755 := HeckeWeil.Money.payZero 1772400000 (q721 + q661 + q754)
                                                          have q756 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q700
                                                          have q757 := HeckeWeil.Money.payLeft _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q661 _ q756)
                                                          have q758 := HeckeWeil.Money.payLeft _ _ _ q753 _ (@HeckeWeil.Money.payRight 8862 q652 _ q651 q25 (@HeckeWeil.Money.payLeaf 8862 8862 q25))
                                                          have q759 := HeckeWeil.Money.payRight _ _ _ q662 _ (HeckeWeil.Money.payRight _ _ _ q746 _ q758)
                                                          have q760 := HeckeWeil.Money.payLeaf 36586 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q761 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q760
                                                          have q762 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q761)
                                                          let q763 := q653 + q753
                                                          let q764 := q746 + q763
                                                          let q765 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 45448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q642 + q661
                                                          have q766 := HeckeWeil.Money.payScale 8862 1 (q662 + q764) (q765 + q764) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q764 _ q762)
                                                          have q767 := HeckeWeil.Money.payLeft _ _ _ q763 _ (@HeckeWeil.Money.payRight 8862 q482 _ q648 _ (@HeckeWeil.Money.payLeft 8862 _ _ q481 _ (@HeckeWeil.Money.payLeaf 0 8862 _)))
                                                          have q768 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q766 (HeckeWeil.Money.payRight _ _ _ q765 _ q767)
                                                          let q770 := q648 + (HeckeWeil.Money.scale 8862 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q481)
                                                          have q771 := HeckeWeil.Money.payRight _ _ _ q770 _ (@HeckeWeil.Money.payRight 8862 _ q753 q653 q292 (@HeckeWeil.Money.payLeft 8862 q654 q738 q656 q292
                                                            (HeckeWeil.Money.payLeaf 8862 8862 q292)))
                                                          have q772 := HeckeWeil.Money.payLeaf 45448 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q773 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q772
                                                          have q774 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q773)
                                                          let q775 := q770 + q657
                                                          let q776 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 54310 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q642 + q661
                                                          have q777 := HeckeWeil.Money.payScale 8862 1 (q765 + q775) (q776 + q775) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q775 _ q774)
                                                          have q778 := HeckeWeil.Money.payRight _ _ _ q776 _ (@HeckeWeil.Money.payLeft 8862 q770 _ q657 q294 (@HeckeWeil.Money.payRight 8862 _ q650 q648 q294
                                                            (@HeckeWeil.Money.payRight 8862 q481 q649 _ q294 (HeckeWeil.Money.payLeaf 0 8862 q294))))
                                                          have q780 := HeckeWeil.Money.payLeaf 26586 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q781 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q780
                                                          have q782 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q781)
                                                          let q783 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 26586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q642 + q661 + q658
                                                          have q784 := HeckeWeil.Money.payScale 6931 4 q783 (q776 + q658) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q658 _ q782)
                                                          have q785 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 26586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 6931 6931 1)
                                                          have q786 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q785)
                                                          have q788 := HeckeWeil.Money.payLeaf 26586 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q788
                                                          have q790 := HeckeWeil.Money.payLeft _ _ _ q661 _ (HeckeWeil.Money.payLeft _ _ _ q642 _ q789)
                                                          have q791 := HeckeWeil.Money.payScale 1 10000 q783 q663 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q658 _ q790)
                                                          have q797 := fun (q623 : q18 = q302) (q624 : q21 = q301) (q625 : q23 = q300) (q626 : q297 = q299) (q627 : log 1 = 0) (q628 : log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) (q629 : q28 = q14) (q630 : q296 = q298) (q631 : q294 = q295) (q632 : q291 = q293) (q633 : q23 < q296) (q634 : log s ≤ q23) (q635 : q28 ≤ q17)
                                                            (q636 : 0 < q14) (q637 : q25 ≤ HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 0 1)) (q638 : q292 < q303)
                                                            (q639 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q666 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q664
                                                            (HeckeWeil.Money.payLeft _ _ _ q658 _ q665) (HeckeWeil.Money.flipEq _ _ q623) :); have q668 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 17724 1000 _ _ q18
                                                            (HeckeWeil.Money.payLeft _ _ _ q658 _ q665)) (HeckeWeil.Money.payLeft _ _ _ q658 _ q667) (HeckeWeil.Money.flipEq _ _ q624) :); have q674 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payLeft _ _ _ q658 _ q670) q673 (HeckeWeil.Money.weakenEq _ _ q625) :); have q683 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q677 _ q675) q682 (HeckeWeil.Money.weakenEq _ _ q626) :); have q684 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q666 q668)
                                                            (HeckeWeil.Money.stepLL _ _ _ q674 q683) :); have q688 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q687 (@HeckeWeil.Money.payZero 8862 _) (HeckeWeil.Money.weakenEq _ _ q627) :);
                                                            have q699 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q690 q698 (@HeckeWeil.Money.weakenEq _ _ q628) :); have q707 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q702 q706
                                                            (HeckeWeil.Money.flipEq _ _ q629) :); have q717 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q711 q716 (HeckeWeil.Money.weakenEq _ _ q630) :);
                                                            have q726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q705 _ q720) q725 (HeckeWeil.Money.weakenEq _ _ q631) :);
                                                            have q727 := (HeckeWeil.Money.stepLL _ _ _ q707 (HeckeWeil.Money.stepLL _ _ _ q717 q726) :); have q728 := (HeckeWeil.Money.stepLL _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ q688 q699) q727 :); have q736 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q730 _ q729) q735
                                                            (HeckeWeil.Money.weakenEq _ _ q632) :); have q741 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 8862 _ q730 _ q23 q722) q740 q633 :);
                                                            have q748 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q737 _ q744) q747 q634 :); have q751 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q750
                                                            (@HeckeWeil.Money.payLeft 1772400000 _ _ _ q17 (@HeckeWeil.Money.payRight 1772400000 q660 q661 q721 q17 (HeckeWeil.Money.payLeft _ _ _ q645 _ q646))) q635 :);
                                                            have q752 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q736 q741) (HeckeWeil.Money.stepLL _ _ _ q748 q751) :); have q769 := (HeckeWeil.Money.stepTL _ _ _
                                                            (HeckeWeil.Money.payLt _ _ _ _ _ _ q755 q757 q636) (HeckeWeil.Money.payLe _ _ _ _ _ _ q759 q768 q637) :); have q779 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q765 _ q771) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q777 q778) q638 :); have q792 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payScale 1 6931 q783 _ _ (HeckeWeil.Money.payLeft _ _ _ q658 _ q786)) q791 q639 :); have q796 := (fun (q640 : HeckeWeil.Money.scale 4 (log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q787 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q784 (HeckeWeil.Money.payLeft _ _ _ q658 _ q786) q640 :);
                                                            have q793 := (HeckeWeil.Money.stepTT _ _ _ q779 (HeckeWeil.Money.stepTT _ _ _ q787 q792) :); have q794 := (HeckeWeil.Money.stepTT _ _ _ q752
                                                            (HeckeWeil.Money.stepTT _ _ _ q769 q793) :); have q795 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q684 q728) q794 :); (HeckeWeil.Money.crash _ q795 :) :);
                                                            (HeckeWeil.Money.refuteLt _ _ q796 :)
                                                          have q798 := HeckeWeil.Money.protectCut _ q622 (HeckeWeil.Money.protectCut _ q797)
                                                          have q799 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
                                                          have q800 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q7) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_lt _ _ _ q7
                                                            (@HeckeWeil.Money.NormLemma.rr _) (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)) this)
                                                          let q802 := HeckeWeil.Money.scale 1 q288
                                                          let q803 := HeckeWeil.Money.scale 2 q288
                                                          let q825 := HeckeWeil.Money.scale 100000 q14
                                                          let q826 := q825 + HeckeWeil.Money.scale 2 (log 1)
                                                          let q827 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q826
                                                          have q828 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payLeaf 0 100000 q17)
                                                          let q829 := HeckeWeil.Money.scale 1 q21
                                                          let q830 := q829 + HeckeWeil.Money.scale 2 q23
                                                          have q831 := HeckeWeil.Money.payRight _ _ _ q827 _ (HeckeWeil.Money.payLeft _ _ _ q830 _ q828)
                                                          let q832 := HeckeWeil.Money.scale 1 q297 + q299
                                                          let q833 := HeckeWeil.Money.scale 1 q291
                                                          let q834 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q833
                                                          let q835 := HeckeWeil.Money.scale 1 q25
                                                          let q836 := q835 + HeckeWeil.Money.scale 1 q292
                                                          let q837 := HeckeWeil.Money.scale 1 q296
                                                          let q838 := q837 + HeckeWeil.Money.scale 100000 q28
                                                          let q839 := q836 + q838
                                                          let q840 := q832 + q834 + q839
                                                          let q841 := q301 + q39
                                                          let q842 := q841 + q830
                                                          let q843 := q301 + HeckeWeil.Money.scale 100000 q17 + q830
                                                          let q844 := q827 + q843
                                                          have q845 := HeckeWeil.Money.payScale 1000 100 (q827 + q842 + q840) (q844 + q840) q17 (HeckeWeil.Money.payLeft _ _ _ q840 _ q831)
                                                          have q846 := HeckeWeil.Money.payRight _ _ _ q827 _ (@HeckeWeil.Money.payLeft 1000 q841 _ q830 q18 (@HeckeWeil.Money.payLeft 1000 q301 _ q39 q18
                                                            (@HeckeWeil.Money.payLeaf 1000 1000 q18)))
                                                          have q848 := HeckeWeil.Money.payRight _ _ _ q827 _ (@HeckeWeil.Money.payRight 1 q830 _ q841 q21 (@HeckeWeil.Money.payLeft 1 q829 _ _ q21 (@HeckeWeil.Money.payLeaf 1 1 q21)))
                                                          have q850 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q21) _ (HeckeWeil.Money.payLeaf 1 1 q23)
                                                          have q851 := HeckeWeil.Money.payRight _ _ _ q827 _ (HeckeWeil.Money.payRight _ _ _ q841 _ q850)
                                                          have q852 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q23) _ (HeckeWeil.Money.payLeaf 1 1 q21)
                                                          have q853 := HeckeWeil.Money.payRight _ _ _ q827 _ (HeckeWeil.Money.payRight _ _ _ q841 _ q852)
                                                          have q854 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q840 _ q853)
                                                          have q857 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payLeft 1 _ q832 q834 q297 (@HeckeWeil.Money.payLeft 1 q402 _ q299 q297 (@HeckeWeil.Money.payLeaf 0 1 q297)))
                                                          let q858 := q841 + (q829 + HeckeWeil.Money.scale 1 q23)
                                                          let q859 := q827 + q858
                                                          have q860 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payLeft 2 _ _ q834 _ (@HeckeWeil.Money.payRight 2 q299 _ q402 _ (@HeckeWeil.Money.payLeaf 2 2 _)))
                                                          let q861 := q402 + HeckeWeil.Money.scale 4 (log s)
                                                          let q862 := q861 + q834 + q839
                                                          have q863 := HeckeWeil.Money.payScale 1 2 (q859 + (q402 + q299 + q834 + q839)) (q859 + q862) (log s) (HeckeWeil.Money.payRight _ _ _ q859 _ q860)
                                                          have q865 := HeckeWeil.Money.payRight _ _ _ q825 _ (HeckeWeil.Money.payLeaf 0 2 (log 1))
                                                          have q866 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q865
                                                          have q867 := HeckeWeil.Money.payLeft _ _ _ q862 _ (HeckeWeil.Money.payLeft _ _ _ q858 _ q866)
                                                          have q869 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payRight 2 _ q834 q861 _ (@HeckeWeil.Money.payLeft 2 _ _ q833 _ (@HeckeWeil.Money.payLeaf 0 2 _)))
                                                          have q870 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q825 + HeckeWeil.Money.scale 0 (log 1)) + q858) _ q869
                                                          let q871 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q833
                                                          let q872 := q861 + q871
                                                          let q873 := q872 + q839
                                                          have q874 := HeckeWeil.Money.payLeft _ _ _ q873 _ (@HeckeWeil.Money.payLeft 2 _ q827 q858 _ (@HeckeWeil.Money.payLeft 2 _ _ q826 _ (@HeckeWeil.Money.payLeaf 0 2 _)))
                                                          have q875 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q859 _ _ (HeckeWeil.Money.payLeft _ _ _ q858 _ q866)) (HeckeWeil.Money.payNeg _ _ _ _ q874)
                                                          have q877 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 (log 1)) _ (HeckeWeil.Money.payLeaf 0 100000 q14)
                                                          have q878 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q877
                                                          have q879 := HeckeWeil.Money.payLeft _ _ _ q873 _ (HeckeWeil.Money.payLeft _ _ _ q858 _ q878)
                                                          have q880 := HeckeWeil.Money.payRight _ _ _ q872 _ (@HeckeWeil.Money.payRight 100000 q838 _ q836 q28 (@HeckeWeil.Money.payRight 100000 _ _ q837 q28
                                                            (@HeckeWeil.Money.payLeaf 100000 100000 q28)))
                                                          let q881 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q101 + HeckeWeil.Money.scale 2 (log 1))
                                                          let q882 := q881 + q858
                                                          let q885 := HeckeWeil.Money.scale 200000 q28
                                                          have q886 := HeckeWeil.Money.payLeft _ _ _ q885 _ (HeckeWeil.Money.payLeaf 0 1 q296)
                                                          have q887 := HeckeWeil.Money.payRight _ _ _ q872 _ (HeckeWeil.Money.payRight _ _ _ q836 _ q886)
                                                          let q888 := q467 + q885
                                                          let q889 := q836 + q888
                                                          have q890 := HeckeWeil.Money.payLeft _ _ _ q889 _ (@HeckeWeil.Money.payLeft 1 q861 _ q871 q297 (@HeckeWeil.Money.payLeft 1 q402 _ _ q297 (@HeckeWeil.Money.payLeaf 0 1 q297)))
                                                          have q891 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 1 1 q291)
                                                          have q892 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q297 + HeckeWeil.Money.scale 4 (log s)) _ q891
                                                          have q893 := HeckeWeil.Money.payRight _ _ _ q882 _ (HeckeWeil.Money.payLeft _ _ _ q889 _ q892)
                                                          have q894 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q882 _ q890) q893
                                                          let q896 := HeckeWeil.Money.scale 1 q297 + HeckeWeil.Money.scale 4 (log s) + q871
                                                          have q897 := HeckeWeil.Money.payRight _ _ _ q896 _ (@HeckeWeil.Money.payLeft 1 q836 _ q888 q25 (@HeckeWeil.Money.payLeft 1 q835 _ _ q25 (@HeckeWeil.Money.payLeaf 1 1 q25)))
                                                          have q898 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q25) _ (HeckeWeil.Money.payLeaf 1 1 q292)
                                                          have q899 := HeckeWeil.Money.payRight _ _ _ q896 _ (HeckeWeil.Money.payLeft _ _ _ q888 _ q898)
                                                          have q900 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q882 _ q897) (HeckeWeil.Money.payRight _ _ _ q882 _ q899)
                                                          have q902 := HeckeWeil.Money.payRight _ _ _ q881 _ (@HeckeWeil.Money.payRight 1 _ _ q841 q23 (@HeckeWeil.Money.payRight 1 q55 _ q829 q23 (@HeckeWeil.Money.payLeaf 0 1 q23)))
                                                          let q903 := HeckeWeil.Money.scale 2 q292
                                                          let q904 := HeckeWeil.Money.scale 2 q25 + q903
                                                          have q905 := HeckeWeil.Money.payLeft _ _ _ (q896 + (q904 + q888)) _ q902
                                                          let q907 := q904 + (q837 + q885)
                                                          have q908 := HeckeWeil.Money.payLeft _ _ _ q907 _ (@HeckeWeil.Money.payLeft 2 q832 _ q871 _ (@HeckeWeil.Money.payRight 2 q299 _ _ _ (@HeckeWeil.Money.payLeaf 2 2 _)))
                                                          let q909 := q881 + (q841 + (q829 + q55))
                                                          have q910 := HeckeWeil.Money.payRight _ _ _ q881 _ (@HeckeWeil.Money.payRight 2 _ q830 q841 q23 (@HeckeWeil.Money.payRight 2 q55 _ q829 q23 (@HeckeWeil.Money.payLeaf 0 2 q23)))
                                                          let q911 := q832 + q871
                                                          have q912 := HeckeWeil.Money.payLeft _ _ _ (q911 + q907) _ q910
                                                          have q915 := HeckeWeil.Money.payRight _ _ _ q911 _ (@HeckeWeil.Money.payRight 100000 q838 _ q904 q28 (@HeckeWeil.Money.payRight 100000 _ q885 q837 q28
                                                            (@HeckeWeil.Money.payLeaf 100000 100000 q28)))
                                                          have q916 := HeckeWeil.Money.payRight _ _ _ (q881 + q842) _ q915
                                                          have q919 := HeckeWeil.Money.payRight _ _ _ q911 _ (@HeckeWeil.Money.payLeft 1 _ q904 q838 q25 (@HeckeWeil.Money.payLeft 1 q835 _ q903 q25 (@HeckeWeil.Money.payLeaf 1 1 q25)))
                                                          let q920 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q826 + q843
                                                          let q921 := q835 + q903 + q838
                                                          let q922 := q911 + q921
                                                          have q923 := HeckeWeil.Money.payLeaf 0 1 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q924 := HeckeWeil.Money.payLeft _ _ _ q843 _ (HeckeWeil.Money.payLeft _ _ _ q826 _ q923)
                                                          let q925 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q826 + q843
                                                          have q926 := HeckeWeil.Money.payScale 1 1 (q920 + q922) (q925 + q922) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q922 _ q924)
                                                          have q927 := HeckeWeil.Money.payLeft _ _ _ q921 _ (@HeckeWeil.Money.payRight 1 q871 _ q832 _ (@HeckeWeil.Money.payLeft 1 _ _ q833 _ (@HeckeWeil.Money.payLeaf 0 1 _)))
                                                          have q928 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q926 (HeckeWeil.Money.payRight _ _ _ q925 _ q927)
                                                          have q929 := HeckeWeil.Money.Bridge.right (HeckeWeil.Money.NormLemma.qp 0 1)
                                                          let q932 := q832 + (HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q833)
                                                          have q933 := HeckeWeil.Money.payRight _ _ _ q932 _ (@HeckeWeil.Money.payLeft 1 q836 _ q838 q292 (@HeckeWeil.Money.payRight 1 _ q903 q835 q292 (HeckeWeil.Money.payLeaf 1 1 q292)))
                                                          let q934 := q932 + q839
                                                          have q935 := HeckeWeil.Money.payLeft _ _ _ q934 _ (@HeckeWeil.Money.payLeft 1 _ q827 q843 _ (@HeckeWeil.Money.payLeft 1 _ _ q826 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                          have q936 := HeckeWeil.Money.payScale 1 1 (q925 + q934) (q844 + q934) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q935
                                                          have q937 := HeckeWeil.Money.payLeft _ _ _ q839 _ (@HeckeWeil.Money.payRight 1 _ q834 q832 _ (@HeckeWeil.Money.payLeft 1 _ _ q833 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
                                                          have q938 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q936 (HeckeWeil.Money.payRight _ _ _ q844 _ q937)
                                                          have q944 := fun (q801 : q8 = q8 → q802 = q263 → q289 = q289 → 0 < q7 → q803 ≤ q289 → q8 < HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1))
                                                            (q804 : q289 = q289 → q803 ≤ q289 → q289 ≤ HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) (q805 : 0 < q14) (q806 : q291 = q293) (q807 : q296 = q298) (q808 : q28 ≤ q17)
                                                            (q809 : q28 = q14) (q810 : 0 < q289) (q811 : log s ≤ q23) (q812 : q23 < q296) (q813 : 0 < q8) (q814 : log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
                                                            (HeckeWeil.Money.NormLemma.qp 1 0)) (q815 : log 1 = 0) (q816 : 0 < q7) (q817 : q289 = q289) (q818 : q802 = q263) (q819 : q8 = q8) (q820 : q297 = q299) (q821 : q23 = q300)
                                                            (q822 : q21 = q301) (q823 : q18 = q302) => have q847 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q845 (HeckeWeil.Money.payLeft _ _ _ q840 _ q846) (HeckeWeil.Money.flipEq _ _ q823) :);
                                                            have q849 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 1000 _ _ q18 (HeckeWeil.Money.payLeft _ _ _ q840 _ q846)) (HeckeWeil.Money.payLeft _ _ _ q840 _ q848)
                                                            (HeckeWeil.Money.flipEq _ _ q822) :); have q855 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q840 _ q851) q854 (HeckeWeil.Money.weakenEq _ _ q821) :);
                                                            have q856 := (HeckeWeil.Money.stepLL _ _ _ q847 (HeckeWeil.Money.stepLL _ _ _ q849 q855) :); have q864 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q859 _ q857) q863 (HeckeWeil.Money.weakenEq _ _ q820) :); have q868 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q867 (@HeckeWeil.Money.payZero 2 _)
                                                            (HeckeWeil.Money.weakenEq _ _ q815) :); have q876 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q870 q875 (@HeckeWeil.Money.weakenEq _ _ q814) :);
                                                            have q883 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q879 (HeckeWeil.Money.payRight _ _ _ q882 _ q880) (HeckeWeil.Money.flipEq _ _ q809) :); have q884 := (HeckeWeil.Money.stepLL _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ q864 q868) (HeckeWeil.Money.stepLL _ _ _ q876 q883) :); have q895 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q882 _ q887) q894 (HeckeWeil.Money.weakenEq _ _ q807) :); have q901 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q893 q900
                                                            (HeckeWeil.Money.weakenEq _ _ q806) :); have q906 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q905 (@HeckeWeil.Money.payRight 1 _ _ _ q296 (@HeckeWeil.Money.payRight 1 _ _ q896 q296
                                                            (@HeckeWeil.Money.payRight 1 q888 _ q904 q296 q886))) q812 :); have q913 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q909 _ q908) q912 q811 :);
                                                            have q914 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q895 q901) (HeckeWeil.Money.stepTL _ _ _ q906 q913) :);
                                                            have q917 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q916 (@HeckeWeil.Money.payLeft 100000 _ _ _ q17 (@HeckeWeil.Money.payRight 100000 q842 q843 q881 q17
                                                            (HeckeWeil.Money.payLeft _ _ _ q830 _ q828))) q808 :); have q918 := (HeckeWeil.Money.stepLT _ _ _ q917 (@HeckeWeil.Money.payLt 99999 _ _ _ _ q14 (@HeckeWeil.Money.payZero 100000 _)
                                                            (@HeckeWeil.Money.payLeft 100000 _ _ _ q14 (@HeckeWeil.Money.payLeft 100000 q881 _ q843 q14 q878)) q805) :); have q943 := (fun (q824 : q803 ≤ q289) =>
                                                            have q930 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q8) _ (HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1)) _
                                                            (HeckeWeil.Money.Bridge.dyadic _ _ _ q929 1) q813 (q801 q819 q818 q817 q816 q824) :); have q931 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q920 _ q919) q928 q930 :); have q939 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q289) _ (HeckeWeil.Money.scale 2
                                                            (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q929 1) q810 (q804 q817 q824) :); have q940 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q925 _ q933) q938 q939 :); have q941 := (HeckeWeil.Money.stepTT _ _ _ q918 (HeckeWeil.Money.stepTL _ _ _ q931 q940) :);
                                                            have q942 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q856 q884) (HeckeWeil.Money.stepTT _ _ _ q914 q941) :); (HeckeWeil.Money.crash _ q942 :) :);
                                                            (HeckeWeil.Money.refuteLe _ _ q943 :)
                                                          have q951 := HeckeWeil.Money.payLeaf 2 1 (HeckeWeil.Money.NormLemma.qp 0 1)
                                                          let q952 := HeckeWeil.Money.scale 1 q289 + q265
                                                          let q953 := q803 + q952
                                                          have q954 := HeckeWeil.Money.payLeft _ _ _ q953 _ (HeckeWeil.Money.payLeft _ _ _ q263 _ q951)
                                                          have q955 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeaf 2 1 q7)
                                                          have q956 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q954 (HeckeWeil.Money.payLeft _ _ _ q953 _ q955)
                                                          let q958 := HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 1 q7
                                                          let q959 := q958 + q953
                                                          have q960 := HeckeWeil.Money.payScale 1 2 q959 (HeckeWeil.Money.scale 3 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 3 q7 + q953) q7
                                                            (@HeckeWeil.Money.payLeft 2 _ _ q953 q7 (@HeckeWeil.Money.payRight 2 _ _ _ q7 (@HeckeWeil.Money.payLeaf 1 2 q7)))
                                                          have q961 := HeckeWeil.Money.payScale 1 1 q959 (q958 + (HeckeWeil.Money.scale 3 q288 + q952)) q288 (@HeckeWeil.Money.payRight 1 q953 _ q958 q288
                                                            (@HeckeWeil.Money.payLeft 1 q803 _ q952 q288 (@HeckeWeil.Money.payLeaf 2 1 q288)))
                                                          have q963 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q288) _ (@HeckeWeil.Money.payLeft 1 _ _ q265 q289 (@HeckeWeil.Money.payLeaf 0 1 q289))
                                                          let q964 := HeckeWeil.Money.scale 0 q289
                                                          let q965 := q964 + q265
                                                          have q966 := HeckeWeil.Money.payLeaf 3 1 (HeckeWeil.Money.NormLemma.qp 0 1)
                                                          have q967 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q7) _ q966
                                                          have q968 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q288 + q965) _ q967
                                                          have q969 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 1 q7) _ (@HeckeWeil.Money.payLeft 1 _ _ q965 q288
                                                            (@HeckeWeil.Money.payLeaf 3 1 q288))
                                                          let q972 := HeckeWeil.Money.scale 4 q288
                                                          have q973 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 1 q7 + (q972 + q965))
                                                          have q974 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeaf 1 1 q7)
                                                          have q975 := HeckeWeil.Money.payLeft _ _ _ (q972 + q965) _ q974
                                                          let q976 := HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1) + q263
                                                          have q977 := HeckeWeil.Money.payScale 1 2 (q976 + (q803 + q965)) (q976 + (q972 + q965)) q288 (@HeckeWeil.Money.payRight 2 _ _ _ q288 (@HeckeWeil.Money.payLeft 2 q803 q972 q965 q288
                                                            (@HeckeWeil.Money.payLeaf 2 2 q288)))
                                                          have q978 := HeckeWeil.Money.payRight _ _ _ q803 _ (@HeckeWeil.Money.payLeft 1 q964 _ q265 q289 (@HeckeWeil.Money.payLeaf 0 1 q289))
                                                          have q984 := fun (q945 : q8 = q8) (q946 : q802 = q263) (q947 : q289 = q289) (q948 : 0 < q7) (q949 : q803 ≤ q289) => have q957 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payRight 1 _ _ _ q8 (@HeckeWeil.Money.payRight 1 _ _ q803 q8 (@HeckeWeil.Money.payRight 1 q265 q272 _ q8 (HeckeWeil.Money.payLeaf 0 1 q8)))) q956
                                                            (HeckeWeil.Money.weakenEq _ _ q945) :); have q962 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q960 q961 (HeckeWeil.Money.flipEq _ _ q946) :);
                                                            have q970 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q958 _ q963) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q968 q969) (HeckeWeil.Money.weakenEq _ _ q947) :);
                                                            have q971 := (HeckeWeil.Money.stepLL _ _ _ q957 (HeckeWeil.Money.stepLL _ _ _ q962 q970) :); have q979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q977
                                                            (HeckeWeil.Money.payRight _ _ _ q976 _ q978) q949 :); have q983 := (fun (q950 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) ≤ q8) =>
                                                            have q980 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ q976 q953 _ (@HeckeWeil.Money.payLeft 2 _ _ q263 _ q264)))
                                                            (@HeckeWeil.Money.payRight 1 q953 _ _ q8 (@HeckeWeil.Money.payRight 1 q952 _ q803 q8 (@HeckeWeil.Money.payRight 1 q265 q272 _ q8 (HeckeWeil.Money.payLeaf 0 1 q8)))) q950 :);
                                                            have q981 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q973 q975 q948) (HeckeWeil.Money.stepLL _ _ _ q979 q980) :); (HeckeWeil.Money.crash _
                                                            (HeckeWeil.Money.stepLT _ _ _ q971 q981) :) :); (HeckeWeil.Money.refuteLe _ _ q983 :)
                                                          have q988 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ q264) (@HeckeWeil.Money.payRight 2 _ _ _ q288 (@HeckeWeil.Money.payLeft 2 q803 q972 q964 q288
                                                            (@HeckeWeil.Money.payLeaf 2 2 q288)))
                                                          have q990 := HeckeWeil.Money.payScale 1 2 (HeckeWeil.Money.scale 4 (HeckeWeil.Money.NormLemma.qp 0 1) + (q803 + q964)) (HeckeWeil.Money.scale 4
                                                            (HeckeWeil.Money.NormLemma.qp 0 1) + (q972 + q964)) q288 (@HeckeWeil.Money.payRight 2 _ _ _ q288 (@HeckeWeil.Money.payLeft 2 q803 q972 q964 q288
                                                            (@HeckeWeil.Money.payLeaf 2 2 q288)))
                                                          have q995 := fun (q985 : q289 = q289) (q986 : q803 ≤ q289) => have q989 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q289
                                                            (@HeckeWeil.Money.payRight 2 q964 _ q803 q289 (@HeckeWeil.Money.payLeaf 0 2 q289))) q988 (HeckeWeil.Money.weakenEq _ _ q985) :);
                                                            have q991 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q990 (@HeckeWeil.Money.payRight 1 _ _ _ q289 (@HeckeWeil.Money.payRight 1 q964 _ q803 q289
                                                            (@HeckeWeil.Money.payLeaf 0 1 q289))) q986 :); have q994 := (fun (q987 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) < q289) =>
                                                            have q992 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ _ _ q264)) (@HeckeWeil.Money.payRight 1 _ _ _ q289
                                                            (@HeckeWeil.Money.payRight 1 _ _ q803 q289 (@HeckeWeil.Money.payLeaf 1 1 q289))) q987 :); have q993 := (HeckeWeil.Money.stepLT _ _ _ q989
                                                            (HeckeWeil.Money.stepLT _ _ _ q991 q992) :); (HeckeWeil.Money.crash _ q993 :) :); (HeckeWeil.Money.refuteLt _ _ q994 :)
                                                          have q996 := HeckeWeil.Money.DB.mulPP _ _ q163 (HeckeWeil.Money.DB.addNP _ _ q799 q800)
                                                          have q997 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ q289 _ q8 (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q288 q145
                                                            (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q7 (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154))) q155) (HeckeWeil.Money.NormLemma.ticomm q289 q8)
                                                          have q998 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q997 q158
                                                          have q999 := HeckeWeil.Money.NormLemma.tr _ _ _ q998 (HeckeWeil.Money.NormLemma.ticomm q290 (s ^ 2 :))
                                                          have q1000 := HeckeWeil.Money.Translate.r_le q3 (δ p) _ _ q999 (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)
                                                          have q1003 := HeckeWeil.Money.DB.logPosLe _ _ hs (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le s _ s q7 (HeckeWeil.Money.NormLemma.rr s)
                                                            (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)) hs')
                                                          have q1007 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                          have q1012 := HeckeWeil.Money.payLeaf 340282366920938463463374607431768211456000010000 340282366920938463463374607431768211456000000000 (log 1)
                                                          have q1013 := HeckeWeil.Money.payLeft _ _ _ q43 _ (HeckeWeil.Money.payRight _ _ _ q15 _ q1012)
                                                          let q1014 := q24 + q254
                                                          let q1015 := q1014 + q239
                                                          have q1016 := HeckeWeil.Money.payLeft _ _ _ q1015 _ (HeckeWeil.Money.payRight _ _ _ q256 _ q1013)
                                                          have q1017 := HeckeWeil.Money.payLeaf 43556142965880123323311949751266331066368000030000 680564733841876926926749214863536422912000000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q1018 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1017
                                                          have q1019 := HeckeWeil.Money.payLeft _ _ _ q44 _ (HeckeWeil.Money.payRight _ _ _ q11 _ q1018)
                                                          let q1020 := q11 + (HeckeWeil.Money.scale 340282366920938463463374607431768211456000000000
                                                            (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 44236707699722000250238698966129867489280000030000
                                                            (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q44
                                                          have q1021 := HeckeWeil.Money.payScale 340282366920938463463374607431768211456000000000 2 (q256 + q44 + q1015) (q1020 + q1015) (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            (HeckeWeil.Money.payLeft _ _ _ q1015 _ q1019)
                                                          have q1022 := HeckeWeil.Money.payLeft _ _ _ q36 _ (@HeckeWeil.Money.payRight 340282366920938463463374607431768211456000000000 _ _ q29 _ q110)
                                                          have q1023 := HeckeWeil.Money.payRight _ _ _ q1020 _ (HeckeWeil.Money.payRight _ _ _ q1014 _ q1022)
                                                          have q1028 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 4431 q9)
                                                          have q1029 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q1028
                                                          have q1030 := HeckeWeil.Money.payLeft _ _ _ (q128 + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 6931 4431 1)
                                                          let q1033 := HeckeWeil.Money.scale 4431 q9
                                                          let q1034 := q1033 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          let q1035 := q1033 + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q1036 := HeckeWeil.Money.payScale 2500 4 (HeckeWeil.Money.scale 11362 1 + q1034) (HeckeWeil.Money.scale 11362 1 + q1035) (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                            (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 10000 _)))
                                                          have q1037 := HeckeWeil.Money.payLeft _ _ _ q1034 _ (HeckeWeil.Money.payLeaf 11362 2500 1)
                                                          have q1039 := HeckeWeil.Money.payLeaf 0 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                          have q1040 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payRight _ _ _ q1033 _ q1039)
                                                          have q1041 := HeckeWeil.Money.payScale 1 10000 (HeckeWeil.Money.scale 6931 1 + q1034) (HeckeWeil.Money.scale 6931 1 + q1035) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1040
                                                          have q1045 := fun (q1024 : q9 < 1) (q1025 : 0 < q9) (q1026 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) =>
                                                            have q1031 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1029 q1030 q1024 :); have q1032 := (HeckeWeil.Money.stepTT _ _ _ q1031 (@HeckeWeil.Money.payLt 4430 _ _ _ _ q9
                                                            (@HeckeWeil.Money.payZero 4431 _) (@HeckeWeil.Money.payRight 4431 _ _ _ q9 q1028) q1025) :); have q1042 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (@HeckeWeil.Money.payScale 1 6931 _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q1034 _ (HeckeWeil.Money.payLeaf 6931 6931 1))) q1041 q1026 :); have q1044 := (fun
                                                            (q1027 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1038 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1036 q1037 q1027 :);
                                                            have q1043 := (HeckeWeil.Money.stepTT _ _ _ q1032 (HeckeWeil.Money.stepTT _ _ _ q1038 q1042) :); (HeckeWeil.Money.crash _ q1043 :) :); (HeckeWeil.Money.refuteLt _ _ q1044 :)
                                                          have q1046 := HeckeWeil.Money.protectCut _ q1045 (HeckeWeil.Money.Translate.yes _ _ q161 h) q164 HeckeWeil.Money.LogConst.lower
                                                          have q1047 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                            (HeckeWeil.Money.Bridge.dyadic _ _ _ q614 2) HeckeWeil.Money.DB.onePos q1046
                                                          have q1048 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1016 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1021 q1023) q1047
                                                          let q1049 := q24 + (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 0 1)) + q253) + q37
                                                          have q1050 := HeckeWeil.Money.payScale 10000 1 (q45 + q1049) (q1020 + q1049) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 10000 q45 q1020 _ _
                                                            (@HeckeWeil.Money.payLeft 10000 q12 _ q44 _ (@HeckeWeil.Money.payRight 10000 _ _ q11 _ q89)))
                                                          have q1051 := HeckeWeil.Money.payLeft _ _ _ q37 _ (@HeckeWeil.Money.payRight 10000 _ q254 q24 _ (@HeckeWeil.Money.payLeft 10000 _ _ q253 _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
                                                          have q1052 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1050 (HeckeWeil.Money.payRight _ _ _ q1020 _ q1051)
                                                          have q1053 := HeckeWeil.Money.payRight _ _ _ q45 _ (@HeckeWeil.Money.payLeft 10000 _ _ q37 q25 (@HeckeWeil.Money.payRight 10000 _ q27 q24 q25
                                                            (@HeckeWeil.Money.payRight 10000 q253 q26 _ q25 (HeckeWeil.Money.payLeaf 0 10000 q25))))
                                                          have q1058 := fun (q1 : ¬q3 ≤ δ p) => have q1001 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1000 q1) :); have q1002 := (HeckeWeil.Money.DB.mulLogP _ _
                                                            (HeckeWeil.Money.stepLT _ _ _ q162 q1001) :); have q1004 := (HeckeWeil.Money.DB.logPosLt _ _ (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_lt _ _ _ q7
                                                            (@HeckeWeil.Money.NormLemma.rr _) (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)) this) q1001 :); have q1005 := (HeckeWeil.Money.protectCut _ q944
                                                            (HeckeWeil.Money.protectCut _ q984) (HeckeWeil.Money.protectCut _ q995) q173 (HeckeWeil.Money.DB.mulLogP _ _ q996) q1002 q221 (HeckeWeil.Money.DB.rpLog _ _ _ q106 q107)
                                                            (HeckeWeil.Money.DB.addNP _ _ q799 q800) q1003 q1004 q163 (HeckeWeil.Money.LogConst.ratLog 0 1) log_one (@HeckeWeil.Money.Translate.yes _ _
                                                            (@HeckeWeil.Money.Translate.r_lt _ _ _ q7 (@HeckeWeil.Money.NormLemma.rr _) (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q154)) this) (HeckeWeil.Money.NormLemma.rr q289)
                                                            (HeckeWeil.Money.DB.mulScale 1 0 q7) (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.DB.powLog s 2) (log_inv q6) (HeckeWeil.Money.DB.powLog q5 1000)
                                                            (HeckeWeil.Money.DB.powLog q4 100) :); have q1006 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q289) _ q803 _ (@HeckeWeil.Money.Bridge.dyadic _ q288 q294
                                                            (@HeckeWeil.Money.Bridge.right q288) 1) (HeckeWeil.Money.DB.addNP _ _ q799 q800) q1005 :); have q1008 := (HeckeWeil.Money.protectCut _ q330 q798 q1006
                                                            (@HeckeWeil.Money.Bridge.tangent _ q14 q31 (@HeckeWeil.Money.Bridge.right q14) 128 q173) (HeckeWeil.Money.DB.mulLogP _ _ q173) q173 (HeckeWeil.Money.DB.mulLogP _ _ q996)
                                                            (HeckeWeil.Money.DB.mulLogP _ _ q800) q1002 q221 (HeckeWeil.Money.DB.rpLog _ _ _ q106 q107) q1003 q1004 (@HeckeWeil.Money.DB.logPosLe _ q13 (@exp_pos _) q172)
                                                            (HeckeWeil.Money.LogConst.ratLog 0 1) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q1007 (HeckeWeil.Money.DB.powLog s 2) (log_inv q6)
                                                            (HeckeWeil.Money.DB.powLog q5 1000) (HeckeWeil.Money.DB.powLog q4 100) HeckeWeil.Money.DB.onePos :); have q1009 := (HeckeWeil.Money.protectCut _ q278
                                                            (HeckeWeil.Money.NormLemma.rr q8) (HeckeWeil.Money.protectCut _ q284 q1008 q163) :); have q1010 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q8) _ q263 _
                                                            (@HeckeWeil.Money.Bridge.dyadic _ q7 q23 (@HeckeWeil.Money.Bridge.right q7) 1) q163 q1009 :); have q1011 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                            (HeckeWeil.Money.payRight _ _ _ q249 _ q247) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q258 q259) q1010 :); have q1054 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1052 q1053 q1008 :);
                                                            have q1055 := (HeckeWeil.Money.stepTT _ _ _ q1011 (HeckeWeil.Money.stepLT _ _ _ q1048 q1054) :); have q1056 := (HeckeWeil.Money.stepLT _ _ _
                                                            (HeckeWeil.Money.stepLL _ _ _ q222 q245) q1055 :); have q1057 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q76 q177) (HeckeWeil.Money.stepTT _ _ _ q211 q1056) :);
                                                            (HeckeWeil.Money.crash _ q1057 :)
                                                          exact Classical.byContradiction q1058)
  linear_combination s ^ 2 * b

end OAI.NumberTheory.ShaFiniteness.Thermal
